"""Fishtest line-reconstruction pilot: load cached API pages, build lines under three
rules, estimate outcome probabilities, entropy, dependence, parallelism and latency.
Usage: python3 -I analyze.py   (reads raw/, writes results.json and prints tables)"""
import collections, glob, gzip, json, math, os, random, re, sys
from datetime import datetime, timezone

HERE = os.path.dirname(os.path.abspath(__file__))
GAP_DAYS = 14.0  # max gap between end of one run and start of the next in a line


def ts(s):
    s = s.replace("+00:00", "")
    for fmt in ("%Y-%m-%d %H:%M:%S.%f", "%Y-%m-%d %H:%M:%S"):
        try:
            return datetime.strptime(s, fmt).replace(tzinfo=timezone.utc).timestamp() / 86400.0  # days (UTC)
        except ValueError:
            pass
    raise ValueError(s)


def load():
    runs = {}
    for f in sorted(glob.glob(os.path.join(HERE, "raw", "page_*.json.gz"))):
        for r in json.load(gzip.open(f)).values():
            runs[r["_id"]] = r
    out = []
    for r in runs.values():
        a = r["args"]
        sp = a.get("sprt")
        if "spsa" in a:
            kind, outcome = "spsa", "spsa"
        elif sp is None:
            kind, outcome = "fixed", "fixed"
        else:
            kind = "sprt"
            st = sp.get("state", "")
            outcome = {"accepted": "pass", "rejected": "fail", "": "stopped"}[st]
            if outcome == "fail" and r.get("is_yellow"):
                outcome = "fail_yellow"
        tcb = r.get("tc_base") or 0
        out.append(dict(
            id=r["_id"], user=a["username"], repo=a.get("tests_repo", ""),
            tag=a.get("new_tag", ""), sha=a.get("resolved_new", ""),
            base=a.get("resolved_base", ""), info=a.get("info", "") or "",
            msg=a.get("msg_new", "") or "", start=ts(r["start_time"]),
            end=ts(r["last_updated"]), tc=a.get("tc", ""), ltc=tcb >= 40,
            threads=a.get("threads", 1), kind=kind, outcome=outcome,
            simpl=bool(sp) and sp.get("elo0", 0) < 0,
            elo0=sp.get("elo0") if sp else None, elo1=sp.get("elo1") if sp else None,
            llr=sp.get("llr") if sp else None,
            games=r.get("total_games", 0)))
    out.sort(key=lambda x: x["start"])
    return out


# ---------- line rules ----------
SUFFIX = re.compile(r"(?:[_\-.]?(?:v|ver|take|try|t|ltc|stc|vltc|smp|simpl|retest|re|fix|\d+))+$", re.I)


def stem(tag):
    t = tag.strip()
    prev = None
    while prev != t:
        prev = t
        t = SUFFIX.sub("", t)
    t = t.lower()
    return t if len(t) >= 3 else tag.lower()


STOP = set("""the a an of to in and or for on with by is be as at from this that it its
test tests try take again retest ltc stc vltc smp bench simplify simplification tweak
use using more less new old fix master remove add patch run elo sprt tc threads hash
non regression nonregression after before same also only some see""".split())


def words(r):
    txt = " ".join([r["info"], r["msg"], re.sub(r"([a-z])([A-Z])", r"\1 \2", r["tag"])])
    ws = re.findall(r"[A-Za-z]{3,}", txt.lower())
    return {w for w in ws if w not in STOP}


class UF:
    def __init__(self, n):
        self.p = list(range(n))

    def f(self, i):
        while self.p[i] != i:
            self.p[i] = self.p[self.p[i]]
            i = self.p[i]
        return i

    def u(self, i, j):
        a, b = self.f(i), self.f(j)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def build(runs, key_fn, jacc=None):
    """Same user; consecutive (in start order) runs with equal key, or (jacc) word
    overlap with the line's last run, linked if gap from previous run's end <= GAP_DAYS."""
    uf = UF(len(runs))
    by_user = collections.defaultdict(list)
    for i, r in enumerate(runs):
        by_user[r["user"]].append(i)
    for idx in by_user.values():
        open_lines = []  # list of (last_index, key/words, last_end)
        for i in idx:
            r = runs[i]
            best = None
            for li, (j, k, e) in enumerate(open_lines):
                if r["start"] - e > GAP_DAYS:
                    continue
                if jacc is None:
                    ok = k & key_fn(r) if isinstance(k, set) else k == key_fn(r)
                    score = 1.0 if ok else 0.0
                else:
                    w = words(r)
                    score = len(k & w) / max(1, len(k | w))
                    ok = score >= jacc or runs[j]["sha"] == r["sha"]
                if ok and (best is None or score > best[0]):
                    best = (score, li, j)
            if best is not None:
                _, li, j = best
                uf.u(i, j)
                k = open_lines[li][1]
                newk = (k | words(r)) if jacc is not None else k
                open_lines[li] = (i, newk, max(open_lines[li][2], r["end"]))
            else:
                open_lines.append((i, words(r) if jacc is not None else key_fn(r), r["end"]))
            open_lines = [x for x in open_lines if r["start"] - x[2] <= GAP_DAYS]
    lab = [uf.f(i) for i in range(len(runs))]
    return lab


GENERIC = {"master", "main", "test", "tmp", "temp", "patch", "tune", "tuning", "spsa", "new",
           "dev", "branch", "experiment", "exp", "wip"}


def generic(tag):
    t = tag.strip().lower()
    return t in GENERIC or stem(t) in GENERIC or re.fullmatch(r"[0-9a-f]{7,40}", t) is not None


def stem_key(r):
    return r["id"] if generic(r["tag"]) else stem(r["tag"])


def rule_sha(runs):
    """R1 narrow: same user and (same branch name exactly or same patch SHA)."""
    uf = UF(len(runs))
    seen = {}
    by_user = collections.defaultdict(list)
    for i, r in enumerate(runs):
        by_user[r["user"]].append(i)
    for idx in by_user.values():
        last = {}
        for i in idx:
            r = runs[i]
            keys = [("sha", r["sha"])] + ([] if generic(r["tag"]) else [("tag", r["tag"])])
            for key in keys:
                if key in last and r["start"] - runs[last[key]]["end"] <= GAP_DAYS:
                    uf.u(i, last[key])
                last[key] = i
    return [uf.f(i) for i in range(len(runs))]


def ari(a, b):
    from sklearn.metrics import adjusted_rand_score
    return adjusted_rand_score(a, b)


def lines_from(lab, runs):
    d = collections.defaultdict(list)
    for i, l in enumerate(lab):
        d[l].append(i)
    return [sorted(v, key=lambda i: runs[i]["start"]) for v in d.values()]


def H(ps):
    return -sum(p * math.log(p) for p in ps if p > 0)


def q(xs, f):
    xs = sorted(xs)
    if not xs:
        return float("nan")
    return xs[min(len(xs) - 1, int(f * len(xs)))]


def main():
    runs = load()
    n = len(runs)
    t0, t1 = min(r["start"] for r in runs), max(r["end"] for r in runs)
    res = {"n_runs": n, "window_days": t1 - t0,
           "first_start": datetime.utcfromtimestamp(t0 * 86400).isoformat(),
           "last_update": datetime.utcfromtimestamp(t1 * 86400).isoformat(),
           "n_users": len({r["user"] for r in runs})}
    res["kinds"] = collections.Counter(r["kind"] for r in runs)
    sprt = [r for r in runs if r["kind"] == "sprt"]
    oc = collections.Counter(r["outcome"] for r in sprt)
    res["sprt_outcomes"] = oc
    by_tc = collections.defaultdict(collections.Counter)
    for r in sprt:
        by_tc[("LTC" if r["ltc"] else "STC") + ("-simpl" if r["simpl"] else "-gain")][r["outcome"]] += 1
    res["sprt_outcomes_by_tc"] = by_tc
    # stopped runs: llr distribution
    st = [r["llr"] for r in sprt if r["outcome"] == "stopped" and r["llr"] is not None]
    res["stopped_llr_quartiles"] = [q(st, f) for f in (0.1, 0.25, 0.5, 0.75, 0.9)]
    yl = [r["llr"] for r in sprt if r["outcome"] == "fail_yellow"]
    res["yellow_llr_quartiles"] = [q(yl, f) for f in (0.1, 0.5, 0.9)]

    # master-level structure and explicit speculation
    bases = collections.Counter(r["base"] for r in runs)
    res["n_distinct_bases"] = len(bases)
    res["runs_per_base_q50_90"] = [q(list(bases.values()), f) for f in (0.5, 0.9)]
    res["n_LTC_gainer_pass"] = sum(1 for r in sprt if r["ltc"] and r["outcome"] == "pass" and not r["simpl"])
    res["n_LTC_simpl_pass"] = sum(1 for r in sprt if r["ltc"] and r["outcome"] == "pass" and r["simpl"])
    spec = [r for r in runs if re.search(r"specul|semi-spec|\bspec\b", r["info"], re.I)]
    res["n_runs_labelled_speculative"] = len(spec)
    res["speculative_outcomes"] = collections.Counter(r["outcome"] for r in spec)

    # rules
    labs = {
        "R1_branch_or_sha": rule_sha(runs),
        "R2_branch_stem": build(runs, stem_key),
        "R3_keywords": build(runs, None, jacc=0.25),
    }
    res["rules"] = {}
    for name, lab in labs.items():
        L = lines_from(lab, runs)
        lens = collections.Counter(len(l) for l in L)
        sizes = sorted(len(l) for l in L)
        res["rules"][name] = {
            "n_lines": len(L), "mean_len": n / len(L),
            "share_singletons": lens[1] / len(L),
            "share_runs_in_len_ge3": sum(s for s in sizes if s >= 3) / n,
            "len_quantiles_50_75_90_99_max": [q(sizes, f) for f in (0.5, 0.75, 0.9, 0.99)] + [sizes[-1]],
            "len_hist": {k: lens[k] for k in sorted(lens) if k <= 10} | {">10": sum(v for k, v in lens.items() if k > 10)},
        }
    names = list(labs)
    res["ARI"] = {f"{a} vs {b}": ari(labs[a], labs[b]) for i, a in enumerate(names) for b in names[i + 1:]}
    # link agreement: consecutive-in-line links
    def links(lab):
        s = set()
        for l in lines_from(lab, runs):
            for x, y in zip(l, l[1:]):
                s.add((x, y))
        return s
    lk = {k: links(v) for k, v in labs.items()}
    res["link_overlap_jaccard"] = {f"{a} vs {b}": len(lk[a] & lk[b]) / max(1, len(lk[a] | lk[b]))
                                   for i, a in enumerate(names) for b in names[i + 1:]}

    # per-line estimates on the main rule (R2) and robustness on others
    res["per_rule_estimates"] = {}
    for name, lab in labs.items():
        res["per_rule_estimates"][name] = estimates(runs, lines_from(lab, runs))

    # parallelism
    res["parallelism"] = parallelism(runs)
    res["latency"] = latency(runs)

    # spot-check sample
    random.seed(20261114)
    L2 = [l for l in lines_from(labs["R2_branch_stem"], runs) if len(l) >= 2]
    sample = random.sample(L2, 20)
    # Spot-check file quotes raw run text and author handles: written under raw/ (not
    # redistributed), never next to results.json.
    with open(os.path.join(HERE, "raw", "spotcheck_lines.txt"), "w") as f:
        for k, l in enumerate(sample):
            f.write(f"=== line {k+1} (R2), {len(l)} runs, user {runs[l[0]]['user']}\n")
            for i in l:
                r = runs[i]
                f.write(f"  {datetime.utcfromtimestamp(r['start']*86400):%Y-%m-%d} {('LTC' if r['ltc'] else 'STC'):3} "
                        f"{r['outcome']:11} {r['tag'][:28]:28} {r['sha'][:7]} | {r['info'][:70]!r} | {r['msg'][:40]!r}"
                        f" R1={labs['R1_branch_or_sha'][i]} R3={labs['R3_keywords'][i]}\n")
    json.dump(res, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
    print(json.dumps(res, indent=1, default=str))


def estimates(runs, L):
    """Outcome probabilities, H, and dependence of the next design on the last outcome."""
    out = {}
    sprt_lines = [[i for i in l if runs[i]["kind"] == "sprt"] for l in L]
    sprt_lines = [l for l in sprt_lines if l]
    allr = [runs[i] for l in sprt_lines for i in l]
    oc = collections.Counter(r["outcome"] for r in allr)
    tot = sum(oc.values())
    p = {k: v / tot for k, v in oc.items()}
    out["p_outcome"] = p
    pp = oc["pass"] / tot
    out["pass_rate_runs"] = pp
    out["H_binary_nats"] = H([pp, 1 - pp])
    out["H_4class_nats"] = H(p.values())
    stc = [r for r in allr if not r["ltc"] and not r["simpl"]]
    if stc:
        ps = sum(r["outcome"] == "pass" for r in stc) / len(stc)
        out["pass_rate_STC_gainer"] = ps
        out["H_binary_STC_gainer"] = H([ps, 1 - ps])
    # line-level success: any LTC pass in line
    succ = [any(runs[i]["outcome"] == "pass" and runs[i]["ltc"] for i in l) for l in sprt_lines]
    out["share_lines_with_LTC_pass"] = sum(succ) / len(succ)
    out["n_sprt_lines"] = len(sprt_lines)
    # per-line pass rates for lines with >= 3 sprt runs
    pr = [sum(runs[i]["outcome"] == "pass" for i in l) / len(l) for l in sprt_lines if len(l) >= 3]
    out["per_line_pass_rate_len>=3_quantiles_25_50_75"] = [q(pr, f) for f in (0.25, 0.5, 0.75)]
    out["n_lines_len>=3"] = len(pr)
    # between-line heterogeneity: variance of per-line pass rate vs binomial expectation
    big = [l for l in sprt_lines if len(l) >= 3]
    if big:
        m = sum(sum(runs[i]["outcome"] == "pass" for i in l) for l in big) / sum(len(l) for l in big)
        obs = sum((sum(runs[i]["outcome"] == "pass" for i in l) / len(l) - m) ** 2 for l in big) / len(big)
        exp = sum(m * (1 - m) / len(l) for l in big) / len(big)
        out["heterogeneity_var_ratio_obs_over_binomial"] = obs / exp if exp else None

    # transitions: what follows each outcome inside a line
    def act(prev, nxt):
        if nxt is None:
            return "end"
        if nxt["ltc"] and not prev["ltc"]:
            return "promote_LTC"  # same idea moved to long TC (SHA may change: bench-only commit)
        if nxt["sha"] == prev["sha"]:
            return "same_sha_rerun"
        return "new_variant"
    T = collections.defaultdict(collections.Counter)
    T2 = collections.defaultdict(collections.Counter)
    spec = collections.Counter()
    for l in sprt_lines:
        for a, i in enumerate(l):
            r = runs[i]
            nxt = runs[l[a + 1]] if a + 1 < len(l) else None
            o = coarse(r)
            T[o][act(r, nxt)] += 1
            if a >= 1:
                T2[(coarse(runs[l[a - 1]]), o)][act(r, nxt)] += 1
            if nxt is not None:
                spec["started_before_prev_ended" if nxt["start"] < r["end"] - 1e-3 else "after"] += 1
                if act(r, nxt) == "promote_LTC":
                    spec["LTC_before_STC_ended" if nxt["start"] < r["end"] - 1e-3 else "LTC_after_STC"] += 1
    out["next_action_given_last"] = {k: dict(v) for k, v in T.items()}
    out["overlap_with_predecessor"] = dict(spec)
    # mutual information I(next action; last outcome) and conditional I(next; prev2 | last)
    out["MI_next_last_nats"] = mi(T)
    out["CMI_next_prev2_given_last_nats"] = cmi(T2)
    out["CMI_perm_p"] = cmi_perm(T2)
    # count dependence: within lines, does P(next action = new_sha) depend on #fails so far given last outcome
    F = collections.defaultdict(collections.Counter)
    for l in sprt_lines:
        nf = 0
        for a, i in enumerate(l):
            r = runs[i]
            nxt = runs[l[a + 1]] if a + 1 < len(l) else None
            isf = r["outcome"].startswith("fail")
            if isf and not r["ltc"]:
                F[min(nf, 4)][act(r, nxt)] += 1
            nf += isf
    out["after_fail_action_by_prior_fails"] = {k: dict(v) for k, v in sorted(F.items())}
    return out


def coarse(r):
    o = r["outcome"]
    if o.startswith("fail"):
        o = "fail"
    return ("LTC_" if r["ltc"] else "STC_") + o


def mi(T):
    tot = sum(sum(c.values()) for c in T.values())
    py = collections.Counter()
    for c in T.values():
        py.update(c)
    s = 0.0
    for x, c in T.items():
        nx = sum(c.values())
        for y, v in c.items():
            s += v / tot * math.log(v * tot / (nx * py[y]))
    return s


def cmi(T2):
    by_last = collections.defaultdict(dict)
    for (p2, last), c in T2.items():
        by_last[last][p2] = c
    tot = sum(sum(c.values()) for c in T2.values())
    s = 0.0
    for last, T in by_last.items():
        w = sum(sum(c.values()) for c in T.values()) / tot
        s += w * mi(T)
    return s


def cmi_perm(T2, B=500):
    """Permutation p-value for CMI: shuffle prev2 labels within each last-outcome stratum."""
    rows = [(p2, last, y) for (p2, last), c in T2.items() for y, v in c.items() for _ in range(v)]
    def stat(rows):
        T = collections.defaultdict(collections.Counter)
        for p2, last, y in rows:
            T[(p2, last)][y] += 1
        return cmi(T)
    s0 = stat(rows)
    strata = collections.defaultdict(list)
    for r in rows:
        strata[r[1]].append(r)
    rng = random.Random(1)
    ge = 0
    for _ in range(B):
        new = []
        for last, rs in strata.items():
            p2s = [r[0] for r in rs]
            rng.shuffle(p2s)
            new += [(p, last, r[2]) for p, r in zip(p2s, rs)]
        ge += stat(new) >= s0 - 1e-12
    return (ge + 1) / (B + 1)


def parallelism(runs):
    """Concurrent runs per author and overall, sampled hourly over the central window."""
    ev = sorted((r["start"], r["end"], r["user"], r["ltc"]) for r in runs if r["end"] > r["start"])
    t0 = q([r["start"] for r in runs], 0.10)  # avoid edge effect: runs started before the
    t1 = q([r["end"] for r in runs], 0.90)  # window that finished later are missing at the start
    grid = [t0 + k / 24 for k in range(int((t1 - t0) * 24))]
    tot, per_user_max, per_user = [], collections.Counter(), collections.defaultdict(list)
    for t in grid:
        act = [e for e in ev if e[0] <= t < e[1]]
        tot.append(len(act))
        cu = collections.Counter(e[2] for e in act)
        for u, c in cu.items():
            per_user_max[u] = max(per_user_max[u], c)
            per_user[u].append(c)
    users = list(per_user)
    mean_active = {u: sum(v) / len(v) for u, v in per_user.items()}
    return {
        "grid_days": [t0, t1],
        "total_concurrent_quantiles_10_50_90": [q(tot, f) for f in (0.1, 0.5, 0.9)],
        "per_author_max_concurrent_quantiles_50_90_max": [q(list(per_user_max.values()), f) for f in (0.5, 0.9)] + [max(per_user_max.values())],
        "per_author_mean_concurrent_when_active_quantiles_50_90": [q(list(mean_active.values()), f) for f in (0.5, 0.9)],
        # author handles replaced by rank labels for redistribution
        "top_authors_max_concurrent": [[f"author_rank_{i + 1}", c] for i, (_, c)
                                       in enumerate(per_user_max.most_common(8))],
        "share_author_hours_with_ge2": sum(c >= 2 for v in per_user.values() for c in v) / max(1, sum(len(v) for v in per_user.values())),
    }


def latency(runs):
    out = {}
    for lab, f in (("STC_sprt", lambda r: r["kind"] == "sprt" and not r["ltc"]),
                   ("LTC_sprt", lambda r: r["kind"] == "sprt" and r["ltc"]),
                   ("spsa", lambda r: r["kind"] == "spsa")):
        d = [24 * (r["end"] - r["start"]) for r in runs if f(r)]
        out[lab + "_duration_hours_q25_50_75_90"] = [q(d, x) for x in (0.25, 0.5, 0.75, 0.9)]
        g = [r["games"] for r in runs if f(r)]
        out[lab + "_games_q50_90"] = [q(g, x) for x in (0.5, 0.9)]
    for lab, f in (("pass", lambda r: r["outcome"] == "pass"), ("fail", lambda r: r["outcome"].startswith("fail")),
                   ("stopped", lambda r: r["outcome"] == "stopped")):
        d = [24 * (r["end"] - r["start"]) for r in runs if r["kind"] == "sprt" and not r["ltc"] and f(r)]
        out["STC_" + lab + "_duration_hours_median"] = q(d, 0.5)
    return out


if __name__ == "__main__":
    main()
