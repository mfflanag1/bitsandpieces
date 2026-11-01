import pandas as pd, numpy as np, json, sys, os
D, O = sys.argv[1], sys.argv[2]
iso = pd.read_csv(os.path.join(D, "release_2025_09_15__iso_country_codes.csv"), keep_default_na=False, na_values=[""])
a2to3 = dict(zip(iso.iso_alpha_2, iso.iso_alpha_3)); name3 = dict(zip(iso.iso_alpha_3, iso.country_name))
wk = {}
for rel in ["2025-09-15", "2026-01-15", "2026-03-24"]:
    t = pd.read_csv(os.path.join(O, f"country_rows_{rel}.csv"), keep_default_na=False, na_values=[""])
    t["iso3"] = t.geo_id.map(a2to3)
    print(rel, "unmapped iso2:", sorted(t[t.iso3.isna()].geo_id.tolist()))
    wk[rel] = t.set_index("iso3")
    uc = t.usage_count.sort_values()
    print(rel, "lowest 12 usage_count:", uc.head(12).astype(int).tolist(), "| n in [15,30):", int(((uc>=15)&(uc<30)).sum()), "| n in [30,60):", int(((uc>=30)&(uc<60)).sum()))
jun = pd.read_csv(os.path.join(O, "country_rows_2026-06-26.csv"), keep_default_na=False, na_values=[""])
apr = jun[jun.date_start=="2026-04-01"].set_index("geo_id"); may = jun[jun.date_start=="2026-05-01"].set_index("geo_id")
print("June file: lowest usage_pct Apr:", sorted(apr.usage_pct)[:8], "May:", sorted(may.usage_pct)[:8])
print("June codes unmapped to iso3 names:", [c for c in jun.geo_id.unique() if c not in name3])
# entry/exit across weekly releases
sets = {r: set(w.index.dropna()) for r, w in wk.items()}
ge200 = {r: set(w[w.usage_count>=200].index.dropna()) for r, w in wk.items()}
all_rows = set.intersection(*sets.values()); all_200 = set.intersection(*ge200.values())
print("\nweekly releases: countries with any row in all three:", len(all_rows), "| >=200 in all three:", len(all_200))
for r in sets:
    others = set.union(*[sets[q] for q in sets if q != r])
    print(f"  only-in-{r}:", sorted(sets[r]-others), "| missing-from-{r}:", sorted(set.intersection(*[sets[q] for q in sets if q != r]) - sets[r]))
# >=200 churn
for r in ge200:
    print(f"  >=200 in {r}: {len(ge200[r])}")
print("  >=200 in some but not all:", sorted(set.union(*ge200.values()) - all_200))
junA, junM = set(apr.index), set(may.index)
print("\nJune release: Apr countries", len(junA), "May", len(junM), "both", len(junA & junM), "| Apr-only:", sorted(junA-junM), "| May-only:", sorted(junM-junA))
full = all_200 & junA & junM
print("Countries >=200 in all three weekly releases AND published in both Apr and May 2026:", len(full))
# Build the overlapping-sample table
pop = pd.read_csv(os.path.join(D, "release_2025_09_15__working_age_pop_2024_country.csv"))
print("pop file columns:", list(pop.columns)); 
pc = [c for c in pop.columns if "iso" in c.lower() or "code" in c.lower()]; vc = [c for c in pop.columns if "pop" in c.lower() and c not in pc]
print("using", pc, vc)
pop3 = pop.set_index(pc[0])[vc[0]].astype(float)
if len(pop3.index[0]) == 2: pop3.index = pop3.index.map(a2to3)
share = pop3 / pop3.sum()
rows = []
for c in sorted(set.union(*sets.values()) | junA | junM):
    r = {"iso3": c, "name": name3.get(c, "")}
    for rel, w in wk.items():
        if c in w.index:
            r[f"count_{rel}"] = w.loc[c, "usage_count"]; r[f"pct_{rel}"] = w.loc[c, "usage_pct"]
            r[f"aui_{rel}_own"] = (w.loc[c, "usage_pct"]/100) / share.get(c, np.nan)
    for lab, t in [("2026-04", apr), ("2026-05", may)]:
        if c in t.index:
            r[f"pct_{lab}"] = t.loc[c, "usage_pct"]; r[f"aui_{lab}_pub"] = t.loc[c, "usage_per_capita_index"]
            r[f"implied_popshare_{lab}"] = (t.loc[c, "usage_pct"]/100) / t.loc[c, "usage_per_capita_index"] if t.loc[c, "usage_per_capita_index"] else np.nan
    r["wb2024_popshare"] = share.get(c, np.nan)
    r["in_full_overlap"] = c in full
    rows.append(r)
tab = pd.DataFrame(rows)
tab.to_csv(os.path.join(O, "country_sample_all_releases.csv"), index=False)
tab[tab.in_full_overlap].to_csv(os.path.join(O, "overlapping_country_sample.csv"), index=False)
# denominator check: implied pop share in June vs WB 2024 share
chk = tab.dropna(subset=["implied_popshare_2026-05", "wb2024_popshare"])
ratio = chk["implied_popshare_2026-05"] / chk["wb2024_popshare"]
print("\nJune denominator check (implied pop share / WB2024 share), n=", len(chk), "median", round(ratio.median(),3), "IQR", round(ratio.quantile(.25),3), round(ratio.quantile(.75),3), "min", round(ratio.min(),3), "max", round(ratio.max(),3))
big = chk[chk.wb2024_popshare > 0.005]; rb = big["implied_popshare_2026-05"]/big["wb2024_popshare"]
print("  among countries with >0.5%% of world working-age pop (n=%d): median %.3f, range %.3f-%.3f" % (len(big), rb.median(), rb.min(), rb.max()))
chkA = tab.dropna(subset=["implied_popshare_2026-04", "wb2024_popshare"]); rA = chkA["implied_popshare_2026-04"]/chkA["wb2024_popshare"]
bigA = chkA[chkA.wb2024_popshare > 0.005]; rbA = bigA["implied_popshare_2026-04"]/bigA["wb2024_popshare"]
print("  APRIL: all n=%d median %.3f IQR %.3f-%.3f | big countries n=%d median %.3f range %.3f-%.3f" % (len(chkA), rA.median(), rA.quantile(.25), rA.quantile(.75), len(bigA), rbA.median(), rbA.min(), rbA.max()))
# validation of own AUI against the official Sept-2025 enriched file
en = pd.read_csv(os.path.join(D, "release_2025_09_15__aei_enriched_claude_ai_2025-08-04_to_2025-08-11.csv"), low_memory=False, keep_default_na=False, na_values=[""])
off = en[(en.geography=="country")&(en.facet=="country")&(en.variable=="usage_per_capita_index")].set_index("geo_id")["value"]
own = tab.set_index("iso3")["aui_2025-09-15_own"]
j = pd.concat([off.rename("official"), own.rename("own")], axis=1).dropna()
print("\nVALIDATION own AUI vs official enriched AUI (Sept 2025): n=%d, max abs diff %.4f, max rel diff %.4f" % (len(j), (j.official-j.own).abs().max(), ((j.official-j.own).abs()/j.official).max()))
print("  official AUI published for n countries:", len(off), "| enriched usage_tier counts:", dict(en[(en.geography=="country")&(en.facet=="country")&(en.variable=="usage_tier")].value.value_counts().sort_index()))
# published-coverage of usage
print("\nusage_pct published sums: ", {rel: round(w.usage_pct.sum(),2) for rel, w in wk.items()}, "| Apr26", round(apr.usage_pct.sum(),2), "May26", round(may.usage_pct.sum(),2))
# rank stability
common = tab[tab.in_full_overlap].set_index("iso3")
cols = [c for c in common.columns if c.startswith("aui_")]
print("\nAUI columns:", cols)
print(common[cols].corr(method="spearman").round(3).to_string())
print("\nTop 15 by own AUI 2025-09-15 vs published AUI May 2026:")
print(common.sort_values("aui_2025-09-15_own", ascending=False)[["name"]+cols].head(15).round(2).to_string())
print("\nlargest absolute AUI moves (own Aug-2025 -> own Feb-2026) among overlap:")
common["d_aug_feb"] = common["aui_2026-03-24_own"] - common["aui_2025-09-15_own"]
print(common.sort_values("d_aug_feb")[["name","aui_2025-09-15_own","aui_2026-01-15_own","aui_2026-03-24_own","aui_2026-05_pub","d_aug_feb"]].round(2).iloc[list(range(6))+list(range(-6,0))].to_string())

# ---- June AUI definition check: are shares renormalised to the published set? ----
P_pub = {"2026-04": share.reindex(list(junA)).sum(), "2026-05": share.reindex(list(junM)).sum()}
U_pub = {"2026-04": apr.usage_pct.sum()/100, "2026-05": may.usage_pct.sum()/100}
for m in P_pub:
    print(f"\n{m}: published usage coverage U_pub={U_pub[m]:.4f}; WB2024 working-age pop share of published set P_pub={P_pub[m]:.4f}; predicted implied/WB ratio if both shares renormalised = {U_pub[m]/P_pub[m]:.4f}; if only usage renormalised = {U_pub[m]:.4f}")
# harmonised June AUI on the weekly (global-relative) definition: u_c/p_c with u_c = usage_pct/100 (global-relative), p_c = WB2024 share
for lab in ["2026-04", "2026-05"]:
    tab[f"aui_{lab}_harmonised"] = (tab[f"pct_{lab}"]/100) / tab["wb2024_popshare"]
common = tab[tab.in_full_overlap].set_index("iso3")
hc = ["aui_2025-09-15_own", "aui_2026-01-15_own", "aui_2026-03-24_own", "aui_2026-04_harmonised", "aui_2026-05_harmonised"]
print("\nHarmonised (all global-relative, WB2024 denominator) Spearman:"); print(common[hc].corr(method="spearman").round(3).to_string())
print("Pearson of log AUI:"); print(np.log(common[hc]).corr().round(3).to_string())
print("\nmedian abs log change between consecutive observations (overlap sample):")
for a, b in zip(hc[:-1], hc[1:]):
    d = np.log(common[b]) - np.log(common[a]); print(f"  {a} -> {b}: median |dlog| {d.abs().median():.3f}, IQR of dlog [{d.quantile(.25):.3f}, {d.quantile(.75):.3f}], mean dlog {d.mean():+.3f}")
# rounding-error bound in June for small published countries
for lab, t in [("2026-04", apr), ("2026-05", may)]:
    pct = t.usage_pct; print(f"  {lab}: countries with usage_pct <= 0.05 (rounding error >= 10%): {(pct<=0.05).sum()} of {len(pct)}; <= 0.10 (>=5%): {(pct<=0.10).sum()}")
tab.to_csv(os.path.join(O, "country_sample_all_releases.csv"), index=False)
tab[tab.in_full_overlap].to_csv(os.path.join(O, "overlapping_country_sample.csv"), index=False)
print("\nsaved; overlap n =", int(tab.in_full_overlap.sum()))
