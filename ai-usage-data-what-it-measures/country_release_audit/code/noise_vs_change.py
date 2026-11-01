import pandas as pd, numpy as np, os, sys
O = sys.argv[1]
t = pd.read_csv(os.path.join(O, "overlapping_country_sample.csv"), keep_default_na=False, na_values=[""]).set_index("iso3")
pairs = [("2025-09-15","2026-01-15"), ("2026-01-15","2026-03-24")]
out = []
for a, b in pairs:
    n1, n2 = t[f"count_{a}"], t[f"count_{b}"]
    dlog = np.log(t[f"pct_{b}"]) - np.log(t[f"pct_{a}"])          # change in global-relative share (denominator identical to AUI change)
    sd = np.sqrt(1/n1 + 1/n2)                                         # binomial/Poisson approx for log share
    z = dlog / sd
    out.append(dict(pair=f"{a}->{b}", n=len(t), median_sd_poisson=float(sd.median()), median_abs_dlog=float(dlog.abs().median()),
                    share_abs_z_gt2=float((z.abs()>2).mean()), share_abs_z_gt3=float((z.abs()>3).mean()),
                    sd_of_dlog=float(dlog.std()), implied_nonsampling_sd=float(np.sqrt(max(dlog.var() - (sd**2).mean(), 0)))))
    # by size class
    for lab, m in [("count<500", n1<500), ("500-5000", (n1>=500)&(n1<5000)), (">=5000", n1>=5000)]:
        out.append(dict(pair=f"{a}->{b}  [{lab}]", n=int(m.sum()), median_sd_poisson=float(sd[m].median()), median_abs_dlog=float(dlog[m].abs().median()),
                        share_abs_z_gt2=float((z[m].abs()>2).mean()), share_abs_z_gt3=float((z[m].abs()>3).mean()), sd_of_dlog=float(dlog[m].std()),
                        implied_nonsampling_sd=float(np.sqrt(max(dlog[m].var() - (sd[m]**2).mean(), 0)))))
res = pd.DataFrame(out); res.to_csv(os.path.join(O, "noise_vs_change.csv"), index=False)
print(res.round(3).to_string(index=False))
# not_classified / unpublished mass per release (from earlier runs, recorded here for the table)
print("\nunknown-geography or unpublished share of sample: Aug25 15.66%, Nov25 15.66%, Feb26 18.16% (+0.23% 'NONE'); Apr26 17.97% unpublished, May26 12.51% unpublished")
