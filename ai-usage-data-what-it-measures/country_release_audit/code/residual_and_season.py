import pandas as pd, numpy as np, os, sys
D, O = sys.argv[1], sys.argv[2]
for rel, f in {"2025-09-15":"release_2025_09_15__aei_raw_claude_ai_2025-08-04_to_2025-08-11.csv","2026-01-15":"release_2026_01_15__aei_raw_claude_ai_2025-11-13_to_2025-11-20.csv","2026-03-24":"release_2026_03_24__aei_raw_claude_ai_2026-02-05_to_2026-02-12.csv"}.items():
    df = pd.read_csv(os.path.join(D,f), low_memory=False, keep_default_na=False, na_values=[""])
    g = df[(df.facet=="country")&(df.variable.isin(["usage_count","usage_pct"]))]
    odd = g[~g.geo_id.str.fullmatch(r"[A-Z]{2}")]
    print(rel, "non-ISO country rows:", odd[["geo_id","geography","variable","value"]].to_string(index=False).replace("\n","; "))
    glob = df[(df.geography=="global")&(df.facet=="country")&(df.variable=="usage_count")]
    print("   global usage_count row:", glob.value.tolist()[:3], "| sum of country usage_count:", g[g.variable=="usage_count"].value.sum())
jun = pd.read_csv(os.path.join(D,"release_2026_06_26__aei_claude_ai_2026-06-26.csv"), low_memory=False, keep_default_na=False, na_values=[""])
gl = jun[(jun.geo_level=="global")&(jun.category_name=="overall")]
print("June global overall metrics:", sorted(gl.metric_id.unique())[:6], "...; any usage_count-like?", [m for m in gl.metric_id.unique() if "count" in m or "usage" in m])
# seasonality: Aug->Feb dlog by group on the overlap
tab = pd.read_csv(os.path.join(O,"overlapping_country_sample.csv"), keep_default_na=False, na_values=[""]).set_index("iso3")
eu = set("AUT BEL BGR HRV CYP CZE DNK EST FIN FRA DEU GRC HUN IRL ITA LVA LTU LUX MLT NLD POL PRT ROU SVK SVN ESP SWE CHE NOR GBR ISL".split())
south = set("AUS NZL ZAF ARG BRA CHL URY PRY PER BOL".split())
d = np.log(tab["aui_2026-03-24_own"]) - np.log(tab["aui_2025-09-15_own"])
d2 = np.log(tab["aui_2026-01-15_own"]) - np.log(tab["aui_2025-09-15_own"])
for name, s in [("Europe", eu), ("Southern hemisphere", south), ("Other", set(tab.index)-eu-south)]:
    idx = [c for c in tab.index if c in s]
    print(f"  {name:20s} n={len(idx):3d}  mean dlog Aug25->Nov25 {d2[idx].mean():+.3f}  Aug25->Feb26 {d[idx].mean():+.3f}  (share positive Aug->Feb {np.mean(d[idx]>0):.2f})")
