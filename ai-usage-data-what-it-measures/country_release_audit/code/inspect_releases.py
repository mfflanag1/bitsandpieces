import pandas as pd, numpy as np, json, sys, os
D = sys.argv[1]; O = sys.argv[2]
files = {
 "2025-09-15": "release_2025_09_15__aei_raw_claude_ai_2025-08-04_to_2025-08-11.csv",
 "2026-01-15": "release_2026_01_15__aei_raw_claude_ai_2025-11-13_to_2025-11-20.csv",
 "2026-03-24": "release_2026_03_24__aei_raw_claude_ai_2026-02-05_to_2026-02-12.csv",
 "2026-06-26": "release_2026_06_26__aei_claude_ai_2026-06-26.csv",
}
summary = {}
tables = {}
for rel, f in files.items():
    df = pd.read_csv(os.path.join(D, f), low_memory=False, keep_default_na=False, na_values=[""])
    print("\n=====", rel, f, df.shape); print("columns:", list(df.columns))
    s = {"rows": int(len(df)), "columns": list(df.columns)}
    for c in ["platform_and_product", "source_id", "geography", "geo_level", "date_start", "date_end"]:
        if c in df.columns:
            vc = df[c].value_counts(dropna=False)
            print(c, "->", dict(vc.head(12)))
            s[c] = {str(k): int(v) for k, v in vc.head(12).items()}
    if "geography" in df.columns:   # old schema
        cty = df[(df.geography == "country")]
        print("country-level facets:", dict(cty.facet.value_counts()))
        base = cty[cty.facet == "country"]
        print("country facet variables:", dict(base.variable.value_counts()))
        s["country_variables"] = {str(k): int(v) for k, v in base.variable.value_counts().items()}
        piv = base.pivot_table(index=["geo_id", "date_start", "date_end"], columns="variable", values="value", aggfunc="first").reset_index()
        # how many countries have ANY content-facet row (i.e., survived the enrichment threshold in the raw file?)
        content = cty[cty.facet != "country"].groupby("geo_id").size().rename("content_rows")
        piv = piv.merge(content, left_on="geo_id", right_index=True, how="left")
        piv["release"] = rel; piv["code_type"] = "iso2"
    else:  # June 2026 schema
        cty = df[df.geo_level == "country"]
        print("country-level categories:", dict(cty.category_name.value_counts()))
        base = cty[cty.category_name == "overall"]
        print("overall metrics at country level:", dict(base.metric_id.value_counts()))
        s["country_variables"] = {str(k): int(v) for k, v in base.metric_id.value_counts().items()}
        piv = base.pivot_table(index=["geo_id", "date_start", "date_end"], columns="metric_id", values="value", aggfunc="first").reset_index()
        content = cty[cty.category_name != "overall"].groupby(["geo_id", "date_start"]).size().rename("content_rows").reset_index()
        piv = piv.merge(content, on=["geo_id", "date_start"], how="left")
        piv["release"] = rel; piv["code_type"] = "iso3"
    print("country rows (geo x period):", len(piv), "| distinct countries:", piv.geo_id.nunique())
    for per, g in piv.groupby(["date_start", "date_end"]):
        line = {"countries_with_row": int(len(g))}
        if "usage_count" in g: 
            uc = g.usage_count.dropna()
            line.update({"usage_count_n": int(len(uc)), "usage_count_min": float(uc.min()), "usage_count_median": float(uc.median()), "usage_count_max": float(uc.max()),
                         "n_ge_200": int((uc >= 200).sum()), "n_lt_200": int((uc < 200).sum()), "sum_usage_count": float(uc.sum())})
        if "usage_pct" in g:
            up = g.usage_pct.dropna(); line.update({"usage_pct_n": int(len(up)), "usage_pct_min": float(up.min()), "usage_pct_sum": float(up.sum())})
        if "usage_per_capita_index" in g:
            ui = g.usage_per_capita_index.dropna(); line.update({"aui_n": int(len(ui)), "aui_min": float(ui.min()), "aui_max": float(ui.max())})
        line["n_with_content_rows"] = int(g.content_rows.notna().sum())
        print("  period", per, line)
        s.setdefault("periods", {})[f"{per[0]}..{per[1]}"] = line
    summary[rel] = s
    piv.to_csv(os.path.join(O, f"country_rows_{rel}.csv"), index=False)
    tables[rel] = piv
json.dump(summary, open(os.path.join(O, "release_inspection_summary.json"), "w"), indent=1, default=str)
# iso code map
iso = pd.read_csv(os.path.join(D, "release_2025_09_15__iso_country_codes.csv"))
print("\niso file columns:", list(iso.columns)); print(iso.head(3).to_string())
