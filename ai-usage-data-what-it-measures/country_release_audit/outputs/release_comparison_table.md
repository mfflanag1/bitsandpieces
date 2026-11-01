# Release-comparison table — Anthropic Economic Index country-level usage data (inspected 1 November 2026)

Every cell comes from the downloaded observation files or the release documentation; report-page statements are marked as such. Counts include Namibia (ISO-2 'NA').

| Item | 3rd, 2025-09-15 | 4th, 2026-01-15 | 5th, 2026-03-24 | 6th 'Cadences', 2026-06-26 |
|---|---|---|---|---|
| Collection window | 2025-08-04 to 08-11 (7 days) | 2025-11-13 to 11-20 (7 days) | 2026-02-05 to 02-12 (7 days) | calendar months April and May 2026 (date_end exclusive); report text: conversations sampled 10 Apr–10 Jun 2026 |
| Platform coverage (data file) | Claude AI (Free and Pro) | Claude AI (Free and Pro) | Claude AI (Free, Pro, and Max) | Claude chat and Cowork (Free, Pro, Max) on Claude.ai and the desktop app; Claude Code and API excluded from geography |
| Platform coverage (report/appendix) | Free and Pro | **Free, Pro and Max** (conflicts with the data file) | 'paid Claude.ai accounts have access to all model classes'; plans not restated | consumer Free/Pro/Max accounts, chat + Cowork |
| Sample design | random sample of 1,000,000 conversations, trust-and-safety flags excluded; VPN/anycast/hosting excluded; IP geolocation | same; 1,000,000 | same; 1,000,000 | continuous telemetry: 'a fixed number of conversations every hour'; rate not published; sampled total not published |
| Country-level usage variables | usage_count, usage_pct (raw); AUI, per-capita, tier in a published enriched file | usage_count, usage_pct only (no enriched file) | usage_count, usage_pct only | usage_pct (rounded to 2 dp) and usage_per_capita_index only; no counts |
| Sum of country usage_count | 964,494 | 999,875 | 989,313 | not available |
| Countries with any row | 173 | 174 | 178 | 114 (Apr), 121 (May) |
| Countries at or above 200 sampled conversations | 116 | 119 | 119 | unknown (counts withheld); published set 114/121 |
| Smallest published count | 16 | 15 | 15 | usage_pct 0.03 (Apr), 0.02 (May) |
| Suppression / publication rules | privacy filter: cells with fewer than 15 conversations and 5 unique accounts removed; 200-observation floor applied only in figures/enrichment | same; Seychelles dropped for abusive traffic | no minimum-observation statement in data documentation; same 15-floor visible in data | 'aggregation thresholds and the geography sample floor' both required; numeric values not published; missing row ≠ zero |
| Unknown-geography or unpublished share of sample | 15.66% (not_classified row) | 15.66% | 18.16% + 0.23% 'NONE' | 17.97% (Apr), 12.51% (May) unpublished |
| Denominator for the usage index | World Bank population 15–64, 2024 vintage, Taiwan added from national statistics (documented, file supplied) | 'World Bank' working-age population; vintage and file not supplied | working-age population; source not documented | working-age (15–64) population share; source not documented; **both shares renormalised to the published country set** (verified: implied/WB-2024 ratio 0.853 Apr, 0.899 May vs predicted 0.853, 0.900) |
| Classifier / taxonomy | Sonnet 4; O*NET 2010 SOC | Sonnet 4.5 | O*NET 2019 SOC codes | new two-step O*NET classifier, O*NET 30.2, new request clusters, longer transcript window |
| Geography added | country, US state, global | country-state (ISO 3166-2 worldwide) added | same | subregion; AUI only for US states at that grain |

## Overlapping country sample (112 countries)

Countries with at least 200 sampled conversations in each of the three weekly releases AND a published row in both April and May 2026. 166 countries have a row in all three weekly files; 113 clear 200 in all three; 112 of those are published in both 2026 months. Countries that cross the 200 floor between releases: HTI, LAO, MNE, MNG, REU, SYC, TGO, TTO. May-2026-only publications: BWA, COG, HTI, MOZ, NAM, TGO, TTO.

AGO, ALB, ARE, ARG, ARM, AUS, AUT, AZE, BEL, BEN, BFA, BGD, BGR, BHR, BIH, BOL, BRA, CAN, CHE, CHL, CIV, CMR, COL, CRI, CYP, CZE, DEU, DNK, DOM, DZA, ECU, EGY, ESP, EST, FIN, FRA, GBR, GEO, GHA, GRC, GTM, HND, HRV, HUN, IDN, IND, IRL, IRQ, ISR, ITA, JAM, JOR, JPN, KAZ, KEN, KGZ, KHM, KOR, KWT, LBN, LKA, LTU, LUX, LVA, MAR, MDA, MDG, MEX, MKD, MLT, MUS, MYS, NGA, NLD, NOR, NPL, NZL, OMN, PAK, PAN, PER, PHL, POL, PRI, PRT, PRY, PSE, QAT, ROU, RWA, SAU, SEN, SGP, SLV, SRB, SVK, SVN, SWE, THA, TUN, TUR, TWN, TZA, UGA, UKR, URY, USA, UZB, VNM, ZAF, ZMB, ZWE

Per-country values (counts, shares, own index on the WB-2024 denominator, published June index, harmonised June index) are in `output/overlapping_country_sample.csv`; all 190 geographies in `output/country_sample_all_releases.csv`.

## Between-release movement on the overlap sample

| Step | median Poisson sd of Δlog share | median abs Δlog share | share of countries with abs z > 3 | sd of Δlog | implied non-sampling sd |
|---|---|---|---|---|---|
| Aug 2025 → Nov 2025 | 0.033 | 0.109 | 0.56 (0.87 among counts ≥ 5,000) | 0.188 | 0.182 |
| Nov 2025 → Feb 2026 | 0.033 | 0.127 | 0.57 (0.84 among counts ≥ 5,000) | 0.230 | 0.226 |
| Feb 2026 → Apr 2026 (harmonised) | n/a (no counts) | 0.172 | n/a | — | — |
| Apr 2026 → May 2026 (harmonised) | n/a | 0.134; mean Δlog +0.133 | n/a | — | — |

Rank stability: Spearman correlations of the index across the five observations are 0.95–0.98 (harmonised). Aug 2025 → Feb 2026 mean Δlog index: Europe (30 countries) +0.148 with 87% positive; Southern-hemisphere group (10) −0.326 with 0% positive; other (72) −0.075. The April → May mean rise of +0.133 coincides with the unpublished share falling from 17.97% to 12.51%.
