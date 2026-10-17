# Input sources

The code checks five locked inputs by byte count and SHA-256 before it parses anything. Put them under one directory (for example `raw/`) at the paths below; `fetch_inputs.py` does this.

| Path under `raw/` | Bytes | SHA-256 | Owner and link | Status, 26 Nov 2026 |
|---|---:|---|---|---|
| `bea_ilpa_2026/production_account_1997_2024.xlsx` | 464,519 | `00ec79ec…32a86a` | BEA–BLS ILPA, "Production Account Tables, 1997–2024": https://www.bea.gov/sites/default/files/2026-04/BEA-BLS-industry-level-production-account-1997-2024.xlsx | Downloaded today; **hash matches**. Public domain (BEA FAQ 145). |
| `bea_ilpa_2026/contributions_1998_2024.xlsx` | 378,319 | `1e8b988c…4c039408` | BEA–BLS ILPA, "Contributions Tables, 1998–2024": https://www.bea.gov/sites/default/files/2026-04/BEA-BLS-industry-level-production-account-1998-2024-CONTR.xlsx | Downloaded today; **hash matches**. Public domain. |
| `bea_ilpa_2025/scb_1997_2023.html` | 106,567 | `d6389564…40a78407461e` | BEA, *Survey of Current Business*, April 2025 ILPA article: https://apps.bea.gov/scb/issues/2025/04-april/0425-integrated-industry-level-production.htm | The live page is now 108,381 bytes (different hash; the October 2026 check found the table cells unchanged). The exact locked copy is shipped in `bea_snapshot/`. Public domain. |
| `euklems_intanprod/us_growth_accounts.xlsx` | 954,894 | `d427ae52…330413c6ca1` | EUKLEMS & INTANProd, U.S. "Growth Accounts Extended": https://www.dropbox.com/s/sbqj0ilaciajgw2/US_growth%20accounts.xlsx?dl=1 | Downloaded today; **hash matches**. Reuse terms not found; not redistributed. |
| `euklems_intanprod/all_countries_growth_accounts_2025.csv` | 297,155,125 | `16cdaf12…3686c6f1` | EUKLEMS & INTANProd, all countries "Growth Accounts Extended": https://www.dropbox.com/s/w0mdttie9kjlh82/growth%20accounts.csv?dl=1 | Server reports the same byte count today; the hash was not re-checked (297 MB, not downloaded). Reuse terms not found; not redistributed. |

The full hashes are in `fetch_inputs.py` and in `scripts/reproduce_measured_intangible_note.py` (`LOCK`).

The EUKLEMS portal (https://euklems-intanprod-llee.luiss.it/) returned HTTP 500 today. No licence or redistribution terms were found for it in October 2026, nor in a web search today. So this folder ships no EUKLEMS bytes and no table derived from them. It ships only the numbers quoted in the brief and the SHA-256 of the five frozen EUKLEMS-derived tables (`results/FROZEN_TABLES_SHA256.txt`). A rebuilt table can be checked against those hashes.
