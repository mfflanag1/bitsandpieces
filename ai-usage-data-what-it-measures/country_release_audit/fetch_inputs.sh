#!/bin/sh
# Fetch the public AEI files the audit reads (Hugging Face dataset Anthropic/EconomicIndex;
# data CC BY, code MIT) into data_raw/ under the flat names the scripts expect, then verify.
# Run:  sh fetch_inputs.sh && cd code && for s in inspect_releases overlap_and_floor residual_and_season; do
#         python3 -I -B $s.py ../data_raw ../outputs; done && python3 -I -B noise_vs_change.py ../outputs
set -e
cd "$(dirname "$0")"
HF=https://huggingface.co/datasets/Anthropic/EconomicIndex/resolve/main
mkdir -p data_raw
get() { [ -f "data_raw/$2" ] || curl -L --fail -o "data_raw/$2" "$HF/$1"; }
get release_2025_09_15/data/intermediate/aei_raw_claude_ai_2025-08-04_to_2025-08-11.csv release_2025_09_15__aei_raw_claude_ai_2025-08-04_to_2025-08-11.csv
get release_2025_09_15/data/output/aei_enriched_claude_ai_2025-08-04_to_2025-08-11.csv release_2025_09_15__aei_enriched_claude_ai_2025-08-04_to_2025-08-11.csv
get release_2025_09_15/data/intermediate/iso_country_codes.csv release_2025_09_15__iso_country_codes.csv
get release_2025_09_15/data/intermediate/working_age_pop_2024_country.csv release_2025_09_15__working_age_pop_2024_country.csv
get release_2026_01_15/data/intermediate/aei_raw_claude_ai_2025-11-13_to_2025-11-20.csv release_2026_01_15__aei_raw_claude_ai_2025-11-13_to_2025-11-20.csv
get release_2026_03_24/data/aei_raw_claude_ai_2026-02-05_to_2026-02-12.csv release_2026_03_24__aei_raw_claude_ai_2026-02-05_to_2026-02-12.csv
get release_2026_06_26/data/aei_claude_ai_2026-06-26.csv release_2026_06_26__aei_claude_ai_2026-06-26.csv
cd data_raw && shasum -a 256 -c ../SHA256SUMS_inputs.txt
