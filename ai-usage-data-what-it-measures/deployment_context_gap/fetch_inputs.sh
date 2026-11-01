#!/bin/sh
# Download the public inputs into data/ (same layout the notebooks expect) and verify them.
# AEI: Hugging Face dataset Anthropic/EconomicIndex (data CC BY, code MIT).
# HATCH 2.0: Zenodo record 10.5281/zenodo.19579793 (CC BY 4.0); download the archive by hand
#   and save it as data/technology_diffusion/hatch_2_0/HATCH_2_0.zip.
set -e
cd "$(dirname "$0")"
HF=https://huggingface.co/datasets/Anthropic/EconomicIndex/resolve/main
get() { mkdir -p "$(dirname "$2")"; [ -f "$2" ] || curl -L --fail -o "$2" "$HF/$1"; }
get release_2026_01_15/data/intermediate/aei_raw_claude_ai_2025-11-13_to_2025-11-20.csv data/ai_exposure/anthropic_economic_index/aei_raw_claude_ai.csv
get release_2026_01_15/data/intermediate/aei_raw_1p_api_2025-11-13_to_2025-11-20.csv data/ai_exposure/aei_vintages/aei_api_2025_11.csv
get release_2026_06_26/data/aei_claude_ai_2026-06-26.csv data/ai_exposure/aei_vintages/release_2026_06_26/aei_claude_ai_2026-06-26.csv
get release_2026_06_26/data/aei_1p_api_2026-06-26.csv data/ai_exposure/aei_vintages/release_2026_06_26/aei_1p_api_2026-06-26.csv
shasum -a 256 -c SHA256SUMS_inputs.txt
