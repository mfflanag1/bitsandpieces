#!/bin/sh
# Download and hash-check every third-party input. Nothing here is redistributed
# by this repository. Run from the pipeline/ directory. Needs curl and Python 3.
set -e
PY=${PY:-python3}

# 1. SPARC Tables 1 and 2 (Lelli, McGaugh & Schombert 2016); pilot.py checks SHA-256.
mkdir -p galaxies/data
"$PY" galaxies/pilot.py --fetch > /dev/null

# 2. Apertif Wide-area Extragalactic Survey ring tables (Haubner et al. 2026, CDS J/A+A/714/A250).
#    check.py normalises the VizieR TSV and checks SHA-256 of the result.
mkdir -p galaxies/apertif/data
"$PY" galaxies/apertif/check.py --fetch > /dev/null

# Steps 3-5 are needed only for the DDO 168 cube experiments (about 890 MB of cubes).
if [ "$1" != "--cubes" ]; then
  echo "Survey tables fetched. Re-run with --cubes for the LITTLE THINGS inputs."
  exit 0
fi

# 3. LITTLE THINGS naturally weighted H I cubes of DDO 154 and DDO 168 (NRAO).
"$PY" cube-pilot/fetch_cubes.py

# 4. Iorio et al. (2017) author release of the rotation-curve tables.
ZIP=cube-pilot/reference/finalrot.zip
curl -fLsS --retry 2 -o "$ZIP" "https://www.dropbox.com/scl/fi/7capwt3f9qndara3hkxos/finalrot.zip?rlkey=4x27ycq0629j50vlqnlwo3cxe&dl=1"
echo "d4c456c65801f65742a6c5b2b377cbd7c05b30db1acca75523554d0b98ce2285  $ZIP" | shasum -a 256 -c -

# 5. Iorio et al. arXiv:1611.03865 PDF; disk geometry is re-extracted from its vector figures
#    (needs Poppler's pdftocairo). The PDF is used locally and never redistributed.
PDF=cube-pilot/reference/1611.03865.pdf
curl -fLsS --retry 2 -o "$PDF" "https://arxiv.org/pdf/1611.03865"
echo "ad536be07bb0ad935d074e10a710b7264aa1250a9743021063ab4bb7653a2b62  $PDF" | shasum -a 256 -c -
"$PY" cube-pilot/reference/reproduce.py --geometry-pdf "$PDF"
echo "All inputs fetched and verified."
