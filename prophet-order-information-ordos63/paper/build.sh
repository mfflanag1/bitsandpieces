#!/bin/sh
# Builds ordos-63-order-information.pdf with pdfLaTeX (TeX Live 2026). Three passes.
# The fixed timestamp makes the PDF reproducible with the same TeX Live release.
set -eu
cd "$(dirname "$0")"
name=ordos-63-order-information
export SOURCE_DATE_EPOCH=1797191862
export FORCE_SOURCE_DATE=1
mkdir -p build
for pass in 1 2 3; do
  pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=build "$name.tex" >build/build.txt || { tail -40 build/build.txt; exit 1; }
done
if grep -E 'LaTeX Warning|Package .* Warning|Overfull|Underfull|undefined references|Missing character' "build/$name.log"; then
  echo 'Review the log above before distributing.' >&2
  exit 1
fi
cp "build/$name.pdf" "$name.pdf"
