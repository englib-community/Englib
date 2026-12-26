#!/usr/bin/env bash
# Turn the figures of the machine-learning guide (docs/ml-guide/*.svg) into PDF files for the Beamer
# slides, in docs/slides/build/figures/. Needs rsvg-convert (Debian, Ubuntu: librsvg2-bin).
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p docs/slides/build/figures
for svg in docs/ml-guide/*.svg; do
  rsvg-convert -f pdf -o "docs/slides/build/figures/$(basename "$svg" .svg).pdf" "$svg"
done
echo "slide figures: $(ls docs/slides/build/figures/*.pdf | wc -l) PDF files"
