#!/usr/bin/env bash
# Turn the figures of the guides (docs/{ml,civil,mechanics}-guide/*.svg) and of the general
# documents (docs/figures/*.svg) into PDF files for the Beamer slides, in docs/slides/build/figures/
# and its folders civil/, mechanics/ and general/. Needs rsvg-convert (Debian, Ubuntu: librsvg2-bin).
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p docs/slides/build/figures/{civil,mechanics,general}
for svg in docs/ml-guide/*.svg; do
  rsvg-convert -f pdf -o "docs/slides/build/figures/$(basename "$svg" .svg).pdf" "$svg"
done
for svg in docs/civil-guide/*.svg; do
  rsvg-convert -f pdf -o "docs/slides/build/figures/civil/$(basename "$svg" .svg).pdf" "$svg"
done
for svg in docs/mechanics-guide/*.svg; do
  rsvg-convert -f pdf -o "docs/slides/build/figures/mechanics/$(basename "$svg" .svg).pdf" "$svg"
done
for svg in docs/figures/*.svg; do
  rsvg-convert -f pdf -o "docs/slides/build/figures/general/$(basename "$svg" .svg).pdf" "$svg"
done
echo "slide figures: $(find docs/slides/build/figures -name "*.pdf" | wc -l) PDF files"
