#!/usr/bin/env python3
"""Build the PDF of a guide, with Chrome or Chromium.

    pip install markdown
    python3 scripts/build_guide_pdf.py [--guide civil-engineering] [--out site/civil-engineering.pdf]

The pages have the size of the screen of a reMarkable 2 (1404 x 1872 pixels at 226 per inch), so
that the text needs no zoom there; the PDF also has an outline. Black text, no coloured text: the
figures carry their meaning by labels and hatching. Run by the Docs workflow.
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from build_site import ROOT, render

#: Each guide and the folder of its figures.
GUIDES = {"machine-learning": "ml-guide", "civil-engineering": "civil-guide",
          "mechanics": "mechanics-guide"}
SITE = "https://englib-community.github.io/Englib/"
BROWSERS = ("google-chrome", "google-chrome-stable", "chromium", "chromium-browser")
CSS = """
@page { size: 157.8mm 210.4mm; margin: 11mm 10mm 13mm;
        @bottom-center { content: counter(page); font: 9pt sans-serif; } }
body { font: 10.5pt/1.45 "DejaVu Serif", Georgia, serif; color: #000; margin: 0; }
h1, h2, h3 { font-family: "DejaVu Sans", Arial, sans-serif; line-height: 1.2;
             break-after: avoid; }
h1 { font-size: 20pt; break-before: page; margin: 0 0 8pt; }
h1:first-of-type { break-before: auto; }
h2 { font-size: 14.5pt; margin: 18pt 0 6pt; }
h3 { font-size: 12pt; margin: 14pt 0 4pt; }
hr { display: none; }
#contents ~ p { font-size: 9.3pt; line-height: 1.35; margin: 3pt 0; }
hr ~ p, hr ~ * p { font-size: 10.5pt !important; margin: 7pt 0 !important; }
p, li { orphans: 2; widows: 2; }
a { color: #000; text-decoration: underline; text-decoration-thickness: .4pt; }
code, pre { font-family: "DejaVu Sans Mono", monospace; }
code { font-size: 8.8pt; overflow-wrap: anywhere; }
pre { font-size: 7.9pt; line-height: 1.32; border: .6pt solid #000; border-radius: 3pt;
      padding: 5pt 6pt; white-space: pre-wrap; overflow-wrap: anywhere; orphans: 5; widows: 5; }
pre code { font-size: inherit; }
table { border-collapse: collapse; width: 100%; font-size: 9pt; margin: 8pt 0; }
th, td { border: .5pt solid #000; padding: 3pt 5pt; text-align: left; vertical-align: top; }
tr { break-inside: avoid; }
td code { font-size: 7.8pt; }
blockquote { margin: 8pt 0; padding: 0 10pt; border-left: 2.5pt solid #000; }
img { display: block; width: 94mm; max-width: 100%; max-height: 160mm; margin: 6pt auto;
      break-inside: avoid; }
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--guide", choices=sorted(GUIDES), default="machine-learning")
    ap.add_argument("--out")
    args = ap.parse_args()
    folder = GUIDES[args.guide]
    out = (ROOT / (args.out or f"site/{args.guide}.pdf")).resolve()
    browser = next((b for b in BROWSERS if shutil.which(b)), None)
    if browser is None:
        print("guide pdf: no Chrome or Chromium found")
        return 1
    title, body = render(f"docs/{args.guide}.md")
    # Links to other pages go to the website; the figures are read here.
    body = re.sub(r'href="(?!#|[a-z]+:)', f'href="{SITE}', body)
    body = body.replace(f'src="{folder}/', f'src="{(ROOT / "docs" / folder).as_uri()}/')
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="guide-") as tmp:
        page = Path(tmp) / "guide.html"
        page.write_text(f'<!doctype html><html lang="en"><head><meta charset="utf-8"><title>{title}'
                        f'</title><style>{CSS}</style></head><body>{body}</body></html>',
                        encoding="utf-8")
        subprocess.run([browser, "--headless", "--disable-gpu", "--no-sandbox",
                        f"--user-data-dir={tmp}/profile", "--no-pdf-header-footer",
                        "--allow-file-access-from-files", "--generate-pdf-document-outline",
                        f"--print-to-pdf={out}", page.as_uri()],
                       check=True, capture_output=True, timeout=300)
    print(f"guide pdf: {out} ({out.stat().st_size // 1024} kB)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
