#!/usr/bin/env python3
"""Build the slides: a PDF (Beamer, LuaLaTeX) and one self-contained HTML page.

    python3 scripts/build_slides.py                 # LaTeX, then the HTML
    python3 scripts/build_slides.py --pdf FILE      # HTML only, from a PDF built elsewhere (CI)

Writes docs/slides/build/englib-slides.pdf and docs/slides/build/englib-slides.html. The HTML
holds every slide as vector graphics (`pdftocairo -svg`, from poppler-utils) and the text of each
slide, with no outside file: save it once and it reads offline, on a phone or a computer. It
shows the slides one under the other, and full screen one at a time ("Present": arrow keys,
space, swipe or tap; Escape to leave).
"""

from __future__ import annotations

import argparse
import html
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SLIDES = ROOT / "docs" / "slides"
NAME = "englib-slides"
SITE = "https://englib-community.github.io/Englib/"
LINKS = [
    ("Website", SITE),
    ("GitHub", "https://github.com/englib-community/Englib"),
    ("PyPI", "https://pypi.org/project/englib-cert/"),
    ("Reservoir", "https://reservoir.lean-lang.org/@englib-community/englib"),
]

CSS = """
:root { --blue: #1F4E79; --bg: #e9edf1; }
* { box-sizing: border-box; }
html { -webkit-text-size-adjust: 100%; text-size-adjust: 100%; }
body { margin: 0; background: var(--bg); color: #222;
       font: 16px/1.45 system-ui, -apple-system, "Segoe UI", Roboto, sans-serif; }
header { position: sticky; top: 0; z-index: 2; background: var(--blue); color: #fff;
         display: flex; flex-wrap: wrap; gap: .4rem 1rem; align-items: center;
         padding: .5rem 1rem; }
header strong { margin-right: auto; }
header a, header button { color: #fff; font: inherit; background: none; border: 0;
                          padding: 0; cursor: pointer; text-decoration: underline; }
main { max-width: 1000px; margin: 0 auto; padding: .8rem; }
section { margin: 0 0 1.2rem; }
.slide { background: #fff; border-radius: 4px; box-shadow: 0 1px 4px #0003;
         line-height: 0; overflow: hidden; }
.slide svg { width: 100%; height: auto; display: block; }
details { margin: .3rem .2rem 0; font-size: .9rem; color: #444; }
details pre { white-space: pre-wrap; font: inherit; margin: .3rem 0; }
footer { text-align: center; font-size: .85rem; color: #555; padding: 0 1rem 2rem; }
body.present { background: #000; overflow: hidden; }
body.present header, body.present footer, body.present details { display: none; }
body.present main { max-width: none; padding: 0; }
body.present section { display: none; margin: 0; }
body.present section.on { display: flex; position: fixed; inset: 0;
                          align-items: center; justify-content: center; }
body.present .slide { width: min(100vw, calc(100vh * 16 / 9)); border-radius: 0; }
@media (max-width: 600px) {
  header { position: static; font-size: .9rem; }
  main { padding: .4rem; }
}
#count { position: fixed; right: .6rem; bottom: .4rem; color: #bbb; font-size: .8rem;
         display: none; z-index: 3; }
body.present @media (max-width: 600px) {
  header { position: static; font-size: .9rem; }
  main { padding: .4rem; }
}
#count { display: block; }
"""

JS = """
const S = [...document.querySelectorAll('main section')];
let i = 0;
const count = document.getElementById('count');
function show(k) {
  i = Math.max(0, Math.min(S.length - 1, k));
  S.forEach((s, j) => s.classList.toggle('on', j === i));
  count.textContent = (i + 1) + ' / ' + S.length;
}
function present(on) {
  document.body.classList.toggle('present', on);
  if (on) {
    const top = S.findIndex(s => s.getBoundingClientRect().bottom > 60);
    show(top < 0 ? 0 : top);
    if (document.documentElement.requestFullscreen) {
      document.documentElement.requestFullscreen().catch(() => {});
    }
  } else {
    if (document.fullscreenElement) document.exitFullscreen().catch(() => {});
    S[i].scrollIntoView();
  }
}
document.getElementById('present').onclick = () => present(true);
document.addEventListener('keydown', e => {
  if (!document.body.classList.contains('present')) return;
  if (['ArrowRight', 'ArrowDown', 'PageDown', ' ', 'Enter'].includes(e.key)) show(i + 1);
  else if (['ArrowLeft', 'ArrowUp', 'PageUp', 'Backspace'].includes(e.key)) show(i - 1);
  else if (e.key === 'Home') show(0);
  else if (e.key === 'End') show(S.length - 1);
  else if (e.key === 'Escape') present(false);
  else return;
  e.preventDefault();
});
document.addEventListener('fullscreenchange', () => {
  if (!document.fullscreenElement && document.body.classList.contains('present')) {
    present(false);
  }
});
let x0 = null;
document.addEventListener('touchstart', e => { x0 = e.touches[0].clientX; }, {passive: true});
document.addEventListener('touchend', e => {
  if (x0 === null || !document.body.classList.contains('present')) return;
  const dx = e.changedTouches[0].clientX - x0;
  if (Math.abs(dx) > 40) show(dx < 0 ? i + 1 : i - 1);
  x0 = null;
});
document.addEventListener('click', e => {
  if (!document.body.classList.contains('present') || e.target.closest('a')) return;
  show(e.clientX > window.innerWidth / 3 ? i + 1 : i - 1);
});
"""


def run(cmd: list[str], cwd: Path | None = None) -> None:
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout[-4000:] + proc.stderr[-4000:])
        raise SystemExit(f"failed: {' '.join(cmd)}")


def build_pdf(out: Path) -> Path:
    """Two LuaLaTeX runs (the progress bar and page count need the second)."""
    for _ in range(2):
        run(["lualatex", "-interaction=nonstopmode", "-halt-on-error",
             f"-output-directory={out}", f"{NAME}.tex"], cwd=SLIDES)
    return out / f"{NAME}.pdf"


def pages(pdf: Path) -> int:
    info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True, check=True)
    return int(re.search(r"^Pages:\s+(\d+)", info.stdout, re.M).group(1))


def slide_svg(pdf: Path, n: int, tmp: Path) -> str:
    """Page `n` as inline SVG; its ids get a prefix so that pages do not clash."""
    target = tmp / f"p{n}.svg"
    run(["pdftocairo", "-svg", "-f", str(n), "-l", str(n), str(pdf), str(target)])
    svg = target.read_text(encoding="utf-8")
    svg = re.sub(r"^<\?xml[^>]*>\s*", "", svg)
    p = f"s{n}-"
    svg = svg.replace('id="', f'id="{p}').replace('href="#', f'href="#{p}')
    svg = svg.replace("url(#", f"url(#{p}")
    return svg.replace("<svg ", f'<svg role="img" aria-labelledby="{p}t" ', 1)


def slide_text(pdf: Path, n: int) -> str:
    out = subprocess.run(["pdftotext", "-layout", "-f", str(n), "-l", str(n), str(pdf), "-"],
                         capture_output=True, text=True, check=True).stdout
    lines = [ln.rstrip() for ln in out.splitlines()]
    lines = [ln for ln in lines if ln.strip() and not re.fullmatch(r"\s*\d+/\d+\s*", ln)]
    return "\n".join(lines)


def build_html(pdf: Path, out: Path) -> Path:
    n = pages(pdf)
    sections = []
    with tempfile.TemporaryDirectory() as t:
        for k in range(1, n + 1):
            text = slide_text(pdf, k)
            title = text.strip().splitlines()[0].strip() if text.strip() else f"Slide {k}"
            title = re.sub(r"\s{2,}.*", "", title)
            sections.append(
                f'<section id="{k}"><div class="slide">'
                f'<title id="s{k}-t">{html.escape(title)}</title>'
                f"{slide_svg(pdf, k, Path(t))}</div>"
                f"<details><summary>Text of slide {k}</summary>"
                f"<pre>{html.escape(text)}</pre></details></section>")
    links = "".join(f'<a href="{u}">{html.escape(t)}</a>' for t, u in LINKS)
    page = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Englib: engineering calculations you do not have to take on trust (slides)</title>
<style>{CSS}</style></head>
<body><header><strong>Englib slides</strong>
<button id="present" type="button">Present</button>
<a href="{NAME}.pdf" download>PDF</a>
<a href="{NAME}.html" download>Save for offline</a>{links}</header>
<main>
{chr(10).join(sections)}
</main>
<div id="count"></div>
<footer>Englib · Apache License 2.0 · <a href="{SITE}">{SITE}</a><br>
Present: arrow keys, space, swipe or tap; Escape to leave.</footer>
<script>{JS}</script>
</body></html>
"""
    target = out / f"{NAME}.html"
    target.write_text(page, encoding="utf-8")
    return target


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--pdf", type=Path, help="use this PDF instead of running LuaLaTeX")
    ap.add_argument("--out", type=Path, default=SLIDES / "build")
    args = ap.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.pdf:
        pdf = out / f"{NAME}.pdf"
        if args.pdf.resolve() != pdf:
            shutil.copy(args.pdf, pdf)
    else:
        pdf = build_pdf(out)
    target = build_html(pdf, out)
    size = target.stat().st_size / 1e6
    print(f"slides: {pages(pdf)} pages; {pdf.relative_to(ROOT)}, "
          f"{target.relative_to(ROOT)} ({size:.1f} MB)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
