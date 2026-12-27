#!/usr/bin/env python3
"""Build the static homepage of the Englib website into `site/`.

    pip install markdown
    python3 scripts/build_site.py [--out site]

Pages: README.md becomes `index.html`, the guides in `docs/` become `<name>.html`, the
pages of `docs/fields/` become `field-<name>.html`, and the paper PDF is copied. Links between these files are
rewritten to the generated pages; links to other repository files point to
GitHub. The API reference (doc-gen4) is added under `site/docs/` by the
`Docs` GitHub Actions workflow (`leanprover-community/docgen-action`).
"""

from __future__ import annotations

import argparse
import html
import re
import shutil
import sys
from pathlib import Path

import markdown

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/englib-community/Englib"

PAGES = {  # source -> (output, navigation title or None)
    "README.md": ("index.html", "Home"),
    "docs/daily-usage.md": ("daily-usage.html", "Daily usage"),
    "docs/other-languages.md": ("other-languages.html", "Other languages"),
    "docs/stored-proofs.md": ("stored-proofs.html", None),
    "docs/tutorial.md": ("tutorial.html", "Tutorial"),
    "docs/beginners-guide.md": ("beginners-guide.html", "Beginner's guide"),
    "docs/civil-engineering.md": ("civil-engineering.html", "Civil engineering"),
    "docs/machine-learning.md": ("machine-learning.html", "Machine learning"),
    "docs/organization.md": ("organization.html", "Organisation"),
    "docs/certificate-format.md": ("certificate-format.html", "Certificates"),
    "docs/custom-checker.md": ("custom-checker.html", None),
    "docs/architecture.md": ("architecture.html", "Architecture"),
    "docs/roadmap.md": ("roadmap.html", "Roadmap"),
    "docs/state-of-the-art.md": ("state-of-the-art.html", None),
    "docs/research-vv.md": ("research-vv.html", None),
    "DISCLAIMER.md": ("disclaimer.html", "Disclaimer"),
    "CONTRIBUTING.md": ("contributing.html", None),
    "CHANGELOG.md": ("changelog.html", None),
    "docs/certificate-kinds.md": ("certificate-kinds.html", None),
    "docs/examples-by-problem.md": ("examples-by-problem.html", "Examples"),
}
#: The figures of the guides (made by figures.py in each folder).
FIGURES = ("docs/ml-guide/", "docs/civil-guide/")
# One page per field (docs/fields/*.md), linked from the overview on the home page.
PAGES.update({f"docs/fields/{p.name}": (f"field-{p.stem}.html", None)
              for p in sorted((ROOT / "docs" / "fields").glob("*.md"))})
# One page per certificate kind (docs/kinds/*.md), linked from the certificate format page.
PAGES.update({f"docs/kinds/{p.name}": (f"kind-{p.stem}.html", None)
              for p in sorted((ROOT / "docs" / "kinds").glob("*.md"))})

CSS = """
body { font: 16px/1.55 system-ui, -apple-system, "Segoe UI", sans-serif; margin: 0;
       color: #1f2328; background: #fff; }
nav { background: #24292f; padding: .6rem 1rem; display: flex; flex-wrap: wrap; gap: .2rem 1.1rem; }
nav a { color: #e6edf3; text-decoration: none; font-weight: 500; }
nav a:hover { text-decoration: underline; }
main { max-width: 60rem; margin: 0 auto; padding: 1rem 1.5rem 3rem; }
a { color: #0969da; }
code, pre { font-family: ui-monospace, "DejaVu Sans Mono", monospace; font-size: .9em; }
pre { background: #f6f8fa; padding: .8rem; overflow-x: auto; border-radius: 6px; }
code { background: #f6f8fa; padding: .1em .3em; border-radius: 4px; }
pre code { background: none; padding: 0; }
table { border-collapse: collapse; margin: 1rem 0; display: block; overflow-x: auto; }
th, td { border: 1px solid #d0d7de; padding: .35rem .6rem; vertical-align: top; }
th { background: #f6f8fa; }
img { max-width: 100%; height: auto; background: #fff; border-radius: 6px; }
p > img:only-child { display: block; margin: 1.2rem auto; width: min(100%, 34rem); }
blockquote { margin: 1rem 0; padding: .1rem 1rem; border-left: 4px solid #1f5fa8; }
footer { max-width: 60rem; margin: 0 auto; padding: 1rem 1.5rem 2rem; color: #59636e;
         font-size: .9em; border-top: 1px solid #d0d7de; }
@media (prefers-color-scheme: dark) {
  body { color: #e6edf3; background: #0d1117; } a { color: #4493f8; }
  pre, code, th { background: #161b22; } th, td { border-color: #30363d; }
  footer { color: #9198a1; border-color: #30363d; }
}
"""


def rewrite_link(target: str, source: str) -> str:
    """Map a Markdown link target, relative to `source`, to the website."""
    if re.match(r"^[a-z]+:|^#|^mailto:", target):
        return target
    path, _, anchor = target.partition("#")
    resolved = (ROOT / Path(source).parent / path).resolve()
    try:
        rel = resolved.relative_to(ROOT).as_posix()
    except ValueError:
        return target
    suffix = f"#{anchor}" if anchor else ""
    if rel in PAGES:
        return PAGES[rel][0] + suffix
    if rel == "docs/paper/englib.pdf":
        return "englib.pdf"
    if rel.startswith(FIGURES) and rel.endswith(".svg"):
        return rel.removeprefix("docs/")
    kind = "tree" if resolved.is_dir() else "blob"
    return f"{REPO}/{kind}/main/{rel}{suffix}"


def render(source: str) -> tuple[str, str]:
    text = (ROOT / source).read_text(encoding="utf-8")
    title_match = re.search(r"^# (.+)$", text, re.M)
    title = title_match.group(1).strip() if title_match else "Englib"
    body = markdown.markdown(text, extensions=["tables", "fenced_code", "toc", "sane_lists"])
    body = re.sub(r'(href|src)="([^"]+)"',
                  lambda m: f'{m.group(1)}="{html.escape(rewrite_link(html.unescape(m.group(2)), source))}"',
                  body)
    return title, body


def page(title: str, body: str) -> str:
    nav = "".join(f'<a href="{out}">{name}</a>' for out, name in PAGES.values() if name)
    nav += '<a href="docs/index.html">API reference</a><a href="englib.pdf">Paper (PDF)</a>'
    nav += '<a href="slides/">Slides</a>'
    nav += f'<a href="{REPO}">GitHub</a>'
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title if title == "Englib" else title + " · Englib")}</title><style>{CSS}</style></head>
<body><nav>{nav}</nav><main>
{body}
</main><footer>Englib · Apache License 2.0 · created by Luca Dall'Olio, maintained by
Alter Ego Engineering and the community ·
<a href="disclaimer.html">read the disclaimer before relying on any result</a></footer>
</body></html>
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="site")
    out = (ROOT / ap.parse_args().out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    for source, (target, _) in PAGES.items():
        title, body = render(source)
        (out / target).write_text(page(title, body), encoding="utf-8")
    pdf = ROOT / "docs" / "paper" / "englib.pdf"
    if pdf.exists():
        shutil.copy(pdf, out / "englib.pdf")
    for folder in FIGURES:
        target = out / Path(folder).name
        target.mkdir(exist_ok=True)
        for figure in sorted((ROOT / folder).glob("*.svg")):
            shutil.copy(figure, target / figure.name)
    # The slides: each deck's text version and its PDF, when built (the Docs workflow builds
    # them in docs/slides/; latexmk -outdir=build locally). The general deck's text version is
    # slides/index.html; its first address, englib-slides.html, sends to it.
    slides = ROOT / "docs" / "slides"
    (out / "slides").mkdir(exist_ok=True)
    for deck, html in (("englib-slides", "index.html"), ("research-vv", "research-vv.html"),
                       ("ml-validation", "ml-validation.html"),
                       ("civil-engineering", "civil-engineering.html")):
        shutil.copy(slides / html, out / "slides" / html)
        for pdf in (slides / f"{deck}.pdf", slides / "build" / f"{deck}.pdf"):
            if pdf.exists():
                shutil.copy(pdf, out / "slides" / f"{deck}.pdf")
                break
    (out / "slides" / "englib-slides.html").write_text(
        '<!doctype html><meta charset="utf-8"><meta http-equiv="refresh" content="0; url=./">'
        '<link rel="canonical" href="./"><a href="./">Englib slides</a>\n', encoding="utf-8")
    # The JSON Schemas of the certificates, at BASE/schemas/<kind>.schema.json.
    shutil.copytree(ROOT / "schemas", out / "schemas", dirs_exist_ok=True)
    (out / ".nojekyll").write_text("")
    print(f"homepage written to {out}/ ({len(PAGES)} pages)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
