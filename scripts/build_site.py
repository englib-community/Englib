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

from check_ml_guide import slug

ROOT = Path(__file__).resolve().parents[1]
REPO = "https://github.com/englib-community/Englib"

PAGES = {  # source -> (output, title in the menus or None)
    "README.md": ("index.html", "Home"),
    "docs/daily-usage.md": ("daily-usage.html", "Daily usage (Python, MATLAB)"),
    "docs/matlab.md": ("matlab.html", "Englib in MATLAB and Octave"),
    "docs/other-languages.md": ("other-languages.html", "Other languages (C++, Rust, Java, …)"),
    "docs/examples-by-problem.md": ("examples-by-problem.html", "Examples by problem"),
    "docs/advanced-checks.md": ("advanced-checks.html", "Advanced checks: which one?"),
    "docs/tutorial.md": ("tutorial.html", "Install, and first steps in Lean"),
    "docs/civil-engineering.md": ("civil-engineering.html", "Civil engineering"),
    "docs/mechanics.md": ("mechanics.html", "Mechanics"),
    "docs/machine-learning.md": ("machine-learning.html", "Machine learning"),
    "docs/research-vv.md": ("research-vv.html", "Research: verification and validation"),
    "docs/vnnlib.md": ("vnnlib.html", "VNN-LIB properties"),
    "docs/certificate-kinds.md": ("certificate-kinds.html", "All certificate kinds"),
    "docs/certificate-format.md": ("certificate-format.html", "Certificate format"),
    "docs/stored-proofs.md": ("stored-proofs.html", "Stored proofs"),
    "docs/custom-checker.md": ("custom-checker.html", "Smaller checkers"),
    "docs/beginners-guide.md": ("beginners-guide.html", "Beginner's guide"),
    "CONTRIBUTING.md": ("contributing.html", "Rules for contributions"),
    "docs/organization.md": ("organization.html", "Organisation"),
    "docs/methods.md": ("methods.html", "Methods of Core"),
    "docs/architecture.md": ("architecture.html", "Architecture, and what is trusted"),
    "docs/classification.md": ("classification.html", "Fields of engineering"),
    "docs/state-of-the-art.md": ("state-of-the-art.html", "State of the art"),
    "docs/roadmap.md": ("roadmap.html", "Roadmap"),
    "CHANGELOG.md": ("changelog.html", "Changelog"),
    "DISCLAIMER.md": ("disclaimer.html", "Disclaimer"),
    "examples/README.md": ("examples.html", None),
}
#: The menus: a name, and its pages (a source of PAGES, or a pair of an address and a title).
MENUS = (
    ("Use it", ("docs/daily-usage.md", "docs/matlab.md", "docs/other-languages.md", "docs/examples-by-problem.md",
                "docs/advanced-checks.md", "docs/tutorial.md")),
    ("Guides", ("docs/mechanics.md", "docs/civil-engineering.md", "docs/machine-learning.md",
                "docs/research-vv.md", ("slides/", "Slides"))),
    ("Reference", ("docs/certificate-kinds.md", "docs/certificate-format.md",
                   "docs/stored-proofs.md", "docs/vnnlib.md", "docs/custom-checker.md",
                   "docs/classification.md", ("docs/index.html", "API reference (Lean)"))),
    ("Project", ("docs/beginners-guide.md", "CONTRIBUTING.md", "docs/organization.md",
                 "docs/methods.md", "docs/architecture.md", "docs/state-of-the-art.md",
                 "docs/roadmap.md", "CHANGELOG.md", ("englib.pdf", "Paper (PDF)"),
                 "DISCLAIMER.md")),
)
#: The figures of the guides and of the general documents (made by figures.py in each folder).
FIGURES = ("docs/ml-guide/", "docs/civil-guide/", "docs/mechanics-guide/", "docs/figures/")
# One page per field (docs/fields/*.md), linked from the overview on the home page.
PAGES.update({f"docs/fields/{p.name}": (f"field-{p.stem}.html", None)
              for p in sorted((ROOT / "docs" / "fields").glob("*.md"))})
# One page per certificate kind (docs/kinds/*.md), linked from the certificate format page.
PAGES.update({f"docs/kinds/{p.name}": (f"kind-{p.stem}.html", None)
              for p in sorted((ROOT / "docs" / "kinds").glob("*.md"))})

CSS = """
:root { --fg: #1f2328; --bg: #fff; --soft: #59636e; --code: #f6f8fa; --rule: #d0d7de; --link: #0b5cad;
        --bar: #1f4e79; --bar-fg: #fff; --head: #eef3f8; }
@media (prefers-color-scheme: dark) {
  :root { --fg: #e6edf3; --bg: #0d1117; --soft: #9198a1; --code: #161b22; --rule: #30363d;
          --link: #58a6ff; --bar: #16283a; --bar-fg: #e6edf3; --head: #161f29; } }
* { box-sizing: border-box; }
html { -webkit-text-size-adjust: 100%; text-size-adjust: 100%; scroll-padding-top: 4rem; }
body { font: 17px/1.6 system-ui, -apple-system, "Segoe UI", sans-serif; margin: 0;
       color: var(--fg); background: var(--bg); }
a { color: var(--link); text-underline-offset: .15em; }
a:focus-visible, summary:focus-visible { outline: 3px solid #d9702b; outline-offset: 2px; }
.skip { position: absolute; left: -999px; }
.skip:focus { left: .5rem; top: .5rem; z-index: 9; background: var(--bg); padding: .4rem .7rem; }

nav { background: var(--bar); position: sticky; top: 0; z-index: 5; }
nav > div { max-width: 52rem; margin: 0 auto; padding: 0 1.2rem; display: flex; flex-wrap: wrap;
            align-items: center; gap: 0 .2rem; position: relative; }
nav a, nav summary { color: var(--bar-fg); text-decoration: none; padding: .7rem .6rem; display: block;
                     cursor: pointer; }
nav .brand { font-weight: 700; font-size: 1.15rem; padding-left: 0; margin-right: .6rem; }
nav summary { list-style: none; }
nav summary::-webkit-details-marker { display: none; }
nav summary::after { content: " ▾"; font-size: .8em; }
nav summary:hover, nav a:hover { text-decoration: underline; }
nav details div { position: absolute; background: var(--bg); border: 1px solid var(--rule);
                  border-radius: 0 0 8px 8px; box-shadow: 0 6px 18px rgba(0,0,0,.2); padding: .4rem 0;
                  min-width: 17rem; }
nav details a { color: var(--fg); padding: .45rem 1rem; }
nav a[aria-current] { font-weight: 700; }

main { max-width: 52rem; margin: 0 auto; padding: 1.2rem 1.2rem 3rem; }
h1, h2, h3 { line-height: 1.25; text-wrap: balance; }
h1 { font-size: 2.1rem; margin: 1.2rem 0 .8rem; }
h2 { font-size: 1.5rem; margin: 2.4rem 0 .6rem; padding-top: .9rem; border-top: 1px solid var(--rule); }
h3 { font-size: 1.18rem; margin: 1.8rem 0 .4rem; }
main p, main ul, main ol, main blockquote { max-width: 46rem; }
li { margin: .2rem 0; }
hr { border: 0; margin: 2.4rem 0; }
code, pre { font-family: ui-monospace, "DejaVu Sans Mono", monospace; font-size: .88em; }
pre { background: var(--code); padding: .8rem 1rem; overflow-x: auto; border-radius: 6px; line-height: 1.5;
      border: 1px solid var(--rule); }
pre:has(.language-text) { background: none; border-left: 4px solid #1f5fa8; }
pre code.language-text { white-space: pre-wrap; overflow-wrap: anywhere; }
code { background: var(--code); padding: .1em .3em; border-radius: 4px; overflow-wrap: break-word; }
pre code { background: none; padding: 0; font-size: 1em; }
table { border-collapse: collapse; margin: 1rem 0; display: block; overflow-x: auto; font-size: .95em; }
th, td { border: 1px solid var(--rule); padding: .4rem .65rem; vertical-align: top; text-align: left; }
th { background: var(--head); }
img { max-width: 100%; height: auto; }
p > img:only-child { display: block; margin: 1.4rem auto; width: min(100%, 32rem); background: #fff;
                     border: 1px solid var(--rule); border-radius: 8px; padding: .8rem; }
blockquote { margin: 1.2rem 0; padding: .2rem 1rem; border-left: 4px solid #d9702b;
             background: var(--code); border-radius: 0 6px 6px 0; }
footer { max-width: 52rem; margin: 0 auto; padding: 1rem 1.2rem 2rem; color: var(--soft);
         font-size: .9em; border-top: 1px solid var(--rule); }
@media (max-width: 40rem) {
  body { font-size: 16px; }
  nav { position: static; }
  nav > div { padding: 0 .8rem; }
  nav a, nav summary { padding: .6rem .3rem; font-size: .95rem; }
  nav .brand { width: 100%; padding: .6rem .3rem 0; }
  nav details div { left: 0; right: 0; border-radius: 0; }
  main { padding: .6rem 1rem 2.5rem; }
  h1 { font-size: 1.75rem; } h2 { font-size: 1.35rem; }
  pre { padding: .7rem .75rem; }
  pre code { font-size: .92em; }
}
@media print { nav, .skip { display: none; } }
"""

#: Closes an open menu at a click outside it, or with Escape. The menus work without it.
SCRIPT = """
const close = (but) => document.querySelectorAll("nav details[open]").forEach(
  (d) => { if (d !== but) d.open = false; });
document.addEventListener("click", (e) => close(e.target.closest("nav details")));
document.addEventListener("keydown", (e) => { if (e.key === "Escape") close(null); });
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


def lists(text: str) -> str:
    """A blank line before a list that follows a paragraph: GitHub needs none, Python-Markdown
    does. Code blocks stay as they are."""
    out: list[str] = []
    code = False
    item = re.compile(r"(?:[-*] |1\. )")
    for line in text.split("\n"):
        if line.startswith("```"):
            code = not code
        before = out[-1] if out else ""
        if not code and item.match(line) and before.strip() and not re.match(
                r"(?:[-*] |\d+\. |\s|#|\||>)", before):
            out.append("")
        out.append(line)
    return "\n".join(out)


def render(source: str) -> tuple[str, str]:
    text = lists((ROOT / source).read_text(encoding="utf-8"))
    title_match = re.search(r"^# (.+)$", text, re.M)
    title = title_match.group(1).strip() if title_match else "Englib"
    body = markdown.markdown(text, extensions=["tables", "fenced_code", "toc", "sane_lists"],
                             extension_configs={"toc": {"slugify": lambda s, _: slug(s)}})
    body = re.sub(r'(href|src)="([^"]+)"',
                  lambda m: f'{m.group(1)}="{html.escape(rewrite_link(html.unescape(m.group(2)), source))}"',
                  body)
    return title, body


def menus(target: str) -> str:
    """The bar at the top of the page ``target``, with its menus."""
    def link(address: str, name: str, css: str = "") -> str:
        here = ' aria-current="page"' if address == target else ""
        return f'<a{css}{here} href="{address}">{html.escape(name)}</a>'

    out = link("index.html", "Englib", ' class="brand"')
    for name, pages in MENUS:
        links = "".join(link(*(p if isinstance(p, tuple) else PAGES[p])) for p in pages)
        out += f'<details name="menu"><summary>{name}</summary><div>{links}</div></details>'
    return out + f'<a href="{REPO}">GitHub</a>'


def page(title: str, body: str, target: str = "") -> str:
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<title>{html.escape(title if title == "Englib" else title + " · Englib")}</title><style>{CSS}</style></head>
<body><a class="skip" href="#content">Skip to the text</a>
<nav aria-label="Pages"><div>{menus(target)}</div></nav><main id="content">
{body}
</main><footer>Englib · Apache License 2.0 · created by Luca Dall'Olio, maintained by
Alter Ego Engineering and the community ·
<a href="disclaimer.html">read the disclaimer before relying on any result</a></footer>
<script>{SCRIPT}</script></body></html>
"""


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="site")
    out = (ROOT / ap.parse_args().out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    for source, (target, _) in PAGES.items():
        title, body = render(source)
        (out / target).write_text(page(title, body, target), encoding="utf-8")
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
                       ("civil-engineering", "civil-engineering.html"),
                       ("mechanics", "mechanics.html")):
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
