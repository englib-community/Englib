#!/usr/bin/env python3
"""Check that each deck of text slides follows its Beamer slides.

    python3 scripts/check_slides.py

The decks are in DECKS: (Beamer source, text version) in docs/slides/. For each:
- the HTML parses;
- it has one <h1> (the title slide) and one <section> per frame of the .tex;
- its <h2> titles, in order, equal the frame titles of the .tex with the LaTeX markup removed.

Exits 1 with a message on any mismatch. Run by scripts/check_fast.sh and the Docs workflow.
"""

from __future__ import annotations

import re
import sys
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SLIDES = ROOT / "docs" / "slides"
DECKS = [
    (SLIDES / "englib-slides.tex", SLIDES / "index.html"),
    (SLIDES / "research-vv.tex", SLIDES / "research-vv.html"),
    (SLIDES / "ml-validation.tex", SLIDES / "ml-validation.html"),
    (SLIDES / "civil-engineering.tex", SLIDES / "civil-engineering.html"),
    (SLIDES / "mechanics.tex", SLIDES / "mechanics.html"),
]


def group(text: str, start: int) -> str:
    """The contents of the {...} group that opens at text[start]."""
    depth = 0
    for i in range(start, len(text)):
        if text[i] == "{" and text[i - 1] != "\\":
            depth += 1
        elif text[i] == "}" and text[i - 1] != "\\":
            depth -= 1
            if depth == 0:
                return text[start + 1:i]
    raise ValueError("unbalanced braces in a frame title")


def plain(latex: str) -> str:
    """A frame title as plain text."""
    s = re.sub(r"\\(?:texttt|textbf|emph|textit|alert)\{([^{}]*)\}", r"\1", latex)
    s = s.replace("\\_", "_").replace("\\&", "&").replace("\\%", "%")
    s = s.replace("``", "\u201c").replace("''", "\u201d").replace("--", "\u2013")
    s = re.sub(r"\\[a-zA-Z]+\s*", "", s).replace("{", "").replace("}", "")
    return " ".join(s.split())


def frame_titles(text: str) -> list[str | None]:
    """The title of each frame; None for a frame without one (the title slide)."""
    text = re.sub(r"(?m)(?<!\\)%.*$", "", text)
    titles: list[str | None] = []
    for m in re.finditer(r"\\begin\{frame\}(\[[^\]]*\])?", text):
        pos = m.end()
        while pos < len(text) and text[pos] in " \t":
            pos += 1
        titles.append(plain(group(text, pos)) if text[pos:pos + 1] == "{" else None)
    return titles


class Headings(HTMLParser):
    """Collects the <h1> and <h2> texts and counts the <section> elements."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.h1: list[str] = []
        self.h2: list[str] = []
        self.sections = 0
        self.current: tuple[str, list[str]] | None = None

    def handle_starttag(self, tag, attrs) -> None:
        if tag == "section":
            self.sections += 1
        if tag in ("h1", "h2"):
            self.current = (tag, [])

    def handle_endtag(self, tag) -> None:
        if self.current and tag == self.current[0]:
            text = " ".join("".join(self.current[1]).split())
            (self.h1 if tag == "h1" else self.h2).append(text)
            self.current = None

    def handle_data(self, data) -> None:
        if self.current:
            self.current[1].append(data)


def check_deck(tex: Path, html: Path) -> tuple[list[str], int]:
    """The mismatches between one Beamer deck and its text version, and its title count."""
    errors = []
    titles = frame_titles(tex.read_text(encoding="utf-8"))
    expected = [t for t in titles if t is not None]
    parser = Headings()
    try:
        parser.feed(html.read_text(encoding="utf-8"))
        parser.close()
    except Exception as e:  # html.parser is lenient: report whatever it raises
        errors.append(f"{html.name}: does not parse: {e}")
    if len(parser.h1) != 1:
        errors.append(f"{html.name}: one <h1> expected (the title slide), {len(parser.h1)} found")
    if parser.sections != len(titles):
        errors.append(f"{html.name}: {parser.sections} <section> elements, but {tex.name} has "
                      f"{len(titles)} frames")
    for i, (want, got) in enumerate(zip(expected, parser.h2), start=1):
        if want != got:
            errors.append(f"title {i}: {tex.name} has {want!r}, {html.name} has {got!r}")
    if len(expected) != len(parser.h2):
        errors.append(f"{len(expected)} frame titles in {tex.name}, {len(parser.h2)} <h2> in "
                      f"{html.name}")
    return errors, len(expected)


def main() -> int:
    errors = []
    total = 0
    for tex, html in DECKS:
        deck_errors, count = check_deck(tex, html)
        errors += deck_errors
        total += count
    if errors:
        print("check_slides: the text slides do not follow the Beamer slides:", file=sys.stderr)
        for e in errors:
            print("  " + e, file=sys.stderr)
        return 1
    print(f"check_slides: {total} slide titles agree in {len(DECKS)} decks")
    return 0


if __name__ == "__main__":
    sys.exit(main())
