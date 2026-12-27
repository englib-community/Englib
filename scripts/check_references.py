#!/usr/bin/env python3
"""Compare the references of the library with the public records of the works they name.

    python3 scripts/check_references.py             # everything (a few minutes, needs the network)
    python3 scripts/check_references.py --bib       # docs/references.bib only
    python3 scripts/check_references.py --verbose   # also list what agrees

Run by hand, not in CI: it asks two public services, doi.org (the records of Crossref and
DataCite) and arXiv.

* docs/references.bib: title, authors, year, volume, number and pages of each entry with a DOI or an
  arXiv number are compared with the record. An entry with neither is listed: check it by hand. An
  entry that no document cites is listed too.
* The documents (docs/, Englib/, README.md): each DOI and arXiv number must exist, and the text
  around it should name the work, by its title or by an author. Where it names neither, the line
  and the title of the work are printed: read both and judge.

Exit status 1 when a number does not exist or an entry disagrees with its record. Records have
mistakes too: look at the work itself before changing a reference.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIB = ROOT / "docs" / "references.bib"
AGENT = "reference-check/1.0"
DOI = re.compile(r"\b10\.\d{4,9}/[^\s\"<>|`{}\]]+")
ARXIV = re.compile(r"(?:arxiv\.org/(?:abs|pdf)/|arxiv:\s?)(\d{4}\.\d{4,5})", re.I)
ATOM = "{http://www.w3.org/2005/Atom}"
#: arXiv asks for at most one request every three seconds.
ARXIV_PAUSE = 3
ARXIV_BATCH = 50
TRIES = 3
#: The share of the words of a title that must stand near its number to say that it is named.
NAMED = 0.6


class Failure(Exception):
    """A service did not answer."""


def get(url: str, accept: str = "*/*") -> bytes | None:
    """The contents of an address; ``None`` when it does not exist."""
    request = urllib.request.Request(url, headers={"User-Agent": AGENT, "Accept": accept})
    for i in range(TRIES):
        try:
            with urllib.request.urlopen(request, timeout=60) as r:
                return r.read()
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return None
            error = e
        except OSError as e:
            error = e
        time.sleep(ARXIV_PAUSE * (i + 1))
    raise Failure(f"{url}: {error}")


def plain(text: str) -> str:
    """Lower-case letters and digits, without accents, markup or LaTeX commands."""
    text = html.unescape(re.sub(r"<[^>]+>", "", text))
    text = re.sub(r"\\([_&%#$])", r"\1", text)
    text = re.sub(r"\\[^a-zA-Z\s]|\\[a-zA-Z]+\s?|[{}]", "", text)
    text = unicodedata.normalize("NFKD", text)
    text = "".join(c for c in text if not unicodedata.combining(c))
    return " ".join(re.findall(r"[a-z0-9]+", text.lower()))


def surname(name: str) -> str:
    """The last word of a surname, plain. ``Family, Given`` or ``Given Family``."""
    words = plain(name.split(",")[0]).split()
    return words[-1] if words else ""


def first(value) -> str:
    """The first of a list, or the value itself, as text."""
    if isinstance(value, list):
        value = value[0] if value else ""
    return str(value or "")


def doi_record(doi: str) -> dict | None:
    """Title, authors, year, volume, number and pages of a DOI."""
    raw = get("https://doi.org/" + urllib.parse.quote(doi, safe="/()"),
              "application/vnd.citationstyles.csl+json")
    if raw is None:
        return None
    try:
        r = json.loads(raw)
    except ValueError as e:
        raise Failure(f"{doi}: no record in JSON") from e
    date = (r.get("issued") or {}).get("date-parts") or [[None]]
    names = [surname(a.get("family") or a.get("literal") or "") for a in r.get("author", [])]
    return {"title": first(r.get("title")), "author": [a for a in names if a],
            "year": str(date[0][0] or ""), "volume": first(r.get("volume")),
            "number": first(r.get("issue")), "pages": first(r.get("page"))}


def arxiv_records(ids: list[str]) -> dict[str, dict]:
    """Title, authors and year of each arXiv number; the missing ones are left out."""
    out = {}
    for i in range(0, len(ids), ARXIV_BATCH):
        time.sleep(ARXIV_PAUSE if i else 0)
        part = ids[i:i + ARXIV_BATCH]
        raw = get("https://export.arxiv.org/api/query?max_results="
                  f"{len(part)}&id_list={','.join(part)}")
        for e in ET.fromstring(raw or b"<feed/>").findall(ATOM + "entry"):
            m = re.search(r"abs/(\d{4}\.\d{4,5})", e.findtext(ATOM + "id", ""))
            if m:
                out[m.group(1)] = {
                    "title": e.findtext(ATOM + "title", ""),
                    "author": [surname(a.findtext(ATOM + "name", ""))
                               for a in e.findall(ATOM + "author")],
                    "year": e.findtext(ATOM + "published", "")[:4]}
    return out


def bib_entries(text: str) -> dict[str, dict[str, str]]:
    """The entries of a BibTeX file whose fields are all in braces."""
    out = {}
    for m in re.finditer(r"^@\w+\{([^,\s]+),(.*?)^\}", text, re.M | re.S):
        fields = re.findall(r"^\s*(\w+)\s*=\s*\{(.*?)\},?\s*(?=^\s*\w+\s*=|\Z)", m.group(2),
                            re.M | re.S)
        out[m.group(1)] = {k.lower(): " ".join(v.split()) for k, v in fields}
    return out


def differences(entry: dict[str, str], record: dict, preprint: bool) -> list[str]:
    """What an entry says that its record does not. Of a preprint, title and authors only."""
    out = []
    mine, theirs = plain(entry["title"]), plain(record["title"])
    # a record may leave out the subtitle, or keep the Roman number of an article in old volumes
    theirs = re.sub(r"^[ivxlc]+ (?=\w)", "", theirs) if mine != theirs else theirs
    if mine != theirs and not (theirs and mine.startswith(theirs)):
        out.append(f"title: \"{entry['title']}\", record \"{' '.join(record['title'].split())}\"")
    names = [surname(a) for a in re.split(r"\s+and\s+", entry.get("author", ""))]
    if record["author"] and names != record["author"]:
        out.append(f"authors: {', '.join(names)}; record {', '.join(record['author'])}")
    if preprint:
        return out
    for key in ("year", "volume", "number", "pages"):
        a = re.findall(r"[\w:]+", entry.get(key, ""))
        b = re.findall(r"[\w:]+", re.sub(r"(?i)^volume ", "", record[key]))
        if b and a != b:
            out.append(f"{key}: \"{entry.get(key, '')}\", record \"{record[key]}\"")
    return out


def documents() -> list[Path]:
    """The files whose references are read."""
    files = [ROOT / "README.md"]
    for folder, pattern in (("docs", "*.md"), ("docs", "*.tex"), ("Englib", "*.lean")):
        files += sorted((ROOT / folder).rglob(pattern))
    return files


def mentions(path: Path) -> list[tuple[str, str, int, str]]:
    """Each DOI and arXiv number of a file: ``("doi" or "arxiv", number, line, text around)``."""
    out = []
    lines = path.read_text(encoding="utf-8").split("\n")
    for i, line in enumerate(lines):
        found = [("doi", d.rstrip(".,;:").rstrip("*")) for d in DOI.findall(line)]
        found = [(k, d[:-1] if d.endswith(")") and d.count(")") > d.count("(") else d)
                 for k, d in found]
        found = [(k, re.sub(r"[).,;:]+$", "", d) if d.count("(") < d.count(")") else d)
                 for k, d in found] + [("arxiv", a) for a in ARXIV.findall(line)]
        if not found:
            continue
        a = b = i
        if not line.lstrip().startswith("|"):  # a row of a table stands alone
            while a > 0 and lines[a - 1].strip():
                a -= 1
            while b + 1 < len(lines) and lines[b + 1].strip():
                b += 1
        around = " ".join(lines[a:b + 1])
        out += [(k, d, i + 1, around) for k, d in dict.fromkeys(found)]
    return out


def named(record: dict, around: str) -> bool:
    """The text names the work: most words of its title, or the surname of an author."""
    text = set(plain(around).split())
    words = [w for w in plain(record["title"]).split() if len(w) > 3]
    if words and sum(w in text for w in words) >= NAMED * len(words):
        return True
    return any(a in text for a in record["author"] if len(a) > 1)


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("--bib", action="store_true", help="docs/references.bib only")
    parser.add_argument("--verbose", action="store_true", help="also list what agrees")
    args = parser.parse_args()
    entries = bib_entries(BIB.read_text(encoding="utf-8"))
    files = documents()
    found = [] if args.bib else [(f, *m) for f in files for m in mentions(f)]
    dois = {e["doi"] for e in entries.values() if "doi" in e} | {m[2] for m in found
                                                               if m[1] == "doi"}
    preprints = {k: ARXIV.search(e.get("note", "")) for k, e in entries.items()}
    ids = {m.group(1) for m in preprints.values() if m} | {m[2] for m in found
                                                          if m[1] == "arxiv"}
    problems, by_hand = [], []
    records: dict[tuple[str, str], dict | None] = {}
    unanswered = set()
    for d in sorted(dois):
        try:
            records["doi", d] = doi_record(d)
        except Failure as e:
            unanswered.add(("doi", d))
            by_hand.append(f"no answer: {e}")
    try:
        known = arxiv_records(sorted(ids))
        records.update({("arxiv", a): known.get(a) for a in ids})
    except Failure as e:
        unanswered |= {("arxiv", a) for a in ids}
        by_hand.append(f"no answer: {e}")

    text = "\n".join(f.read_text(encoding="utf-8") for f in files)
    for key, e in entries.items():
        numbers = [("doi", e["doi"])] if "doi" in e else []
        if preprints[key]:
            numbers.append(("arxiv", preprints[key].group(1)))
        if not numbers:
            by_hand.append(f"references.bib, {key}: no DOI or arXiv number")
        wrong = []
        for n in numbers:
            if n in unanswered:
                continue
            r = records[n]
            wrong += ([f"{n[0]} {n[1]} does not exist"] if r is None
                      else differences(e, r, n[0] == "arxiv"))
        problems += [f"references.bib, {key}: {w}" for w in dict.fromkeys(wrong)]
        if not re.search(r"\b" + re.escape(key) + r"\b", text):
            by_hand.append(f"references.bib, {key}: no document cites it")
        if args.verbose and numbers and not wrong:
            print(f"agrees: references.bib, {key}")
    for path, kind, number, line, around in found:
        if (kind, number) in unanswered:
            continue
        where = f"{path.relative_to(ROOT)}:{line}: {kind} {number}"
        r = records[kind, number]
        if r is None:
            problems.append(f"{where} does not exist")
        elif not named(r, around):
            by_hand.append(f"{where} is \"{' '.join(r['title'].split())}\" "
                           f"({', '.join(r['author'][:3])}, {r['year']})")
        elif args.verbose:
            print(f"agrees: {where}")
    if by_hand:
        print("To read by hand:\n  " + "\n  ".join(dict.fromkeys(by_hand)))
    if problems:
        print("Wrong, or different from the record:\n  " + "\n  ".join(dict.fromkeys(problems)))
    print(f"{len(entries)} entries of references.bib, {len(found)} numbers in the documents, "
          f"{len(problems)} problem(s), {len(unanswered)} without an answer")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
