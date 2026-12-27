"""Every verdict of the checker is classed as good or bad news, the same in every language.

A certificate can be accepted and still show that something is wrong: ``mechanism`` proves that a
frame cannot carry some load. ``require`` of each language fails on such a verdict unless the user
states it. The classes are in ``docs/verdicts.json``. These tests read the sources only: they need
no checker."""

import itertools
import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CERT = ROOT / "Englib" / "Cert"
CLASSES = json.loads((ROOT / "docs" / "verdicts.json").read_text(encoding="utf-8"))

#: Where each language has its list: the text before it, and the text after it.
LISTS = {
    "python/englib/_results.py": ("BAD_NEWS = (", ")"),
    "matlab/+englib/require.m": ("badNews = {", "}"),
    "examples/fortran/englib.f90": ("select case (rs(i)%verdict)\n      case (", ")"),
    "examples/cpp/englib.hpp": ("badNews = {", "}"),
    "examples/rust/src/englib.rs": ("BAD_NEWS: [&str; ", "];"),
    "examples/java/englib/Englib.java": ("BAD_NEWS = Set.of(", ")"),
    "examples/typescript/englib.ts": ("BAD_NEWS: readonly string[] = [", "]"),
}

#: Verdicts put together from pieces, which the reading below cannot follow: handler, verdicts.
JOINED = {
    "checkTrussEquilibrium": set(),  # it reports no verdict, only that the forces balance
    "checkDtSosLyapunov": {"exponentially-stable", "bounded", "exponentially-stable-in-region",
                           "bounded-in-region"},
    "checkStateMachine": {
        ", ".join(c for c, claimed in zip(("deterministic", "no deadlock", "every state reachable"),
                                          which) if claimed)
        for which in itertools.product((True, False), repeat=3) if any(which)},
}

_STRING = r'"(?:[^"\\]|\\.)*"'
_DEFINITION = re.compile(r"^(?:private |protected |partial )*def (\S+)(.*?)(?=^\S|\Z)", re.M | re.S)


def lean(path):
    """A Lean file without its comments."""
    text = re.sub(r"/-.*?-/", "", path.read_text(encoding="utf-8"), flags=re.S)
    return re.sub(r"(?m)^\s*--.*$", "", text)


def first(text):
    """The text up to its first comma or closing bracket, outside of strings and brackets."""
    depth, at = 0, 0
    while at < len(text):
        string = re.compile(_STRING, re.S).match(text, at)
        if string:
            at = string.end()
            continue
        if text[at] in "([{":
            depth += 1
        elif text[at] in ")]}" or text[at] == ",":
            if depth == 0:
                break
            depth -= text[at] != ","
        at += 1
    return text[:at]


def words(expression):
    """The literals that an expression can give; a condition gives none."""
    expression = re.sub(r"\bif\b.*?\bthen\b", " ", expression, flags=re.S)
    return {json.loads(s) for s in re.findall(r"(?<![s!\w])" + _STRING, expression)}


def heads(body):
    """The verdicts of the answers `("verdict", message, evidence)` in a piece of Lean."""
    return {w for m in re.finditer(r"\(\s*(?=\")", body)
            for piece in [first(body[m.end():])]
            if re.fullmatch(_STRING, piece.strip()) for w in words(piece)}


def verdicts(name, body, definitions):
    """The verdicts that the handler `name` can give, or None if the reading does not follow it."""
    if name in JOINED:
        return JOINED[name]
    out = set()
    for site in re.finditer(r'\bpure \(\s*|\breturn \(\s*|\("verdict",\s*|\.ok \(\s*', body):
        if site[0].startswith(".ok") and re.match(r"[^\n]*\) =>", body[site.end():]):
            continue                                    # a pattern of a match, not an answer
        expression = first(body[site.end():])
        # `{ name := "proved", bad := .. }`: bad news in some cases only; the name is the verdict
        expression = re.split(r",\s*bad\s*:=", expression)[0]
        name_ = re.match(r"\s*(?:toJson )?([A-Za-z_]\w*)", expression)
        if name_ and name_[1] in definitions:           # a function that gives the answer
            found = heads(definitions[name_[1]])
        else:
            found = words(expression)
        if not found and name_:                         # `let v := ..`, `let (v, message) := ..`
            value = re.search(rf"^( *)let (\(\s*)?{name_[1]}\b[^\n]*?(?::=|←)"
                              r"(.*?)(?=^ {0,4}(?:let|pure|return|report|if|match)\b|\Z)",
                              body, re.S | re.M)
            if value:
                found = heads(value[3]) if value[2] else words(value[3])
        if not found:
            return None
        out |= found
    return out or None


def all_verdicts():
    """The verdicts of each handler of the checker."""
    out = {}
    for path in sorted(CERT.rglob("*.lean")):
        definitions = {m[1]: m[2] for m in _DEFINITION.finditer(lean(path))}
        for name, body in definitions.items():
            if re.match(r"\s*:\s*KindCheck\b", body):
                out[f"{path.stem}.{name}"] = verdicts(name, body, definitions)
    return out


class Verdicts(unittest.TestCase):

    def test_every_verdict_is_classed(self):
        found = all_verdicts()
        entries = sum(len(re.findall(r"\bcheck := ", lean(p))) for p in CERT.rglob("*.lean"))
        self.assertGreaterEqual(len(found), 0.9 * entries, "the handlers are written another way")
        lost = [name for name, v in found.items() if v is None]
        self.assertEqual(lost, [], "the verdicts of these handlers are not understood: write them "
                                   "in JOINED in python/tests/test_verdicts.py")
        good, bad = set(CLASSES["good"]), set(CLASSES["bad"])
        self.assertEqual(good & bad, set())
        every = {v: name for name, vs in found.items() for v in vs}
        new = {v: name for v, name in every.items() if v not in good | bad}
        self.assertEqual(new, {}, "decide whether each new verdict is good news (what a user of "
                                  "`require` hopes for) or bad news, and write it in "
                                  "docs/verdicts.json; bad news also in each language")
        self.assertEqual(good | bad, set(every), "docs/verdicts.json has verdicts that no longer "
                                                 "exist")

    def test_the_lists_of_the_languages_are_the_same(self):
        for file, (before, after) in LISTS.items():
            with self.subTest(file):
                text = (ROOT / file).read_text(encoding="utf-8")
                self.assertEqual(text.count(before), 1, "the list has moved")
                piece = text.split(before)[1].split(after)[0]
                listed = re.findall(r"""["']([^"']+)["']""", piece)
                self.assertEqual(sorted(listed), sorted(CLASSES["bad"]))

    def test_the_list_of_the_checker_is_the_same(self):
        text = (CERT / "Driver.lean").read_text(encoding="utf-8")
        piece = text.split("def badNews : List (String × String) := [")[1].split("]\n")[0]
        listed = dict(re.findall(rf"\(({_STRING}),\s*({_STRING})\)", piece))
        self.assertEqual({json.loads(k): json.loads(v) for k, v in listed.items()}, CLASSES["bad"])

    def test_every_bad_verdict_says_why(self):
        for verdict, why in CLASSES["bad"].items():
            self.assertTrue(why.strip(), verdict)


if __name__ == "__main__":
    unittest.main()
