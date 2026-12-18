#!/usr/bin/env python3
"""Make checker modules light (docs/organization.md, "Light checkers"), as far as it goes alone.

    python3 scripts/lightify.py Englib.Cert.Field.Checker ...   # one or more checker modules
    python3 scripts/lightify.py --model Englib.Core.Interval ...  # split models only
    python3 scripts/lightify.py --resplit Englib.Core.Formula ...  # split split models again

For each checker:

1. Each model it imports that is not light is split: its definitions go to `Model/Defs.lean`
   (no Mathlib; `ℚ` written `Rat`), its theorems stay. Lean decides: a definition of `Defs`
   that does not compile without Mathlib goes back to the model, until `Defs` compiles; then the
   model must compile with `Defs` imported. Models it imports are split first.
2. The checker imports the `Defs` instead of the models. Its theorems that do not compile
   without Mathlib go to `Checker/Meaning.lean`, which imports the models.
   A definition stated over any field (`variable {K : Type} [Field K]`) stays in the model and
   gets a copy `xQ` over `Rat` in `Defs` (`∑` over `Fin n` or `range n` as a sum of `List.ofFn`;
   `⌊x⌋`, `⌈x⌉`, `|x|` in core Lean's words), with a theorem `xQ_eq` in the model proving the two
   equal; the checker uses the copy.
3. If something else does not compile (a definition over `ℝ` or a sum over any finite type that
   the checker runs, a proof in `Meaning` that needs the model's names), the checker is left as
   it was and the reason is printed: that one needs the work by hand that
   `docs/organization.md` describes. A model split that compiled is kept (it does no harm, and
   helps the next attempt). A `Defs` that exists is used as it is: delete it to split again.

It builds with `lake build`, so the modules a checker imports must be built first. `Core`
modules are split like models (a model's `Defs` imports the `Defs` of the `Core` modules it
needs).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import textwrap
from pathlib import Path

from light import heavy_reason, imports

ROOT = Path(__file__).resolve().parent.parent
STRUCT = ("namespace", "end ", "open ", "variable", "section", "universe", "noncomputable section",
          "omit ", "include ", "set_option ")
SECTION = "@[expose] public section"
HEADER = """/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

"""
ERR = re.compile(r"^(?:error|warning): (?P<file>[^:\s]+\.lean):(?P<line>\d+):\d+: (?P<msg>.*)$", re.M)
#: Messages that are about an `open` of a namespace Lean does not know (a Mathlib one).
UNKNOWN_NS = re.compile(r"unknown namespace")
MAX_ROUNDS = 100


def path_of(mod: str) -> Path:
    return ROOT.joinpath(*mod.split(".")).with_suffix(".lean")


def build(mod: str) -> tuple[bool, list[tuple[str, int, str]]]:
    """`lake build mod`: whether it succeeded, and its errors (file, line, message)."""
    # warnings count: CI fails on any (a proof that warns gets its next variant)
    r = subprocess.run(["lake", "build", "--wfail", mod], cwd=ROOT, capture_output=True,
                       text=True)
    out = r.stdout + r.stderr
    errs = [(m["file"], int(m["line"]), m["msg"]) for m in ERR.finditer(out)]
    return r.returncode == 0, errs


def wrap(text: str) -> str:
    return "\n".join(textwrap.wrap(text, 100, break_on_hyphens=False, break_long_words=False))


def chunks_of(body: str) -> list[list[str]]:
    """Top-level chunks: separated by blank lines outside comments; structural lines alone."""
    chunks, cur, depth = [], [], 0
    for line in body.split("\n"):
        if depth == 0 and line.startswith(("omit ", "include ", "set_option ")) and \
                line.rstrip().endswith(" in"):
            if cur and not all(x.rstrip().endswith(" in") for x in cur):
                chunks.append(cur)
                cur = []
            cur.append(line)
            continue
        if depth == 0 and (line.strip() in ("", "end") or line.startswith(STRUCT)):
            if cur:
                chunks.append(cur)
                cur = []
            chunks.append([line])
            continue
        cur.append(line)
        depth += line.count("/-") - line.count("-/")
    if cur:
        chunks.append(cur)
    return chunks


def first_code(chunk: list[str]) -> str | None:
    """The first line of a chunk that is not a docstring, a comment or an attribute."""
    depth = 0
    for line in chunk:
        if depth > 0:
            depth += line.count("/-") - line.count("-/")
            continue
        s = line.strip()
        if s.startswith("/-"):
            depth += line.count("/-") - line.count("-/")
            continue
        if not s or s.startswith("--") or (s.startswith("@[") and s.endswith("]")):
            continue
        if s.startswith(("set_option ", "omit ", "include ")) and s.endswith(" in"):
            continue   # an option or variables for what follows
        return line
    return None


def kind_of(chunk: list[str]) -> str:
    """`blank`, `struct` (namespace, open, ...), `theorem` or `def`."""
    first = first_code(chunk)
    if (first is not None and first.startswith(("omit ", "include ", "set_option "))
            and first.rstrip().endswith(" in")):
        rest = chunk[chunk.index(first) + 1:]
        return kind_of(rest) if rest else "struct"
    if first is not None and first.strip() == "end":
        return "struct"
    if first is None:
        return "blank" if all(not x.strip() for x in chunk) else "comment"
    if first.startswith(STRUCT):
        return "struct"
    if re.match(r"^(@\[[^\]]*\]\s*)?(protected |private )?(theorem|lemma)\b", first):
        return "theorem"
    if re.match(r"^(@\[[^\]]*\]\s*)?private\b", first):
        return "private"
    return "def"


def to_rat(text: str) -> str:
    return text.replace("ℚ", "Rat").replace("ℕ", "Nat").replace("ℤ", "Int")


def split_header(text: str) -> tuple[str, str]:
    i = text.index(SECTION)
    return text[:i], text[i + len(SECTION):]


def render(header: str, chunks: list[list[str]], keep) -> tuple[str, dict[int, int]]:
    """The file made of `header` and the chunks `keep` selects, and a map line -> chunk."""
    squeezed = []
    for i, c in enumerate(chunks):
        if keep(i):
            squeezed.append((i, c))
    out_lines = (header + SECTION).split("\n")
    owner: dict[int, int] = {}
    prev_blank = False
    for i, c in squeezed:
        for x in c:
            blank = not x.strip()
            if blank and prev_blank:
                continue
            out_lines.append(x)
            owner[len(out_lines)] = i
            prev_blank = blank
    while out_lines and not out_lines[-1].strip():
        out_lines.pop()
    return drop_empty_blocks(out_lines, owner)


EMPTY_BLOCK = re.compile(r"^(?:namespace (\S+)|section( \S+)?|noncomputable section( \S+)?)$")


def drop_empty_blocks(lines: list[str], owner: dict[int, int]) -> tuple[str, dict[int, int]]:
    """The text of `lines` without `namespace X … end X` and `section … end` blocks that hold
    only blank lines, with the line -> chunk map `owner` renumbered."""
    keep = list(range(len(lines)))
    changed = True
    while changed:
        changed = False
        for k, j in enumerate(keep):
            m = EMPTY_BLOCK.match(lines[j])
            if not m:
                continue
            nxt = k + 1
            # blank lines, and `variable`/`open` lines alone, do not make a block worth keeping
            while nxt < len(keep) and (not lines[keep[nxt]].strip() or
                                       lines[keep[nxt]].startswith(("variable ", "open "))):
                nxt += 1
            name = m.group(1) or (m.group(2) or m.group(3) or "").strip()
            if nxt < len(keep) and lines[keep[nxt]].strip() == f"end {name}".strip():
                after = nxt + 1
                while after < len(keep) and not lines[keep[after]].strip() and k > 0 and \
                        not lines[keep[k - 1]].strip():
                    after += 1
                del keep[k:after]
                changed = True
                break
    out = [lines[j] for j in keep]
    new_owner = {n + 1: owner[j + 1] for n, j in enumerate(keep) if j + 1 in owner}
    return "\n".join(out) + "\n", new_owner


GENERIC_VAR = re.compile(r"^variable\b.*?\{(\w+)\s*:\s*Type[^}]*\}.*\[(Field|LinearOrderedField|"
                         r"CommRing|Ring|Semiring|LinearOrder|IsStrictOrderedRing)\b")
NAME = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:def|abbrev)\s+([\w.']+)")


def generic_defs(chunks: list[list[str]], kinds: list[str], floors_copy: bool = False,
                 imported: dict[str, str] | None = None,
                 nscopes: list[set[str]] | None = None,
                 hand: set[str] | None = None) -> dict[int, tuple[str, str, int]]:
    """The definitions stated over a type `K` with Mathlib classes (`variable {K : Type}
    [Field K] ...`): chunk index -> (name, the type variable, its number of instances)."""
    out: dict[int, tuple[str, str]] = {}
    # per namespace or section: the generic variable, if any
    scopes: list[tuple[str, int] | None] = []
    kdeps: set[str] = set()
    for i, c in enumerate(chunks):
        line = c[0] if c else ""
        if line.startswith(("namespace ", "section", "noncomputable section")):
            scopes.append(None)
        elif line.startswith("end") and scopes:
            scopes.pop()
        elif line.startswith("variable"):
            m = GENERIC_VAR.match(line)
            if m and scopes:
                scopes[-1] = (m.group(1), line.count("["))
            gv = next((v for v in reversed(scopes) if v), None)
            if gv:   # section variables whose type is over `K` (`{G : DCGrid n K}`)
                text = " ".join(x.strip() for x in c)
                for names, typ in re.findall(r"[({]([^(){}:]+?)\s*:\s*([^(){}]+)[)}]", text):
                    if re.search(rf"(?<![\w.]){re.escape(gv[0])}(?![\w'])", typ):
                        kdeps.update(names.split())
        elif kinds[i] == "def":
            var = next((v for v in reversed(scopes) if v), None)
            first = first_code(c) or ""
            m = NAME.match(first)
            code = "\n".join(code_map(c, lambda x: x, lambda x: ""))
            own = re.search(r"\[(?:Field|CommRing|Ring|Semiring|LinearOrder) (\w+)\]", code)
            if own and not (var and var[0] == own.group(1)):
                var = (own.group(1), 0)
            inst = re.match(r"^(?:@\[[^\]]*\]\s*)?instance\b", first)
            if var and (m or inst) and (
                    re.search(rf"(?<![\w.]){re.escape(var[0])}(?![\w'])", code) or
                    any(re.search(rf"(?<![\w.']){re.escape(d)}(?![\w'])", code) for d in kdeps)):
                out[i] = (m.group(1) if m else "", *var)
            elif m and (SUM.search(code) or re.search(r"\|(?! )[^|\n]+(?<! )\|", code) or
                        re.search(r"\.factorial\b|\bround \(", code) or
                        (floors_copy and re.search(r"[⌊⌈]", code))):
                out[i] = (m.group(1), "", 0)   # over `ℚ`, but needs a translated copy
    # a definition that uses a copied one is copied too, or the model would see the copy
    changed = True
    while changed:
        changed = False
        copied = [n.split(".")[-1] for n, _, _ in out.values() if n] + list(hand or ())
        for i, c in enumerate(chunks):
            if i in out or kinds[i] != "def":
                continue
            first = first_code(c) or ""
            m = NAME.match(first)
            inst = re.match(r"^(?:@\[[^\]]*\]\s*)?instance\b", first)
            code = "\n".join(code_map(c, lambda x: x, lambda x: ""))
            used = code if inst else code.split(":=", 1)[-1]
            if (m or inst) and (any(re.search(rf"(?<![\w']){re.escape(n)}(?![\w'])", used)
                                    for n in copied) or
                                (imported and imp_used(used, imported, nscopes[i]))):
                out[i] = (m.group(1) if m else "", "", 0)
                changed = True
    for i in [i for i, (n, _, _) in out.items() if n in (hand or ())]:
        del out[i]
    return out


SUM = re.compile(r"([∑∏]) (\w+)(?: : Fin \w+| ∈ (?:Finset\.)?range ([\w.]+|\([^()]*\)))?, ")


# the operators that bind less than `∑ x, e` (precedence 67), so end its summand
LOWER = re.compile(r" (?:[+\-≤<=≥>≠∧∨→↔]|then|else|with|:=)[ \n]")


def sums_to_lists(text: str) -> str:
    """`∑ i, e` (over `Fin n`) as `(List.ofFn fun i => e).sum` (`∏`: `.prod`), which core Lean
    computes; `e`
    runs to the first unmatched closing bracket or the end of the line."""
    while (m := SUM.search(text)):
        depth, j = 0, m.end()
        # a summand `if c then a else b` runs on: its `then`, `else` and the rest are its own
        is_if = text.startswith("if ", m.end())
        while j < len(text) and text[j] != "\n":
            c = text[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and not is_if and LOWER.match(text, j):   # below `∑`: it ends
                break
            j += 1
        body = text[m.end():j].rstrip()
        op, i, n = ("sum" if m.group(1) == "∑" else "prod"), m.group(2), m.group(3)
        new = (f"(List.ofFn fun {i} => {body}).{op}" if n is None else
               f"(List.ofFn fun (j : Fin {n}) => (fun {i} : Nat => {body}) j).{op}")
        text = text[:m.start()] + new + text[j:]
    return text


def signature(chunk: list[str], name: str) -> tuple[str, str] | None:
    """The binders of a definition `def name binders : T :=` and its explicit arguments as an
    application (` x y`); `None` if it is not of that form."""
    text = "\n".join(chunk)
    m = re.search(rf"(?:def|abbrev)\s+{re.escape(name)}\b", text)
    if not m:
        return None
    ends = [j for j in (text.find(":=", m.end()), text.find("\n  |", m.end())) if j >= 0]
    if not ends:
        return None
    head = text[m.end():min(ends)]
    depth, colon = 0, None
    for j, ch in enumerate(head):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth -= 1
        elif ch == ":" and depth == 0:
            colon = j
    if colon is None:
        return None
    binders = " ".join(head[:colon].split())
    args = []
    for grp in re.finditer(r"\(([^():]+):", binders):
        args += grp.group(1).split()
    # arguments matched by patterns (`def f : A → B → C | ...`): named `a0`, `a1`, ...
    parts, depth, cur = [], 0, ""
    for ch in " ".join(head[colon + 1:].split()):
        depth += ch in "([{" and 1 or (ch in ")]}" and -1 or 0)
        if ch == "→" and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    for k, t in enumerate(parts):
        dep = re.fullmatch(r"\((\w+) : (.+)\)", t)   # a named argument: `(n : ℕ) → …`
        a = dep.group(1) if dep else f"a{k}"
        binders += f" ({a} : {dep.group(2) if dep else t})"
        args.append(a)
    binders = binders.strip()
    return (" " + binders if binders else ""), "".join(" " + a for a in args)


def outside_strings(line: str, code, in_string: bool) -> tuple[str, bool]:
    """Apply `code` to the parts of `line` outside string literals, and to the code of their
    interpolations `{...}`, never to their text (a JSON key or a message must not change).
    `in_string` says whether the line starts inside a string (continued with a gap `\\`);
    returns the new line and whether it ends inside one."""
    out, buf, i = [], "", 0
    while i < len(line):
        ch = line[i]
        if in_string:
            if ch == "\\" and i + 1 < len(line):
                buf += line[i:i + 2]
                i += 2
                continue
            if ch == "{":
                j = line.find("}", i)
                if j > 0:
                    buf += "{" + code(line[i + 1:j]) + "}"
                    i = j + 1
                    continue
            buf += ch
            if ch == '"':
                out.append(buf)
                buf, in_string = "", False
        else:
            if ch == '"':
                out.append(code(buf))
                buf, in_string = '"', True
            elif ch == "'" and line[i:i + 3] in ("'\"'", "'\\'"):
                buf += line[i:i + 3]      # a character literal, not a string
                i += 3
                continue
            else:
                buf += ch
        i += 1
    out.append(buf if in_string else code(buf))
    ends_inside = in_string and line.rstrip().endswith("\\")
    return "".join(out), ends_inside


def code_map(chunk: list[str], code, comment) -> list[str]:
    """Apply `code` to the lines of code of a chunk (not to the text of their strings) and
    `comment` to those in comments."""
    out, depth, in_string = [], 0, False
    for line in chunk:
        start = depth
        depth += line.count("/-") - line.count("-/")
        if start > 0 or line.lstrip().startswith(("/-", "--")):
            out.append(comment(line))
        else:
            new, in_string = outside_strings(line, code, in_string)
            out.append(new)
    return out


def note_q(chunk: list[str], name: str) -> list[str]:
    """End the docstring of the copy `nameQ` with a pointer to the model's `name`."""
    short = name.split(".")[-1]
    note = f"Over `Rat`, the model's `{short}` (`{short}Q_eq`)."
    for j, line in enumerate(chunk):
        if line.rstrip().endswith("-/"):
            body = line.rstrip()[:-2].rstrip()
            one = f"{body} {note} -/"
            chunk = list(chunk)
            chunk[j:j + 1] = [one] if len(one) <= 100 else [body, note + " -/"]
            return chunk
    return chunk


def floors_to_core(text: str) -> str:
    """`⌊x⌋` and `⌈x⌉` only (the same as Mathlib's by `rfl`), for definitions over `ℚ` that move
    to `Defs` as they are."""
    return brackets_to_core(text, abs_too=False)


def brackets_to_core(text: str, abs_too: bool = True) -> str:
    """Mathlib's `⌊x⌋`, `⌈x⌉` and `|x|` on `ℚ` in core Lean's words: `x.floor` (the same by
    `rfl`), `-(-x).floor` (Mathlib's ceiling, by `rfl`) and `x.abs` (`Rat.abs_eq_abs`)."""
    for op, cl, fmt in (("⌊", "⌋", "({}).floor"), ("⌈", "⌉", "(-(-({})).floor)")):
        while op in text:
            a = text.index(op)
            b = text.find(cl, a)
            if b < 0:
                break
            text = text[:a] + fmt.format(text[a + 1:b]) + text[b + 1:]
    if not abs_too:
        return text
    text = re.sub(r"\b(\w+)\.factorial\b", r"fact \1", text)       # Englib.fact (`fact_eq`)
    text = re.sub(r"\bround \(", "Englib.roundQ (", text)            # (`roundQ_eq`)
    return re.sub(r"(?<![\w)\]])\|([^|\n=]+)\|", r"(\1).abs", text)   # not `| p => e |`


def rename(line: str, renames: dict[str, str], prefixes: set[str] | None = None) -> str:
    """Rename the definitions `renames` names (not fields: not after a `.` of a value), also
    when qualified by namespaces of the model (`prefixes`: `ACGrid.curSq`)."""
    if re.match(r"^\s+[\w']+\s*:(?!=)", line):   # a field declaration `  name : T`: not its name
        head, rest = re.match(r"^(\s+[\w']+\s*:)(.*)$", line).groups()
        return head + rename(rest, renames, prefixes)
    for old, new in renames.items():
        line = re.sub(rf"(?<![\w.']){re.escape(old)}(?![\w'])", new, line)
        if prefixes:
            alt = "|".join(re.escape(p) for p in sorted(prefixes, key=len, reverse=True))
            line = re.sub(rf"(?<![\w.'])((?:{alt})\.){re.escape(old)}(?![\w'])",
                          lambda m: m.group(1) + new, line)
    return line


def rename_dots(line: str, renames: dict[str, str], svars: list[str],
                fields: set[str] | None = None, dot_structs: set[str] | None = None) -> str:
    """Rename the calls `v.old` by dot notation on the section variables `svars` (not the
    model's structure fields `fields`, which `v.old` may read)."""
    for v in svars:
        for old, new in renames.items():
            if fields and old in fields:
                continue
            line = re.sub(rf"(?<![\w.']){re.escape(v)}\.{re.escape(old)}(?![\w'])", f"{v}.{new}",
                          line)
    if dot_structs:   # `S.flow` on any value (a binder of the definition), not a namespace
        for old, new in renames.items():
            if (fields and old in fields) or old not in dot_structs:
                continue
            line = re.sub(rf"((?:(?<![\w'])[\w']+|\)))\.{re.escape(old)}(?![\w'])",
                          lambda m: m.group(0) if m.group(1)[0].isupper() and
                          any(ch.islower() for ch in m.group(1)) else f"{m.group(1)}.{new}",
                          line)
    return line


def is_domain_model(mod: str) -> bool:
    top = mod.split(".")[1]
    return top not in ("Cert", "Run")


def surrogates(imp: str, done: dict[str, bool]) -> list[str]:
    """What a light module imports in place of `imp`: `imp` if it is light, its `Defs` if it can
    be split, else the same for the modules `imp` imports (so nothing light below is lost)."""
    if heavy_reason(imp) is None:
        return [imp]
    if is_domain_model(imp) and split_model(imp, done):
        return [imp + ".Defs"]
    out: list[str] = []
    for i in imports(imp):
        if i.startswith("Englib.") and not i.startswith("Englib.Cert."):
            out += [x for x in surrogates(i, done) if x not in out]
    return out


def split_model(mod: str, done: dict[str, bool], floors_copy: bool = False) -> bool:
    """Split `mod` into `mod.Defs` and `mod`; whether `mod.Defs` exists (and is light) after.
    If the model's proofs need its definitions as written, try again with every definition
    whose `⌊⌋` or `⌈⌉` are translated kept in the model, with a copy (`floors_copy`)."""
    if mod in done and not floors_copy:
        return done[mod]
    defs_mod = mod + ".Defs"
    if path_of(defs_mod).exists():
        done[mod] = heavy_reason(defs_mod) is None
        return done[mod]
    done[mod] = False
    if not is_domain_model(mod):
        return False
    src = path_of(mod)
    original = src.read_text(encoding="utf-8")
    if SECTION not in original:
        print(f"  {mod}: no `{SECTION}`, not split")
        return False
    header, body = split_header(original)
    field = re.search(r"## Field\n\nANZSRC 2020 `(\d{6})`", header)
    title = re.search(r"/-!\n# ([^\n]*)", header)
    if not title or (not field and mod.split(".")[1] != "Core"):
        print(f"  {mod}: no title or field in its docstring, not split")
        return False
    # imports of Defs: the light ones, and the Defs of the models it imports
    defs_imports = []
    for imp in re.findall(r"^public import (Englib\.[\w.]+)$", header, re.M):
        defs_imports += [i for i in surrogates(imp, done) if i not in defs_imports]
    chunks = chunks_of(body)
    kinds = [kind_of(c) for c in chunks]
    imported = imported_renames(mod)
    scopes = scopes_of(chunks)
    # a copy written by hand (`def xQ`, with its theorem `xQ_eq`) is used, not made again
    defined = {m.group(1) for c in chunks for m in [NAME.match(first_code(c) or "")] if m}
    hand = {n[:-1] for n in defined if n.endswith("Q") and n[:-1] in defined}
    generic = generic_defs(chunks, kinds, floors_copy, imported, scopes, hand)
    copied = {n for n, _, _ in generic.values() if n} | hand

    def mentions_copied(c: list[str]) -> bool:   # its meaning would change in `Defs`
        code = "\n".join(code_map(c, lambda x: x, lambda x: ""))
        code = re.sub(r"(?m)^(\s+)[\w']+(\s*:)", r"\1\2", code)   # a field's own name is no use
        return any(re.search(rf"(?<![\w'])(?:\w+\.)?{re.escape(n)}(?![\w'])", code)
                   for n in copied)

    in_defs = {i for i, k in enumerate(kinds) if k == "def" and
               not ((m := NAME.match(first_code(chunks[i]) or "")) and m.group(1) in hand) and
               not (i not in generic and
                    re.match(r"(?:@\[[^\]]*\]\s*)?structure ", first_code(chunks[i]) or "")
                    and mentions_copied(chunks[i]))}
    struct_off: set[int] = set()   # structural lines left out of Defs (Mathlib namespaces)
    imps = "".join(f"public import {i}\n" for i in defs_imports)
    defs_header = (HEADER + imps).rstrip("\n") + f"""

/-!
# {title.group(1)}: definitions

{wrap(f"The definitions of `{mod}` (see there for what they mean), without its theorems, so "
      "that the checker runs them without Mathlib.")}
{f"""
## Field

ANZSRC 2020 `{field.group(1)}`
""" if field else ""}-/

"""
    renames = {name: name + "Q" for name, _, _ in generic.values() if name}
    renames.update({n: n + "Q" for n in hand})
    defs_chunks = []
    nsparts = {p for c in chunks if c and c[0].startswith("namespace ")
               for p in c[0].split()[1].split(".")}   # the model's namespaces
    # the definitions in a structure's namespace (`State.flow`): callable as `S.flow`
    structs_here = {m.group(1) for c in chunks
                    for m in [re.match(r"(?:@\[[^\]]*\]\s*)?structure (\w+)", first_code(c) or "")]
                    if m}
    dot_names = set()
    stack: list[str] = []
    for c in chunks:
        line0 = c[0] if c else ""
        if line0.startswith("namespace "):
            stack += line0.split()[1].split(".")
        elif line0.startswith("end ") and stack:
            for _ in line0.split()[1].split("."):
                stack.pop() if stack else None
        else:
            m = NAME.match(first_code(c) or "")
            if m and stack and stack[-1] in structs_here:
                dot_names.add(m.group(1))
    fields = {m.group(1) for c in chunks if re.match(r"(?:@\[[^\]]*\]\s*)?structure ",
                                                     first_code(c) or "")
              for x in c for m in [re.match(r"^\s+([\w']+)\s*:(?!=)", x)] if m}
    gvars: list[list[str]] = [[]]   # the generic type variables in scope, per level
    for i, c in enumerate(chunks):
        line0 = c[0] if c else ""
        if line0.startswith(("namespace ", "section", "noncomputable section")):
            gvars.append([])
        elif line0.startswith("end") and len(gvars) > 1:
            gvars.pop()
        elif line0.startswith("variable"):
            gm = GENERIC_VAR.match(" ".join(x.strip() for x in c))
            if gm:
                gvars[-1].append(gm.group(1))
            # in `Defs`, over `Rat`: no type variable, no class on it
            for v in [v for lv in gvars for v in lv]:
                c = [re.sub(rf"\s*\{{{re.escape(v)}\s*:\s*Type[^}}]*\}}", "", x) for x in c]
                c = [re.sub(rf"\s*\[[A-Z]\w* {re.escape(v)}\]", "", x) for x in c]
                c = [re.sub(rf"(?<![\w.]){re.escape(v)}(?![\w'])", "Rat", x) for x in c]
            if c and c[0].strip() == "variable":
                c = [""]
        if i in generic:   # a copy needs no `omit [Class K] in`: it has no type variable
            c = [x for x in c if not re.match(r"^omit\b.*\bin\s*$", x)]
            kvar = generic[i][1]
            if kvar:
                c = [re.sub(rf"(?<![\w.]){re.escape(kvar)}(?![\w])", "Rat", x) for x in c]
            c = [re.sub(r"\s*\[[A-Z]\w* Rat\]", "", x) for x in c]
            c = sums_to_lists("\n".join(c)).split("\n")
            c = code_map(c, brackets_to_core, lambda x: x)
        sc = scopes[i]
        svars = section_vars(chunks, i)
        c = code_map(c, lambda x: imp_rename(rename_dots(rename(to_rat(x), renames, nsparts),
                                                         renames, svars, fields,
                                                         dot_names),
                                             imported, sc)
                     .replace("Type*", "Type u"), to_rat)
        if i not in generic:
            c = code_map(c, floors_to_core, lambda x: x)
        if i in generic:
            c = note_q(c, generic[i][0]) if generic[i][0] else c
            named = re.match(r"^(?:@\[[^\]]*\]\s*)?instance\s+(?:\(priority[^)]*\)\s+)?([\w']+)\b",
                             first_code(c) or "")
            if not generic[i][0] and named and not named.group(1).startswith(("(", "{", "[")):
                nm = named.group(1)   # a named instance: its copy gets a name of its own
                c = [re.sub(rf"(?<![\w.']){re.escape(nm)}(?![\w'])", nm + "Q", x) for x in c]
        defs_chunks.append(c)
    dpath = path_of(defs_mod)
    dpath.parent.mkdir(exist_ok=True)
    for needs, imp in (("fact ", "Englib.Core.Elementary.Factorial.Defs"),
                       ("Englib.roundQ", "Englib.Core.Elementary.Round.Defs")):
        if any(needs in x for c in defs_chunks for x in c) and imp not in defs_header:
            defs_header = defs_header.replace("module\n", f"module\n\npublic import {imp}", 1)
    if any("Type u" in x for c in defs_chunks for x in c):
        defs_chunks.insert(0, ["universe u"])
        defs_chunks.insert(1, [""])
        chunks.insert(0, [""])
        chunks.insert(0, [""])
        scopes[0:0] = [set(), set()]
        kinds[0:0] = ["struct", "blank"]
        generic = {i + 2: g for i, g in generic.items()}
        in_defs = {i + 2 for i in in_defs}
    # an instance found twice (a copy, and one left over from an earlier split): the copy stays
    def inst_code(i: int) -> str | None:
        code = " ".join("\n".join(code_map(defs_chunks[i], lambda x: x, lambda x: "")).split())
        return code if re.match(r"(?:@\[[^\]]*\]\s*)?instance\b", code) else None
    copies = {inst_code(i) for i in generic if inst_code(i)}
    seen_inst: set[str] = set()
    for i in range(len(defs_chunks)):
        code = inst_code(i)
        if code is None:
            continue
        if i not in generic and code in copies:   # the leftover: from both files
            defs_chunks[i] = chunks[i] = [""]
            kinds[i] = "blank"
            in_defs.discard(i)
            continue
        if code in seen_inst:   # the same copy twice: once in Defs (the model keeps its own)
            defs_chunks[i] = [""]
        seen_inst.add(code)
    for _ in range(MAX_ROUNDS):
        text, owner = render(defs_header, defs_chunks,
                             lambda i: (i in in_defs) or (kinds[i] in ("struct", "blank")
                                                          and i not in struct_off))
        dpath.write_text(text, encoding="utf-8")
        ok, errs = build_wrapped(defs_mod, dpath)
        if ok:
            break
        if os.environ.get("LIGHTIFY_DEBUG"):
            Path(os.environ["LIGHTIFY_DEBUG"] + ".defs0").write_text(text, encoding="utf-8")
        mine = [(ln, msg) for f, ln, msg in errs if Path(f) == dpath.relative_to(ROOT)]
        if not mine:
            print(f"  {mod}: Defs failed without a located error")
            dpath.unlink()
            return False
        moved = False
        for ln, msg in mine:
            i = owner.get(ln)
            if i is None:
                continue
            if i in in_defs:
                in_defs.discard(i)
                moved = True
                if os.environ.get("LIGHTIFY_DEBUG"):
                    m = NAME.match(first_code(chunks[i]) or "")
                    print(f"    kept in the model: {m.group(1) if m else i} ({msg[:90]})")
            elif kinds[i] == "struct" and not chunks[i][0].startswith(("namespace", "end ",
                                                                         "section")):
                struct_off.add(i)
                moved = True
        if not moved:
            if os.environ.get("LIGHTIFY_DEBUG"):
                Path(os.environ["LIGHTIFY_DEBUG"]).write_text(text, encoding="utf-8")
            print(f"  {mod}: Defs error not in a definition: {mine[0][1][:80]}")
            dpath.unlink()
            return False
    else:
        dpath.unlink()
        return False
    if not in_defs:
        dpath.unlink()
        print(f"  {mod}: no definition compiles without Mathlib")
        return False
    model_header = header.replace("module\n\n", f"module\n\npublic import {defs_mod}\n", 1)
    moved_generic = [(i, g) for i, g in generic.items() if i in in_defs and g[0]]
    def code(i: int) -> str:   # the code of chunk `i`, without its comments
        return "\n".join(code_map(chunks[i], lambda x: x, lambda x: ""))

    def add_import(imp: str) -> None:
        nonlocal model_header
        if not re.search(rf"^public import {re.escape(imp)}$", model_header, re.M):
            model_header = model_header.replace(
                f"public import {defs_mod}\n", f"public import {defs_mod}\npublic import {imp}\n",
                1)

    if any(re.search(r"\|(?! )[^|\n]+(?<! )\|", code(i)) for i, _ in moved_generic):
        add_import("Englib.Core.Elementary.RatAbs")
    for needs, imp in (("factorial", "Englib.Core.Elementary.Factorial"),
                       ("round (", "Englib.Core.Elementary.Round")):
        if any(needs in code(i) for i, _ in moved_generic):
            add_import(imp)
    if any(SUM.search(code(i)) for i, _ in moved_generic):
        add_import("Mathlib.Algebra.BigOperators.Fin")
    names = [n for _, (n, _, _) in moved_generic] + sorted(hand)   # copies made or by hand
    variant: dict[int, int] = {}
    while True:
        text, owner = model_text(model_header, chunks, in_defs, generic, moved_generic, names,
                                 variant, imported, scopes)
        src.write_text(text, encoding="utf-8")
        ok, errs = build_wrapped(mod, src)
        if ok:
            break
        bumped = False
        failing = {owner.get(ln) for f, ln, _ in errs if Path(f) == src.relative_to(ROOT)}
        for i in failing:   # the next proof, once per round however many errors it has
            if i in variant and variant[i] < len(proofs_of(i)) - 1:
                variant[i] += 1
                bumped = True
        if not bumped:
            if os.environ.get("LIGHTIFY_DEBUG"):   # keep the failing model and its errors
                Path(os.environ["LIGHTIFY_DEBUG"]).write_text(
                    text + "\n/- errors:\n" + "\n".join(f"{ln}: {m}" for _, ln, m in errs) + "\n-/\n",
                    encoding="utf-8")
                Path(os.environ["LIGHTIFY_DEBUG"] + ".defs").write_text(
                    dpath.read_text(encoding="utf-8"), encoding="utf-8")
            src.write_text(original, encoding="utf-8")
            dpath.unlink()
            first = errs[0][2][:80] if errs else "?"
            print(f"  {mod}: the model does not compile after the split ({first}); restored")
            if not floors_copy:
                return split_model(mod, done, True)
            return False
    wrap_files(src, dpath)
    print(f"  {mod}: split, {len(in_defs)} definitions in Defs")
    done[mod] = heavy_reason(defs_mod) is None
    return done[mod]


PROOFS: dict[int, list[str]] = {}


def proofs_of(i: int) -> list[str]:
    """The proofs `model_text` tries, in order, for the copy of chunk `i`."""
    return PROOFS.get(i, ["rfl"])


def proof_list(rw: list[str], name: str, args: str, local: list[str] | None = None) -> list[str]:
    """Proofs of `xQ args = x args`: `rfl` or `simp only` with the definitions and the theorems
    `Q_eq` of what they use; then, for a recursive definition, induction on each argument (the
    later ones generalized) or on the definition itself, closed by the same `simp only`."""
    simp = f"by simp only [{', '.join(rw)}]"
    out = [("rfl" if len(rw) == 2 else simp), simp, simp + "; rfl"]
    # a copy passed unapplied (`f Curve.rangeLoQ`): rewrite it as a function, `xQ = x` by `ext`
    funs = [f"(by ext; simp only [{e}] : @{e[:-3]} = @{e[:-4]})" for e in rw[2:]
            if e.endswith("Q_eq")]
    if funs:
        others = [e for e in rw[2:] if not e.endswith("Q_eq")]   # `Fin.sum_ofFn` and the like
        out.append(f"by simp only [{', '.join(rw[:2] + funs + others)}]")
    if local:   # unfold the module's own definitions it calls
        deep = f"by simp only [{', '.join(rw + local)}]"
        out += [deep, deep + "; rfl"]
    # induction on the copy: its conditions (core's order on `Rat`) are then the hypotheses
    rwc = ", ".join(rw + funs + ["Rat.cast_id"])
    out.append(f"by fun_induction {name}Q{args} <;> simp +zetaDelta only [{rwc}, *] <;> "
               "(try split_ifs) <;> first | rfl | (exfalso; linarith) | simp_all")
    out.append(f"by fun_induction {name}Q{args} <;> simp_all [{rwc}]")
    argl = [a for a in args.split() if re.fullmatch(r"[\w']+", a)]
    for k in reversed(range(len(argl))):
        gen = f" generalizing {' '.join(argl[k + 1:])}" if argl[k + 1:] else ""
        out.append(f"by induction {argl[k]}{gen} <;> simp only [{', '.join(rw)}, *]")
        out.append(f"by induction {argl[k]}{gen} <;> simp_all only [{', '.join(rw)}]")
    out.append(f"by fun_induction {name}{args} <;> simp only [{', '.join(rw)}, *]")
    out.append(f"by fun_induction {name}{args} <;> simp_all [{', '.join(rw)}]")
    return out


def build_wrapped(mod: str, path: Path):
    """`build(mod)`; when the only errors are lines over 100 characters, wrap `path` and build
    again."""
    ok, errs = build(mod)
    if not ok and errs and all("character limit" in m for _, _, m in errs):
        wrap_files(path)
        ok, errs = build(mod)
    return ok, errs


def wrap_files(*paths: Path) -> None:
    """Lines within 100 characters (`scripts/wrap_lean.py`): light files have no Mathlib lint."""
    subprocess.run([sys.executable, str(ROOT / "scripts" / "wrap_lean.py"),
                    *[str(p) for p in paths if p.exists()]], cwd=ROOT, capture_output=True)


def statement_lines(head: str, binders: str) -> list[str]:
    """`head binders :` within 100 characters: binders moved to new lines (indented 4) as
    needed, each group `(…)`, `{…}`, `[…]` kept whole."""
    groups, depth, cur = [], 0, ""
    for ch in binders.strip():
        cur += ch
        depth += ch in "([{⦃" and 1 or (ch in ")]}⦄" and -1 or 0)
        if depth == 0 and ch in ")]}⦄":
            groups.append(cur.strip())
            cur = ""
    if cur.strip():
        groups.append(cur.strip())
    lines, line = [], head
    for g in groups:
        if len(line) + 1 + len(g) + 2 > 100:
            lines.append(line)
            line = "    " + g
        else:
            line += " " + g
    lines.append(line + " :")
    return lines


def outer_cut(line: str, sep: str) -> int:
    """The last `sep` before column 100 outside parentheses (a `(by …)` term stays whole)."""
    depth, best = 0, -1
    for j, ch in enumerate(line[:100]):
        depth += (ch == "(") - (ch == ")")
        if depth == 0 and line.startswith(sep, j):
            best = j
    return best


def proof_lines(tactic: str) -> list[str]:
    """A tactic proof `t1 <;> t2 <;> ...` laid out within 100 characters: one step per line,
    long `[...]` lists broken after a comma."""
    steps = tactic.split(" <;> ")
    out = []
    for k, step in enumerate(steps):
        line = ("  " if k == 0 else "    ") + step + (" <;>" if k < len(steps) - 1 else "")
        while len(line) > 100:
            cut = outer_cut(line, ", ")
            if cut < 0 or cut < 10:
                cut = line.rfind(" ", 10, 100)
                if cut < 0:
                    break
                out.append(line[:cut])
                line = "        " + line[cut + 1:]
                continue
            out.append(line[:cut + 1])
            line = "      " + line[cut + 2:]
        out.append(line)
    return out


def section_vars(chunks: list[list[str]], i: int) -> list[str]:
    """The explicit variables `(x : T)` in scope at chunk `i` (from `variable` lines)."""
    levels: list[list[str]] = [[]]
    for c in chunks[:i]:
        line = c[0] if c else ""
        if line.startswith(("namespace ", "section", "noncomputable section")):
            levels.append([])
        elif line.startswith("end") and len(levels) > 1:
            levels.pop()
        elif line.startswith("variable"):
            text = " ".join(x.strip() for x in c)
            levels[-1] += [n for grp in re.findall(r"\(([^():]+):", text) for n in grp.split()]
    return [v for lv in levels for v in lv]


def section_var_types(chunks: list[list[str]], i: int,
                      implicit: bool = False) -> dict[str, str]:
    """The types of the explicit variables `(x y : T)` in scope at chunk `i` (with `implicit`,
    of the implicit ones `{x : T}`)."""
    out: dict[str, str] = {}
    pat = (r"\{([^{}:]+?)\s*:\s*([^{}]*)\}" if implicit else
           r"\(([^():]+?)\s*:\s*([^()]*(?:\([^()]*\)[^()]*)*)\)")
    for c in chunks[:i]:
        line = c[0] if c else ""
        if line.startswith("variable"):
            text = " ".join(x.strip() for x in c)
            for names, typ in re.findall(pat, text):
                for n in names.split():
                    out[n] = typ.strip()
    return out


def model_text(model_header, chunks, in_defs, generic, moved_generic, names, variant,
               imported=None, scopes=None):
    """The model after the split: each translated definition followed by `xQ_eq`, proved by the
    proof `variant[i]` of `proof_list`."""
    model_chunks = [list(c) for c in chunks]
    nsparts = {p for c in chunks if c and c[0].startswith("namespace ")
               for p in c[0].split()[1].split(".")}
    own_defs = [m.group(1) for c in chunks for m in [NAME.match(first_code(c) or "")] if m]
    # the full name of each moved definition, so that its `xQ_eq` is found from any namespace
    stack: list[list[str]] = []
    ns_at: list[str] = []
    for c in chunks:
        line0 = c[0] if c else ""
        if line0.startswith("namespace "):
            stack.append(line0.split()[1].split("."))
        elif line0.startswith(("section", "noncomputable section")):
            stack.append([])
        elif line0.startswith("end") and stack:
            stack.pop()
        ns_at.append(".".join(p for lv in stack for p in lv))
    qual = {n: f"{ns_at[i]}.{n}" if ns_at[i] else n for i, (n, _, _) in moved_generic if n}
    for i, (name, kvar, _) in moved_generic:
        sig = signature(chunks[i], name)
        model_chunks[i] = c = list(chunks[i])
        short = name.split(".")[-1]
        if sig is None:
            continue
        binders, args = sig
        svars = section_vars(chunks, i)
        code_i = "\n".join(code_map(chunks[i], lambda x: x, lambda x: ""))
        used_vars = [v for v in svars if re.search(rf"(?<![\w.']){re.escape(v)}(?![\w'])", code_i)]
        args = "".join(f" {v}" for v in used_vars) + args
        if kvar:   # generic over `K`: the variables it uses are bound at `ℚ` in the theorem
            types = section_var_types(chunks, i)
            extra = "".join(
                f" ({v} : {re.sub(rf'(?<![\w.]){re.escape(kvar)}(?![\w])', 'ℚ', types[v])})"
                for v in used_vars if v in types and re.search(rf"(?<![\w.]){re.escape(kvar)}(?![\w])",
                                                               types[v]))
            imp = section_var_types(chunks, i, implicit=True)
            kre = rf"(?<![\w.]){re.escape(kvar)}(?![\w])"
            extra += "".join(   # implicit ones over `K`, seen in the definition: at `ℚ` too
                f" {{{v} : {re.sub(kre, 'ℚ', t)}}}" for v, t in imp.items()
                if re.search(kre, t) and
                re.search(rf"(?<![\w.']){re.escape(v)}(?![\w'])", code_i) and
                not re.search(rf"[({{]\s*(?:[\w']+\s+)*{re.escape(v)}(?:\s+[\w']+)*\s*:",
                              binders))
            binders = extra + binders
            binders = re.sub(rf"(?<![\w.]){re.escape(kvar)}(?![\w])", "ℚ", binders)
        binders = re.sub(r"\s*\[[A-Z]\w* ℚ\]", "", binders)
        body = "\n".join(code_map(chunks[i], lambda x: x, lambda x: ""))
        rhs = body.split(":=", 1)[-1]
        used = [n for n in names if n != name and (
            re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])", rhs) or
            any(re.search(rf"(?<![\w.']){re.escape(p)}\.{re.escape(n)}(?![\w'])", rhs)
                for p in nsparts) or
            re.search(rf"[\w')]\.{re.escape(n)}(?![\w'])", rhs) or
            any(re.search(rf"(?<![\w.']){re.escape(v)}\.{re.escape(n)}(?![\w'])", rhs)
                for v in svars))]
        rw = [f"{name}Q", name] + [f"{qual.get(n, n)}Q_eq" for n in used]
        if imported:
            rw += [f"{f}Q_eq" for f in imp_used(body.split(":=", 1)[-1], imported, scopes[i])]
        for op in ("sum", "prod"):
            if re.search("∑" if op == "sum" else "∏", body) and SUM.search(body):
                rw.append(f"Fin.{op}_ofFn")
                if re.search(r"[∑∏] \w+ ∈ (?:Finset\.)?range", body):
                    rw.append(f"Finset.{op}_range")
        if re.search(r"\|(?! )[^|\n]+(?<! )\|", body):
            rw.append("Rat.abs_eq_abs")
        if re.search(r"\.factorial\b", body):
            rw.append("Englib.fact_eq")
        if re.search(r"\bround \(", body):
            rw.append("Englib.roundQ_eq")
        variant.setdefault(i, 0)
        tail = body.split(":=", 1)[-1]
        local = [n for n in own_defs if n != name and n not in names and
                 re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])", tail)]
        PROOFS[i] = proof_list(rw, name, args, local)
        proof = PROOFS[i][variant[i]]
        if "induction" in proof or "(by ext" in proof:   # a generous simp set: some go unused
            c += ["", "set_option linter.unusedSimpArgs false in",
                  "set_option linter.unusedTactic false in",
                  "set_option linter.unreachableTactic false in"]
        else:
            c += [""]
        app = f"{name}Q{args} = {name}{args}"
        c += [f"/-- The checker's `{short}Q` (over `ℚ`, in `Defs`) is `{short}`. -/",
              *statement_lines(f"theorem {name}Q_eq", binders),
              *([f"    {app} := {proof}"] if len(f"    {app} := {proof}") <= 100
                else [f"    {app} :=", f"  {proof}"]
                if len(f"    {app} :=") <= 100 and len(f"  {proof}") <= 100
                else [f"    {app} := by", *proof_lines(proof[3:])]
                if len(f"    {app} := by") <= 100
                else [f"    {name}Q{args} =", f"      {name}{args} :=", f"  {proof}"]
                if len(f"  {proof}") <= 100
                else [f"    {name}Q{args} =", f"      {name}{args} := by",
                      *proof_lines(proof[3:])])]
    return render(model_header, model_chunks,
                  lambda i: i not in in_defs or i in generic)  # generic: kept, with a copy


def q_renames(model: str) -> dict[str, str]:
    """The checker-side renames a split model asks for: each `theorem N.xQ_eq` of the model
    (in namespace `S`) renames `S.N.x` to `S.N.xQ`, and its shorter forms."""
    text = path_of(model).read_text(encoding="utf-8")
    out: dict[str, str] = {}
    stack: list[str] = []
    depth = 0   # inside a comment: `end …` there is text
    for line in text.split("\n"):
        start = depth
        depth += line.count("/-") - line.count("-/")
        if start > 0 or line.lstrip().startswith(("/-", "--")):
            continue
        if line.startswith("namespace "):
            stack += line.split()[1].split(".")
        elif line.startswith("end ") and stack:
            for _ in line.split()[1].split("."):
                stack.pop()
        m = re.match(r"theorem ([\w.']+)Q_eq\b", line)
        if m:
            full = stack + m.group(1).split(".")
            out[".".join(full)] = ".".join(full) + "Q"
    return out


IMPORTED_STRUCTS: set[str] = set()   # the structures of the models imported (for `v.x`)


def imported_renames(mod: str) -> dict[str, str]:
    """The copies over `Rat` that the models `mod` imports (all the way down) give: full name of
    `x` -> full name of `xQ` (from their theorems `xQ_eq`)."""
    out: dict[str, str] = {}
    seen: set[str] = set()
    todo = [i for i in imports(mod) if i.startswith("Englib.") and ".Cert." not in i]
    while todo:
        m = todo.pop()
        if m in seen or m.endswith(".Defs"):
            continue
        seen.add(m)
        for f in (path_of(m), path_of(m + ".Defs")):
            if f.exists():
                IMPORTED_STRUCTS.update(re.findall(r"^structure (\w+)",
                                                   f.read_text(encoding="utf-8"), re.M))
        if path_of(m + ".Defs").exists():
            out.update(q_renames(m))
        todo += [i for i in imports(m) if i.startswith("Englib.") and ".Cert." not in i]
    return out


def scopes_of(chunks: list[list[str]]) -> list[set[str]]:
    """For each chunk, the namespaces whose names it may write without their prefix: the current
    namespace and those around it, and the opened ones."""
    out: list[set[str]] = []
    stack: list[str] = []
    opened: list[list[str]] = [[]]
    for c in chunks:
        line = c[0] if c else ""
        if line.startswith("namespace "):
            stack += line.split()[1].split(".")
            opened.append([])
        elif line.startswith("section") or line.startswith("noncomputable section"):
            opened.append([])
        elif line.startswith("end") and len(opened) > 1:
            name = line.split()[1] if len(line.split()) > 1 else ""
            if name and stack[-len(name.split(".")):] == name.split("."):
                del stack[-len(name.split(".")):]
            opened.pop()
        elif line.startswith("open ") and not line.rstrip().endswith(" in"):
            opened[-1] += [o for o in line.split()[1:] if o not in ("scoped", "in")]
        prefixes = {".".join(stack[:k]) for k in range(len(stack) + 1)}
        here = set(prefixes)
        for group in opened:
            for o in group:
                here |= {(p + "." + o) if p else o for p in prefixes}
        out.append(here)
    return out


def imp_rename(line: str, imported: dict[str, str], scopes: set[str]) -> str:
    """Rename, in code, the uses of definitions that imported models copy over `Rat`: any
    qualified form `A.x` that ends the full name, and `x` alone where its namespace is in
    `scopes`."""
    for full, new in imported.items():
        parts = full.split(".")
        for k in range(len(parts) - 1, 0, -1):
            tail = ".".join(parts[-k - 1:])
            line = re.sub(rf"(?<![\w.']){re.escape(tail)}(?![\w'])", tail + "Q", line)
        if ".".join(parts[:-1]) in scopes:
            line = re.sub(rf"(?<![\w.']){re.escape(parts[-1])}(?![\w'])", parts[-1] + "Q", line)
        if len(parts) > 2 and parts[-2] in IMPORTED_STRUCTS:   # `v.x`, `v` of structure `T`
            line = re.sub(rf"((?:[\w']+|\)))\.{re.escape(parts[-1])}(?![\w'])",
                          lambda m: m.group(0) if m.group(1)[0].isupper() and
                          any(ch.islower() for ch in m.group(1))
                          else f"{m.group(1)}.{parts[-1]}Q", line)
    return line


def imp_used(text: str, imported: dict[str, str], scopes: set[str]) -> list[str]:
    """The imported definitions with a copy over `Rat` that `text` uses (full names)."""
    return [f for f in imported if imp_rename(text, {f: imported[f]}, scopes) != text]


def checker_rename(line: str, renames: dict[str, str], opened: set[str],
                   structs: set[str], own_fields: set[str] | None = None) -> str:
    """Rename, in a checker, the uses of definitions that `Defs` gives over `Rat` as `xQ`: any
    qualified form `A.B.x` that ends a full name `…A.B.x`, and `x` alone if its namespace is
    opened."""
    for full, new in renames.items():
        parts = full.split(".")
        for k in range(len(parts) - 1, 0, -1):
            tail = ".".join(parts[-k - 1:]) if k < len(parts) else full
            line = re.sub(rf"(?<![\w.']){re.escape(tail)}(?![\w'])", tail + "Q", line)
        # `v.x` for a value `v` of the model's structure `parts[-2]`; not a field `x` of the
        # checker's own structures (`b.active` of a JSON literal)
        if parts[-2] in structs and parts[-1] not in (own_fields or set()):
            # not after a namespace or type (`Formula.sub`): those are capitalised
            line = re.sub(rf"((?:[\w']+|\)))\.{re.escape(parts[-1])}(?![\w'])",
                          lambda m: m.group(0) if m.group(1)[0].isupper() and
                          any(ch.islower() for ch in m.group(1))
                          else f"{m.group(1)}.{parts[-1]}Q", line)
        if ".".join(parts[:-1]) in opened or parts[-2] in opened:
            line = re.sub(rf"(?<![\w.']){re.escape(parts[-1])}(?![\w'])", parts[-1] + "Q", line)
    return line


def lightify(cert: str, done: dict[str, bool]) -> bool:
    if heavy_reason(cert) is None and build(cert)[0]:   # light imports, and it compiles
        print(f"{cert}: already light")
        return True
    print(f"{cert}:")
    src = path_of(cert)
    original = src.read_text(encoding="utf-8")
    header, body = split_header(original)
    models, dropped = [], []
    for imp in re.findall(r"^public import (Englib\.[\w.]+)$", header, re.M):
        if heavy_reason(imp) is None:
            continue
        if imp.startswith("Englib.Cert.") and imp != cert:   # a checker module it builds on
            if lightify(imp, done):
                heavy_reason.cache_clear()
                continue
            print(f"  not light: imports {imp}, not light")
            return False
        if not is_domain_model(imp):
            print(f"  not light: imports {imp} ({heavy_reason(imp)})")
            return False
        if split_model(imp, done):
            models.append(imp)
        else:   # nothing to run in it (a model over `ℝ`): only `Meaning` may need it
            dropped.append(imp)
    new_header = header
    for m in models:
        new_header = new_header.replace(f"public import {m}\n", f"public import {m}.Defs\n")
    for m in dropped:
        subs = [i for i in surrogates(m, done) if f"public import {i}\n" not in new_header]
        new_header = new_header.replace(f"public import {m}\n",
                                        "".join(f"public import {i}\n" for i in subs))
    renames: dict[str, str] = {}
    structs: set[str] = set()
    reached: set[str] = set()

    def walk(x: str) -> None:   # the models whose `Defs` the checker reaches
        if x in reached or not x.startswith("Englib."):
            return
        reached.add(x)
        for i in imports(x):
            walk(i)
    for m in models:
        walk(m + ".Defs")
    for c in re.findall(r"^public import (Englib\.Cert\.[\w.]+)$", header, re.M):
        walk(c)   # the light checkers it imports reach models too
    for x in reached:   # the structures of every module reached (`FinGraph` in `Core.Graph`)
        if path_of(x).exists() and ".Cert." not in x:
            structs |= set(re.findall(r"^structure (\w+)", path_of(x).read_text(encoding="utf-8"),
                                      re.M))
    for m in sorted({x[:-len(".Defs")] for x in reached if x.endswith(".Defs")} | set(models)):
        renames |= q_renames(m)
        for f in (path_of(m), path_of(m + ".Defs")):
            if f.exists():
                structs |= set(re.findall(r"^structure (\w+)", f.read_text(encoding="utf-8"),
                                          re.M))
    opened = {w for w in re.findall(r"^open ([^\n]*)$", body, re.M) for w in w.split()}
    opened |= {"Englib." + w for w in opened}
    for ns in re.findall(r"^namespace ([\w.]+)$", body, re.M):   # names seen from inside
        parts = ns.split(".")
        opened |= {".".join(parts[:k]) for k in range(1, len(parts) + 1)}
    own_fields = {m.group(1) for c in chunks_of(body)
                  if re.match(r"(?:@\[[^\]]*\]\s*)?structure ", first_code(c) or "")
                  for x in c for m in [re.match(r"^\s+([\w']+)\s*:(?!=)", x)] if m}
    chunks = [code_map(c, lambda x: brackets_to_core(
                  checker_rename(to_rat(sums_to_lists(x)), renames, opened, structs,
                                 own_fields)), to_rat)
              for c in chunks_of(body)]
    orig_chunks = chunks_of(body)
    kinds = [kind_of(c) for c in chunks]
    moved: set[int] = set()
    struct_off: set[int] = set()
    open_fix: dict[int, list[str]] = {}
    for _ in range(MAX_ROUNDS):
        def keep(i):
            return i not in moved and i not in struct_off
        cur = [open_fix.get(i, c) for i, c in enumerate(chunks)]
        text, owner = render(new_header, cur, keep)
        src.write_text(text, encoding="utf-8")
        ok, errs = build_wrapped(cert, src)
        if ok:
            break
        mine = [(ln, msg) for f, ln, msg in errs if Path(f) == src.relative_to(ROOT)]
        if not mine:
            src.write_text(original, encoding="utf-8")
            print(f"  not light: a module it imports fails ({errs[0][0] if errs else ''}: "
                  f"{errs[0][2][:80] if errs else '?'})")
            return False
        progress = False
        for ln, msg in mine:
            i = owner.get(ln)
            if i is None:
                continue
            real = re.search(r"ℝ|\bReal\b|noncomputable", "\n".join(chunks[i]))
            if (kinds[i] == "theorem" or (kinds[i] == "def" and real)) and i not in moved:
                moved.add(i)
                progress = True
            elif kinds[i] == "struct" and chunks[i][0].startswith("open "):
                words = chunks[i][0].split()[1:]
                keepw = [w for w in words if w.startswith("Englib")]
                if keepw and keepw != words:
                    open_fix[i] = ["open " + " ".join(keepw)]
                    progress = True
                elif not keepw and i not in struct_off:
                    struct_off.add(i)
                    progress = True
        if not progress:
            if os.environ.get("LIGHTIFY_DEBUG"):
                Path(os.environ["LIGHTIFY_DEBUG"]).write_text(
                    src.read_text(encoding="utf-8") + "\n/- errors:\n" +
                    "".join(f"{ln}: {msg}\n" for ln, msg in mine) + "-/\n", encoding="utf-8")
            src.write_text(original, encoding="utf-8")
            ln, msg = mine[0]
            i = owner.get(ln)
            what = (first_code(chunks[i]) or "?").strip()[:60] if i is not None else "?"
            print(f"  not light: `{what}`: {msg[:90]}")
            return False
    else:
        src.write_text(original, encoding="utf-8")
        print("  not light: too many rounds")
        return False
    if moved:
        if not write_meaning(cert, header, orig_chunks, kinds, moved, models + dropped,
                             renames):
            src.write_text(original, encoding="utf-8")
            return False
    heavy_reason.cache_clear()
    why = heavy_reason(cert)
    if why:
        print(f"  compiles, but still not light: {why}")
        return False
    wrap_files(path_of(cert), path_of(cert + ".Meaning"))
    print(f"  light ({len(moved)} theorems to Meaning)")
    return True


def q_fields(text: str, renames: dict[str, str]) -> dict[str, dict[str, list[str]]]:
    """For each structure of a checker, its fields whose type uses a copy over `Rat` (`xQ`),
    directly or through a definition of the checker, with the names `simp only` needs to state
    them with the model's names: the checker's definitions to unfold and the `xQ_eq` theorems."""
    q_of = {v.split(".")[-1]: v for v in renames.values()}

    def uses(t: str) -> list[str]:
        return [q for q in q_of if re.search(rf"(?<![\w']){re.escape(q)}(?![\w'])", t)]

    defs = {}
    for m in re.finditer(r"^def (\w+)[^\n]*\n((?:  [^\n]*\n)*)", text, re.M):
        found = uses(m.group(0))
        if found:
            defs[m.group(1)] = found
    out: dict[str, dict[str, list[str]]] = {}
    for m in re.finditer(r"^structure (\w+)[^\n]*where\n((?:(?:  [^\n]*)?\n)*)", text, re.M):
        field, types = None, {}
        for line in m.group(2).split("\n"):
            f = re.match(r"^  (\w+) : ", line)
            if f:
                field = f.group(1)
                types[field] = ""
            if field:
                types[field] += line + "\n"
        for field, t in types.items():
            unfold = [d for d in defs if re.search(rf"\b{d}\b", t)]
            qs = sorted(set(uses(t)) | {q for d in unfold for q in defs[d]})
            if qs:
                out.setdefault(m.group(1), {})[field] = unfold + [q_of[q] + "_eq" for q in qs]
    return out


def bridge(text: str, fields: dict[str, dict[str, list[str]]]) -> str:
    """A theorem whose proof uses fields stated with `xQ`: restate them with the model's names
    first (`have h := V.ok; simp only [xQ_eq] at h`), then run the proof on those."""
    binders = re.findall(r"\((\w+) : (\w+)\)", text)
    a = text.find(" :=")
    if a < 0:
        return text
    stmt, proof = text[:a], text[a + 3:].lstrip(" ")
    haves = []
    for v, st in binders:
        for f, lemmas in sorted(fields.get(st, {}).items()):
            if re.search(rf"\b{v}\.{f}\b", proof):
                h = f"h_{v}_{f}"
                haves += [f"  have {h} := {v}.{f}", f"  simp only [{', '.join(lemmas)}] at {h}"]
                proof = re.sub(rf"\b{v}\.{f}\b", h, proof)
    if not haves:
        return text
    if proof.startswith("by"):
        rest = proof[2:].lstrip(" ")
        body = rest[1:] if rest.startswith("\n") else "  " + rest
    else:
        body = "  exact " + proof.lstrip("\n").lstrip()
    return stmt + " := by\n" + "\n".join(haves) + "\n" + body


def write_meaning(cert, header, chunks, kinds, moved, models, renames=None) -> bool:
    """Write `cert.Meaning` with the moved theorems; whether it compiles. If it does not, try
    again with the proofs reading the checker's fields through the `xQ_eq` theorems."""
    if write_meaning1(cert, header, chunks, kinds, moved, models, None):
        return True
    if not renames:
        return False
    fields = q_fields(path_of(cert).read_text(encoding="utf-8"), renames)
    return write_meaning1(cert, header, chunks, kinds, moved, models, fields)


def write_meaning1(cert, header, chunks, kinds, moved, models, bridged) -> bool:
    """One try of `write_meaning`."""
    meaning = cert + ".Meaning"
    title = re.search(r"/-!\n# ([^\n]*)", header).group(1).replace(" (JSON)", "")
    names = []
    for i in sorted(moved):
        m = re.search(r"(?:theorem|lemma) ([^\s(:{\[]+)", "\n".join(chunks[i]))
        if m:
            names.append(m.group(1))
    opens = [c[0] for i, c in enumerate(chunks) if kinds[i] == "struct" and
             c[0].startswith("open ")]
    opens = list(dict.fromkeys(opens))
    opens = [o for o in opens if not any(p != o and set(o.split()[1:]) <= set(p.split()[1:])
                                         for p in opens)]
    ext = [i for i in re.findall(r"^public import ([\w.]+)$", header, re.M)
           if not i.startswith("Englib.")]
    # the theorems of the checkers it imports may have moved to their own `Meaning`
    metas = [i + ".Meaning" for i in re.findall(r"^public import (Englib\.Cert\.[\w.]+)$", header,
                                              re.M) if path_of(i + ".Meaning").exists()]
    imports = [cert] + models + metas + ext
    lst = "\n".join(f"* `Cert.{n}`." for n in names)
    body_parts = []
    # theorems in their namespace: reopen the namespace each moved theorem was in
    stack: list[str] = []
    variables: list[list[str]] = [[]]   # the `variable` lines in scope, per namespace level
    for i, c in enumerate(chunks):
        line = c[0] if c else ""
        if line.startswith("namespace "):
            stack.append(line.split()[1])
            variables.append([])
        elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
            stack.pop()
            variables.pop()
        elif line.startswith("variable "):
            variables[-1].append("\n".join(c).strip())
        if i in moved:
            text = "\n".join(c)
            text = bridge(text, bridged) if bridged else text
            used = [v for lv in variables for v in lv]
            if used:
                text = "\n".join(used) + "\n\n" + text
            body_parts.append((".".join(stack), text))
    out = []
    inner = "".join(f"{o}\n" for o in opens if not o.split()[1].startswith("Englib"))
    for nsname, text in body_parts:
        out.append(f"namespace {nsname}\n\n{inner}\n{text}\n\nend {nsname}" if nsname else text)
    content = (HEADER + "".join(f"public import {i}\n" for i in imports)).rstrip("\n") + f"""

/-!
# {title}: what a verified one means

{wrap("The theorems about verified certificates that need Mathlib, apart from the checker so "
      "that the checker runs without it.")}

## Main statements

{lst}
-/

{SECTION}

""" + "".join(f"{o}\n" for o in opens if o.split()[1].startswith("Englib")) + "\n" + \
        "\n\n".join(out) + "\n"
    path = path_of(meaning)
    path.parent.mkdir(exist_ok=True)
    path.write_text(content, encoding="utf-8")
    ok, errs = build(meaning)
    if not ok:
        print(f"  Meaning does not compile ({errs[0][2][:80] if errs else '?'})"
              + (", even with the fields restated" if bridged else ""))
        if os.environ.get("LIGHTIFY_KEEP_MEANING") and bridged:   # to finish by hand
            print(f"  kept: the light checker and {meaning}, to finish by hand")
            return True
        path.unlink()
        return False
    # point the checker's docstring to the moved theorems
    src = path_of(cert)
    s = src.read_text(encoding="utf-8")
    a = s.index("/-!")
    b = s.index("-/", a)
    doc = s[a:b]
    for n in names:
        doc = re.sub(r"^(\* `Cert\." + re.escape(n) + r"`)", rf"\1 (in `{meaning}`)", doc,
                     flags=re.M)
    lines = []
    for line in doc.split("\n"):
        if len(line) > 100 and line.startswith("* "):
            lines += textwrap.wrap(line, 100, subsequent_indent="  ", break_on_hyphens=False,
                                   break_long_words=False)
        else:
            lines.append(line)
    src.write_text(s[:a] + "\n".join(lines) + s[b:], encoding="utf-8")
    return True


def merge_defs(mod: str) -> tuple[str, str] | None:
    """Put `mod.Defs` back into `mod`, for a new split (`--resplit`): its definitions go first,
    its copies `xQ` and the model's theorems `xQ_eq` are dropped (the split makes them again), but
    not those whose theorem says "written by hand".
    Returns the two original texts, or `None` when there is no `Defs`."""
    src, dpath = path_of(mod), path_of(mod + ".Defs")
    if not dpath.exists():
        return None
    model, defs = src.read_text(encoding="utf-8"), dpath.read_text(encoding="utf-8")
    mheader, mbody = split_header(model)
    dheader, dbody = split_header(defs)
    made = [c for c in chunks_of(mbody) if re.match(r"^theorem [\w.']+Q_eq\b", first_code(c) or "")
            and "written by hand" not in "\n".join(c)]
    copies = {re.match(r"^theorem ([\w.']+)Q_eq", first_code(c)).group(1).split(".")[-1]
              for c in made}
    mchunks = [c for c in chunks_of(mbody) if c not in made]
    hand = {re.match(r"^theorem ([\w.']+)Q_eq", first_code(c)).group(1).split(".")[-1]
            for c in chunks_of(mbody) if c not in made and
            re.match(r"^theorem [\w.']+Q_eq\b", first_code(c) or "")}
    for c in mchunks:   # a copy `xQ` without its theorem goes too, when the model defines `x`
        m = NAME.match(first_code(c) or "")
        if m and m.group(1).split(".")[-1] not in hand:
            copies.add(m.group(1).split(".")[-1])

    def is_copy(c: list[str]) -> bool:
        m = NAME.match(first_code(c) or "")
        short = m.group(1).split(".")[-1] if m else ""
        return short.endswith("Q") and short[:-1] in copies

    def orphan(c: list[str]) -> bool:   # `set_option … in` left alone by an older split
        code = [x for x in c if x.strip()]
        return bool(code) and all(x.startswith("set_option ") and x.rstrip().endswith(" in")
                                  for x in code)

    mchunks = [c for c in mchunks if not is_copy(c) and not orphan(c)]
    dchunks = []
    for c in chunks_of(dbody):
        if is_copy(c) or orphan(c):
            continue
        if c and c[0].startswith("universe "):   # the split declares it again where needed
            continue
        dchunks.append(c)
    have = set(re.findall(r"^public import ([\w.]+)$", mheader, re.M))
    extra = [i for i in re.findall(r"^public import ([\w.]+)$", dheader, re.M)
             if i not in have and i.removesuffix(".Defs") not in have]
    mheader = mheader.replace(f"public import {mod}.Defs\n",
                              "".join(f"public import {i}\n" for i in extra), 1)
    body = "\n".join("\n".join(c) for c in dchunks) + "\n" + "\n".join("\n".join(c)
                                                                    for c in mchunks)
    src.write_text(mheader + SECTION + body, encoding="utf-8")
    dpath.unlink()
    return model, defs


def main() -> int:
    done: dict[str, bool] = {}
    bad = 0
    if sys.argv[1:2] == ["--resplit"]:   # split again models that are split already
        for mod in sys.argv[2:]:
            old = merge_defs(mod)
            if split_model(mod, done):
                print(f"{mod}: split again")
            elif old:
                path_of(mod).write_text(old[0], encoding="utf-8")
                path_of(mod + ".Defs").write_text(old[1], encoding="utf-8")
                print(f"{mod}: not split again; restored")
        return 0
    if sys.argv[1:2] == ["--model"]:   # split models (Core ones too) without a checker
        for mod in sys.argv[2:]:
            print(f"{mod}: {'split' if split_model(mod, done) else 'not split'}")
        return 0
    for cert in sys.argv[1:]:
        try:
            if not lightify(cert, done):
                bad += 1
        except ValueError as e:
            print(f"{cert}: {e}")
            bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
