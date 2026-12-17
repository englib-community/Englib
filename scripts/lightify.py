#!/usr/bin/env python3
"""Make checker modules light (docs/organization.md, "Light checkers"), as far as it goes alone.

    python3 scripts/lightify.py Englib.Cert.Field.Checker ...   # one or more checker modules
    python3 scripts/lightify.py --model Englib.Core.Interval ...  # split models only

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
ERR = re.compile(r"^error: (?P<file>[^:\s]+\.lean):(?P<line>\d+):\d+: (?P<msg>.*)$", re.M)
#: Messages that are about an `open` of a namespace Lean does not know (a Mathlib one).
UNKNOWN_NS = re.compile(r"unknown namespace")
MAX_ROUNDS = 100


def path_of(mod: str) -> Path:
    return ROOT.joinpath(*mod.split(".")).with_suffix(".lean")


def build(mod: str) -> tuple[bool, list[tuple[str, int, str]]]:
    """`lake build mod`: whether it succeeded, and its errors (file, line, message)."""
    r = subprocess.run(["lake", "build", mod], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    errs = [(m["file"], int(m["line"]), m["msg"]) for m in ERR.finditer(out)]
    return r.returncode == 0, errs


def wrap(text: str) -> str:
    return "\n".join(textwrap.wrap(text, 100, break_on_hyphens=False, break_long_words=False))


def chunks_of(body: str) -> list[list[str]]:
    """Top-level chunks: separated by blank lines outside comments; structural lines alone."""
    chunks, cur, depth = [], [], 0
    for line in body.split("\n"):
        if depth == 0 and line.startswith(("omit ", "include ")) and line.rstrip().endswith(" in"):
            if cur:
                chunks.append(cur)
            cur = [line]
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
        return line
    return None


def kind_of(chunk: list[str]) -> str:
    """`blank`, `struct` (namespace, open, ...), `theorem` or `def`."""
    first = first_code(chunk)
    if (first is not None and first.startswith(("omit ", "include "))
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
    return "\n".join(out_lines) + "\n", owner


GENERIC_VAR = re.compile(r"^variable\s*\{(\w+)\s*:\s*Type[^}]*\}.*\[(Field|LinearOrderedField|"
                         r"CommRing|Ring|Semiring|LinearOrder|IsStrictOrderedRing)\b")
NAME = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:def|abbrev)\s+([\w.']+)")


def generic_defs(chunks: list[list[str]], kinds: list[str],
                 floors_copy: bool = False) -> dict[int, tuple[str, str, int]]:
    """The definitions stated over a type `K` with Mathlib classes (`variable {K : Type}
    [Field K] ...`): chunk index -> (name, the type variable, its number of instances)."""
    out: dict[int, tuple[str, str]] = {}
    # per namespace or section: the generic variable, if any
    scopes: list[tuple[str, int] | None] = []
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
        elif kinds[i] == "def":
            var = next((v for v in reversed(scopes) if v), None)
            first = first_code(c) or ""
            m = NAME.match(first)
            code = "\n".join(code_map(c, lambda x: x, lambda x: ""))
            own = re.search(r"\[(?:Field|CommRing|Ring|Semiring|LinearOrder) (\w+)\]", code)
            if own and not (var and var[0] == own.group(1)):
                var = (own.group(1), 0)
            inst = re.match(r"^(?:@\[[^\]]*\]\s*)?instance\b", first)
            if var and (m or inst) and re.search(rf"(?<![\w.]){re.escape(var[0])}(?![\w'])",
                                                 code):
                out[i] = (m.group(1) if m else "", *var)
            elif m and (SUM.search(code) or re.search(r"\|[^|\n]+\|", code) or
                        re.search(r"\.factorial\b|\bround \(", code) or
                        (floors_copy and re.search(r"[⌊⌈]", code))):
                out[i] = (m.group(1), "", 0)   # over `ℚ`, but needs a translated copy
    # a definition that uses a copied one is copied too, or the model would see the copy
    changed = True
    while changed:
        changed = False
        copied = [n.split(".")[-1] for n, _, _ in out.values() if n]
        for i, c in enumerate(chunks):
            if i in out or kinds[i] != "def":
                continue
            first = first_code(c) or ""
            m = NAME.match(first)
            inst = re.match(r"^(?:@\[[^\]]*\]\s*)?instance\b", first)
            code = "\n".join(code_map(c, lambda x: x, lambda x: ""))
            used = code if inst else code.split(":=", 1)[-1]
            if (m or inst) and any(re.search(rf"(?<![\w']){re.escape(n)}(?![\w'])", used)
                                   for n in copied):
                out[i] = (m.group(1) if m else "", "", 0)
                changed = True
    return out


SUM = re.compile(r"([∑∏]) (\w+)(?: : Fin \w+| ∈ (?:Finset\.)?range (\w+|\([^()]*\)))?, ")


def sums_to_lists(text: str) -> str:
    """`∑ i, e` (over `Fin n`) as `(List.ofFn fun i => e).sum` (`∏`: `.prod`), which core Lean
    computes; `e`
    runs to the first unmatched closing bracket or the end of the line."""
    while (m := SUM.search(text)):
        depth, j = 0, m.end()
        while j < len(text) and text[j] != "\n":
            c = text[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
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
    if not m or ":=" not in text[m.end():]:
        return None
    head = text[m.end():text.index(":=", m.end())]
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


def rename(line: str, renames: dict[str, str]) -> str:
    """Rename the definitions `renames` names (not fields: not after a `.` of a value)."""
    for old, new in renames.items():
        line = re.sub(rf"(?<![\w.']){re.escape(old)}(?![\w'])", new, line)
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
    generic = generic_defs(chunks, kinds, floors_copy)
    in_defs = {i for i, k in enumerate(kinds) if k == "def"}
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
    defs_chunks = []
    for i, c in enumerate(chunks):
        if i in generic:
            kvar = generic[i][1]
            if kvar:
                c = [re.sub(rf"(?<![\w.]){re.escape(kvar)}(?![\w])", "Rat", x) for x in c]
            c = [re.sub(r"\s*\[[A-Z]\w* Rat\]", "", x) for x in c]
            c = sums_to_lists("\n".join(c)).split("\n")
            c = code_map(c, brackets_to_core, lambda x: x)
        c = code_map(c, lambda x: rename(to_rat(x), renames).replace("Type*", "Type u"), to_rat)
        if i not in generic:
            c = code_map(c, floors_to_core, lambda x: x)
        if i in generic:
            c = note_q(c, generic[i][0]) if generic[i][0] else c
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
        kinds[0:0] = ["struct", "blank"]
        generic = {i + 2: g for i, g in generic.items()}
        in_defs = {i + 2 for i in in_defs}
    for _ in range(MAX_ROUNDS):
        text, owner = render(defs_header, defs_chunks,
                             lambda i: (i in in_defs) or (kinds[i] in ("struct", "blank")
                                                          and i not in struct_off))
        dpath.write_text(text, encoding="utf-8")
        ok, errs = build(defs_mod)
        if ok:
            break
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
            elif kinds[i] == "struct" and not chunks[i][0].startswith(("namespace", "end ",
                                                                         "section")):
                struct_off.add(i)
                moved = True
        if not moved:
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
    has_sums = any(SUM.search("\n".join(chunks[i])) for i, _ in moved_generic)
    if any(re.search(r"\|[^|\n]+\|", "\n".join(chunks[i])) for i, _ in moved_generic):
        model_header = model_header.replace(
            f"public import {defs_mod}\n",
            f"public import {defs_mod}\npublic import Englib.Core.Elementary.RatAbs\n", 1)
    for needs, imp in (("factorial", "Englib.Core.Elementary.Factorial"),
                       ("round (", "Englib.Core.Elementary.Round")):
        if any(needs in "\n".join(chunks[i]) for i, _ in moved_generic):
            model_header = model_header.replace(
                f"public import {defs_mod}\n",
                f"public import {defs_mod}\npublic import {imp}\n", 1)
    if has_sums:
        model_header = model_header.replace(
            f"public import {defs_mod}\n",
            f"public import {defs_mod}\npublic import Mathlib.Algebra.BigOperators.Fin\n", 1)
    names = [n for _, (n, _, _) in moved_generic]
    variant: dict[int, int] = {}
    while True:
        text, owner = model_text(model_header, chunks, in_defs, generic, moved_generic, names,
                                 variant)
        src.write_text(text, encoding="utf-8")
        ok, errs = build(mod)
        if ok:
            break
        bumped = False
        for f, ln, _ in errs:
            i = owner.get(ln)
            if Path(f) == src.relative_to(ROOT) and i in variant and variant[i] < 2:
                variant[i] += 1
                bumped = True
        if not bumped:
            src.write_text(original, encoding="utf-8")
            dpath.unlink()
            first = errs[0][2][:80] if errs else "?"
            print(f"  {mod}: the model does not compile after the split ({first}); restored")
            if not floors_copy:
                return split_model(mod, done, True)
            return False
    print(f"  {mod}: split, {len(in_defs)} definitions in Defs")
    done[mod] = heavy_reason(defs_mod) is None
    return done[mod]


def model_text(model_header, chunks, in_defs, generic, moved_generic, names, variant):
    """The model after the split: each translated definition followed by `xQ_eq`, proved by the
    proof `variant[i]` (0: `rfl` or `simp only`, 1: `simp only`, 2: `simp only` then `rfl`)."""
    model_chunks = [list(c) for c in chunks]
    for i, (name, kvar, _) in moved_generic:
        sig = signature(chunks[i], name)
        model_chunks[i] = c = list(chunks[i])
        short = name.split(".")[-1]
        if sig is None:
            continue
        binders, args = sig
        if kvar:
            binders = re.sub(rf"(?<![\w.]){re.escape(kvar)}(?![\w])", "ℚ", binders)
        binders = re.sub(r"\s*\[[A-Z]\w* ℚ\]", "", binders)
        body = "\n".join(chunks[i])
        used = [n for n in names if n != name and re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])",
                                                           body.split(":=", 1)[-1])]
        rw = [f"{name}Q", name] + [f"{n}Q_eq" for n in used]
        for op in ("sum", "prod"):
            if re.search("∑" if op == "sum" else "∏", body) and SUM.search(body):
                rw.append(f"Fin.{op}_ofFn")
                if re.search(r"[∑∏] \w+ ∈ (?:Finset\.)?range", body):
                    rw.append(f"Finset.{op}_range")
        if re.search(r"\|[^|\n]+\|", body):
            rw.append("Rat.abs_eq_abs")
        if re.search(r"\.factorial\b", body):
            rw.append("Englib.fact_eq")
        if re.search(r"\bround \(", body):
            rw.append("Englib.roundQ_eq")
        variant.setdefault(i, 0)
        simp = f"by simp only [{', '.join(rw)}]"
        proof = [("rfl" if len(rw) == 2 else simp), simp, simp + "; rfl"][variant[i]]
        app = f"{name}Q{args} = {name}{args}"
        c += ["", f"/-- The checker's `{short}Q` (over `ℚ`, in `Defs`) is `{short}`. -/",
              f"theorem {name}Q_eq{binders} :",
              *([f"    {app} := {proof}"] if len(f"    {app} := {proof}") <= 100
                else [f"    {app} :=", f"  {proof}"])]
    return render(model_header, model_chunks,
                  lambda i: i not in in_defs or i in generic)  # generic: kept, with a copy


def q_renames(model: str) -> dict[str, str]:
    """The checker-side renames a split model asks for: each `theorem N.xQ_eq` of the model
    (in namespace `S`) renames `S.N.x` to `S.N.xQ`, and its shorter forms."""
    text = path_of(model).read_text(encoding="utf-8")
    out: dict[str, str] = {}
    stack: list[str] = []
    for line in text.split("\n"):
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


def checker_rename(line: str, renames: dict[str, str], opened: set[str],
                   structs: set[str]) -> str:
    """Rename, in a checker, the uses of definitions that `Defs` gives over `Rat` as `xQ`: any
    qualified form `A.B.x` that ends a full name `…A.B.x`, and `x` alone if its namespace is
    opened."""
    for full, new in renames.items():
        parts = full.split(".")
        for k in range(len(parts) - 1, 0, -1):
            tail = ".".join(parts[-k - 1:]) if k < len(parts) else full
            line = re.sub(rf"(?<![\w.']){re.escape(tail)}(?![\w'])", tail + "Q", line)
        if parts[-2] in structs:   # `v.x` for a value `v` of the model's structure `parts[-2]`
            line = re.sub(rf"(?<=[\w)'])\.{re.escape(parts[-1])}(?![\w'])",
                          "." + parts[-1] + "Q", line)
        if ".".join(parts[:-1]) in opened or parts[-2] in opened:
            line = re.sub(rf"(?<![\w.']){re.escape(parts[-1])}(?![\w'])", parts[-1] + "Q", line)
    return line


def lightify(cert: str, done: dict[str, bool]) -> bool:
    if heavy_reason(cert) is None:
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
    chunks = [code_map(c, lambda x: brackets_to_core(
                  checker_rename(to_rat(x), renames, opened, structs)), to_rat)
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
        ok, errs = build(cert)
        if ok:
            break
        mine = [(ln, msg) for f, ln, msg in errs if Path(f) == src.relative_to(ROOT)]
        if not mine:
            src.write_text(original, encoding="utf-8")
            print(f"  not light: a module it imports fails ({errs[0][2][:80] if errs else '?'})")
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
    imports = [cert] + models + ext
    lst = "\n".join(f"* `Cert.{n}`." for n in names)
    body_parts = []
    # theorems in their namespace: reopen the namespace each moved theorem was in
    stack: list[str] = []
    for i, c in enumerate(chunks):
        line = c[0] if c else ""
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
            stack.pop()
        if i in moved:
            text = "\n".join(c)
            body_parts.append((".".join(stack), bridge(text, bridged) if bridged else text))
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
        path.unlink()
        print(f"  Meaning does not compile ({errs[0][2][:80] if errs else '?'})"
              + (", even with the fields restated" if bridged else ""))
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


def main() -> int:
    done: dict[str, bool] = {}
    bad = 0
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
