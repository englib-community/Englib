#!/usr/bin/env python3
"""Start a new certificate kind as a copy of an existing one.

    python3 scripts/new_kind.py OLD-KIND NEW-KIND Field.Module

writes, under new names, only new files:

* `Englib/Cert/<Field>/<Module>.lean`: the checker module of OLD-KIND, its declarations renamed
  (names with OLD-KIND's stem take NEW-KIND's stem, the others get it as a prefix), with one
  entry in `kinds`, for NEW-KIND;
* `schemas/<new-kind>.schema.json`, `docs/kinds/<new-kind>.md`;
* `python/englib_cert/<new_kind>.py`: OLD-KIND's producer and the private helpers it calls;
* `examples/certificates/{valid,invalid}_<new_kind>*.json`: OLD-KIND's examples.

Then edit them (the model, the claim, the fields, the docstrings), run `python3 scripts/regen.py`
and build. Nothing shared is edited, so teams can start kinds at the same time. The copy compiles
and passes as it is, but it still says what OLD-KIND says: every docstring and the page must be
rewritten before review.
"""

from __future__ import annotations

import ast
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "Englib" / "Cert"
PKG = ROOT / "python" / "englib_cert"
KIND_RE = re.compile(r"^[a-z][a-z0-9-]*$")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                  r"(?:def|theorem|lemma|structure|abbrev|inductive|instance|class)\s+"
                  r"([A-Za-z_][\w']*)", re.M)


def camel(kind: str) -> str:
    """`wet-steam` -> `WetSteam`."""
    return "".join(p.capitalize() for p in kind.split("-"))


def lower(kind: str) -> str:
    """`wet-steam` -> `wetSteam`."""
    c = camel(kind)
    return c[:1].lower() + c[1:]


def snake(kind: str) -> str:
    """`wet-steam` -> `wet_steam`."""
    return kind.replace("-", "_")


def fail(msg: str) -> None:
    """Stop with a message."""
    print(f"new_kind: {msg}", file=sys.stderr)
    sys.exit(1)


def find_checker(kind: str) -> Path:
    """The checker module whose `kinds` list has `kind`."""
    for f in sorted(CERT.rglob("*.lean")):
        if f'kind := "{kind}"' in f.read_text(encoding="utf-8"):
            return f
    fail(f'no checker module lists the kind "{kind}" (built-in kinds cannot be copied)')
    raise AssertionError


def rename(name: str, old: str, new: str) -> str:
    """A declaration's new name: the old stem replaced, or the new stem as a prefix."""
    for a, b in ((camel(old), camel(new)), (lower(old), lower(new))):
        if a in name:
            return name.replace(a, b)
    if name[:1].isupper():
        return camel(new) + name
    return lower(new) + name[:1].upper() + name[1:]


def one_entry(src: str, kind: str) -> str:
    """Keep only the entry of `kind` in the `kinds` list."""
    head = re.search(r"def kinds : List KindEntry := \[", src)
    start = src.find(f'{{ kind := "{kind}"', head.end())
    depth, i = 0, start
    while True:
        if src[i] == "{":
            depth += 1
        elif src[i] == "}":
            depth -= 1
            if depth == 0:
                break
        i += 1
    close = i + 1
    while src[close] in " \n,":
        close += 1
    depth, j = 1, head.end()          # the closing bracket of the list
    while depth:
        depth += {"[": 1, "]": -1}.get(src[j], 0)
        j += 1
    return src[:head.end()] + "\n  " + src[start:i + 1] + "]" + src[j:]


def lean(old: str, new: str, module: str) -> tuple[Path, list[str]]:
    """Write the checker module; also return warnings."""
    src_path = find_checker(old)
    src = one_entry(src_path.read_text(encoding="utf-8"), old)
    names = sorted(set(DECL.findall(src)) - {"kinds"}, key=len, reverse=True)
    for n in names:
        src = re.sub(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", rename(n, old, new), src)
    src = src.replace(f'"{old}"', f'"{new}"').replace(f'\\"{old}\\"', f'\\"{new}\\"')
    old_mod = ".".join(src_path.relative_to(CERT).with_suffix("").parts)
    src = re.sub(r"Englib\.Cert\.Kinds\.\w+", "Englib.Cert.Kinds." + module.replace(".", ""), src)
    dst = CERT.joinpath(*module.split(".")).with_suffix(".lean")
    warnings = []
    field = module.split(".")[0]
    for imp in re.findall(r"^(?:public\s+)?import\s+Englib\.Cert\.([\w.]+)", src, re.M):
        if imp != "Basic" and imp.split(".")[0] != field:
            warnings.append(f"{dst.relative_to(ROOT)} imports Englib.Cert.{imp}: a checker "
                            "imports only checkers of its own field; move what it needs")
    if not ROOT.joinpath("Englib", *module.split(".")[:-1]).is_dir():
        warnings.append(f"Englib/{'/'.join(module.split('.')[:-1])}/ does not exist: Cert/ "
                        "mirrors the model tree, so put the model there first")
    print(f"  {dst.relative_to(ROOT)}  (from Cert.{old_mod})")
    return dst, [src] + warnings


def schema(old: str, new: str) -> tuple[Path, str]:
    """The schema, with the kind's constant changed."""
    s = json.loads((ROOT / "schemas" / f"{old}.schema.json").read_text(encoding="utf-8"))
    text = json.dumps(s, indent=2, ensure_ascii=False) + "\n"
    text = re.sub(r'("const":\s*)"' + re.escape(old) + '"', r'\1"' + new + '"', text)
    text = text.replace(f"{old}.schema.json", f"{new}.schema.json")
    return ROOT / "schemas" / f"{new}.schema.json", text


def page(old: str, new: str) -> tuple[Path, str]:
    """The kind's page: the old page with its row for `old` only, names changed."""
    for f in sorted((ROOT / "docs" / "kinds").glob("*.md")):
        lines = f.read_text(encoding="utf-8").splitlines()
        if any(line.startswith(f'| `"{old}"` |') for line in lines):
            break
    else:
        fail(f'no page in docs/kinds/ has a row for "{old}"')
    out = [ln for ln in lines if not (ln.startswith('| `"') and not
                                       ln.startswith(f'| `"{old}"` |'))]
    text = "\n".join(out) + "\n"
    text = text.replace(f'| `"{old}"` |', f'| `"{new}"` |')
    text = re.sub(r"`" + re.escape(old) + r"` certificate", f"`{new}` certificate", text)
    text = text.replace(f"{old}.schema.json", f"{new}.schema.json")
    return ROOT / "docs" / "kinds" / f"{new}.md", text


def python(old: str, new: str) -> tuple[Path, str]:
    """The producer of `old` and the private helpers it calls, as a new module."""
    sys.path.insert(0, str(ROOT / "scripts"))
    import py_exports  # noqa: E402  (one of the generators of regen.py)
    _, producers, _ = py_exports.scan()
    funcs = sorted(producers.get(old, ()), key=lambda f: (f != f"{snake(old)}_certificate", f))
    if not funcs:
        fail(f'no Python producer names "{old}"')
    for m in sorted(PKG.glob("*.py")):
        tree = ast.parse(m.read_text(encoding="utf-8"))
        defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
        if funcs[0] in defs and m.stem != "__init__":
            break
    src = m.read_text(encoding="utf-8")
    keep, todo = [], [funcs[0]]
    while todo:
        f = todo.pop()
        if f in keep:
            continue
        keep.append(f)
        todo += [x.func.id for x in ast.walk(defs[f]) if isinstance(x, ast.Call)
                 and isinstance(x.func, ast.Name) and x.func.id in defs
                 and x.func.id.startswith("_")]
    body = [ast.get_source_segment(src, defs[f]) for f in reversed(keep)]
    used = {x.id for f in keep for x in ast.walk(defs[f]) if isinstance(x, ast.Name)}
    top = {n.name for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
    top |= {t.id for n in tree.body if isinstance(n, ast.Assign) for t in n.targets
            if isinstance(t, ast.Name)}
    imports = []
    for n in tree.body:
        if isinstance(n, ast.ImportFrom):
            got = [a.name for a in n.names if (a.asname or a.name) in used]
            if got:
                imports.append(f"from {'.' * n.level}{n.module or ''} import {', '.join(got)}")
        elif isinstance(n, ast.Import):
            if any((a.asname or a.name) in used for a in n.names):
                imports.append(ast.get_source_segment(src, n))
    own = sorted((used & top) - set(keep))
    if own:
        imports.append(f"from .{m.stem} import {', '.join(own)}")
    newf = funcs[0].replace(snake(old), snake(new))
    if newf == funcs[0]:
        newf = f"{snake(new)}_{funcs[0]}"
    text = "\n\n\n".join(body)
    text = re.sub(r"\b" + re.escape(funcs[0]) + r"\b", newf, text)
    text = re.sub(r'(["\']kind["\']\s*:\s*)"' + re.escape(old) + '"', r'\1"' + new + '"', text)
    text = text.replace(f"``{old}``", f"``{new}``")
    head = (f'"""Producer of ``{new}`` certificates (started from ``{old}``)."""\n\n'
            "from __future__ import annotations\n\n" + "\n".join(imports) +
            f'\n\n__all__ = ["{newf}"]\n\n\n')
    print(f"  python/englib_cert/{snake(new)}.py  (from {m.stem}.{funcs[0]})")
    return PKG / f"{snake(new)}.py", head + text + "\n"


def examples(old: str, new: str) -> list[tuple[Path, str]]:
    """The example certificates of `old`, with the kind changed."""
    out = []
    for f in sorted((ROOT / "examples" / "certificates").glob("*.json")):
        try:
            c = json.loads(f.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, UnicodeDecodeError):
            continue
        if not isinstance(c, dict) or c.get("kind") != old:
            continue
        pre, rest = f.stem.split("_", 1)
        rest = rest.replace(snake(old), snake(new), 1)
        if snake(new) not in rest:
            rest = f"{snake(new)}_{rest}"
        c["kind"] = new
        out.append((f.with_name(f"{pre}_{rest}.json"), json.dumps(c, indent=2) + "\n"))
    if not any(p.name.startswith("valid_") for p, _ in out):
        fail(f'no valid example certificate of "{old}" in examples/certificates/')
    return out


def main() -> int:
    if len(sys.argv) != 4:
        print(__doc__.strip())
        return 2
    old, new, module = sys.argv[1:]
    if not KIND_RE.match(new):
        fail(f'"{new}": a kind is lower case letters, digits and hyphens')
    if not re.match(r"^[A-Z]\w*(\.[A-Z]\w*)+$", module):
        fail(f'"{module}": give the checker module as Field.Module, for example '
             "Mechanical.Gears.Mesh")
    if (ROOT / "schemas" / f"{new}.schema.json").exists():
        fail(f'the kind "{new}" exists already')
    print(f"new_kind: {new} from {old}")
    dst, (lean_src, *warnings) = lean(old, new, module)
    files = [(dst, lean_src), schema(old, new), page(old, new), python(old, new)]
    files += examples(old, new)
    for p, _ in files:
        if p.exists():
            fail(f"{p.relative_to(ROOT)} exists already")
    for p, text in files:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
    for p, _ in files[1:]:
        if p.suffix == ".json" and "examples" in p.parts:
            print(f"  {p.relative_to(ROOT)}")
    print("  schemas/" + f"{new}.schema.json, docs/kinds/{new}.md")
    for w in warnings:
        print(f"warning: {w}")
    print("Next: edit these files (model, claim, fields, docstrings, page), then run "
          "python3 scripts/regen.py and build.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
