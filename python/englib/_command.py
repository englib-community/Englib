"""The command ``englib``: the stored proofs of a project.

    englib prove  [PATH ...]    prove what has no proof, or an old one, and store it
    englib check  [PATH ...]    let the checker verify the stored proofs again; prove nothing
    englib status [PATH ...]    say which stored proofs are up to date; the checker does not run

PATH is a Python file or a folder (default: the current one). Every file with ``englib.proved`` in
it is imported, as ``python -c "import ..."`` would do, and each of its functions with a claim is
looked at.

Exit status: 0 when every claim is proved and up to date; 1 when a proof is missing or old, or a
claim is false or not proved; 2 when this could not be decided: a file cannot be imported, a
function cannot be read, there is no checker, or there is no claim at all.
"""

from __future__ import annotations

import argparse
import importlib
import importlib.util
import json
import os
import sys
from collections.abc import Iterator
from pathlib import Path

from . import _results
from ._results import Disproved, EnglibError, NotProven, StaleProof

#: Folders that hold no code of the project.
SKIP = {"__pycache__", "node_modules", "site-packages", "build", "dist", "venv"}


def has_claims(file: Path) -> bool:
    """Whether a Python file may use ``englib.proved``: a quick look at its text."""
    try:
        text = file.read_bytes()
    except OSError:
        return False
    return b"englib" in text and b"proved(" in text


def python_files(paths: list[Path]) -> Iterator[Path]:
    """The Python files with claims in the given files and folders."""
    for p in paths:
        if p.is_file():
            yield p
            continue
        for folder, inner, files in os.walk(p):
            inner[:] = sorted(d for d in inner if d not in SKIP and not d.startswith(".") and
                              not (Path(folder) / d / "pyvenv.cfg").exists())
            for f in sorted(files):
                if f.endswith(".py") and has_claims(Path(folder) / f):
                    yield Path(folder) / f


def load(file: Path):
    """Import a file under the name that a program would import it by, which names its proofs."""
    file = file.resolve()
    root, parts = file.parent, [file.stem]
    while (root / "__init__.py").exists():
        parts.insert(0, root.name)
        root = root.parent
    if parts[-1] == "__init__" and len(parts) > 1:
        parts.pop()
    name = ".".join(parts)
    there = sys.modules.get(name)
    if there is not None:
        if getattr(there, "__file__", None) and Path(there.__file__).resolve() == file:
            return there
        if len(parts) == 1:                 # another file of the same name, in another folder
            del sys.modules[name]
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    if len(parts) > 1:
        return importlib.import_module(name)
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    try:
        spec.loader.exec_module(module)
    except BaseException:
        sys.modules.pop(name, None)
        raise
    return module


def guards_of(file: Path) -> list:
    """The functions with a claim in a file that was imported, in their order."""
    file = str(file.resolve())
    found = [g for ref, _ in list(_results.guards) if (g := ref()) is not None and
             g._owner is None and os.path.realpath(g.where[0]) == file]
    return sorted(found, key=lambda g: g.where[1])


def _line(word: str, name: str, more: str = "") -> None:
    print(f"{word:12}{name}{': ' + more if more else ''}", flush=True)


def _one(g, action: str) -> tuple[str, int]:
    """Look at one claim: a word for the summary, and the exit status."""
    if g._method:
        _line("SKIPPED", g.name, "a method, which is proved when it is used on an object")
        return "skipped", 0
    if g._path is None and action != "prove":
        _line("SKIPPED", g.name, "its proof is not stored (store=False)")
        return "skipped", 0
    try:
        proof = g.prove(mode={"prove": "auto", "check": "check", "status": "stored"}[action])
    except StaleProof as e:
        word = "OUT OF DATE" if g._path.exists() else "MISSING"
        _line(word, g.name, str(e))
        return word.lower(), 1
    except Disproved as e:
        _line("FALSE", str(e))
        return "false", 1
    except NotProven as e:
        _line("NOT PROVED", str(e))
        return "not proved", 1
    except (EnglibError, ImportError, TypeError, ValueError, AttributeError, ArithmeticError,
            LookupError, OSError) as e:
        _line("UNDECIDED", g.name, f"{type(e).__name__}: {e}")
        return "undecided", 2
    if action == "status":
        _line("UP TO DATE", g.name)
        return "up to date", 0
    _line("PROVED", proof.what, proof.how)
    return "proved", 0


def _left_over(guards) -> list[Path]:
    """Stored proofs beside those of ``guards`` that belong to none of them."""
    used = {g._path for g in guards if g._path is not None}
    methods = tuple(f"{g._path.stem}-" for g in guards if g._method and g._path is not None)
    out = []
    for folder in sorted({p.parent for p in used if p.parent.is_dir()}):
        for f in sorted(folder.glob("*.json")):
            if f in used or f.name.endswith(".cert.json") or f.name.startswith(methods or "\0"):
                continue
            try:
                if "englibProof" in json.loads(f.read_bytes()):
                    out.append(f)
            except (OSError, ValueError, TypeError):
                pass
    return out


def main(argv: list[str] | None = None) -> int:
    """Run the command; give the exit status."""
    doc = __doc__.partition("\n")[0]
    ap = argparse.ArgumentParser(prog="englib", description=doc,
                                 epilog=__doc__.partition("\n\n")[2],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("action", choices=("prove", "check", "status"))
    ap.add_argument("path", nargs="*", type=Path, default=[Path(".")])
    ap.add_argument("-q", "--quiet", action="store_true", help="do not list what the proofs assume")
    args = ap.parse_args(argv)
    counts: dict = {}
    status, guards, folders = 0, [], [p.resolve() for p in args.path if p.is_dir()]
    for p in args.path:
        if not p.exists():
            print(f"englib: there is no {p}", file=sys.stderr)
            return 2
    for file in dict.fromkeys(f.resolve() for f in python_files(args.path)):
        try:
            load(file)
        except (Exception, SystemExit) as e:
            _line("UNDECIDED", str(file), f"it cannot be imported: {type(e).__name__}: {e}")
            counts["undecided"] = counts.get("undecided", 0) + 1
            status = 2
            continue
        for g in guards_of(file):
            word, code = _one(g, args.action)
            guards.append(g)
            counts[word], status = counts.get(word, 0) + 1, max(status, code)
    if not counts:
        print("englib: no function with englib.proved was found", file=sys.stderr)
        return 2
    if folders:
        for f in _left_over(guards):
            _line("LEFT OVER", str(f), "no function that was looked at uses it")
    if args.action != "status" and not args.quiet:
        assumed = _results.report().assumed
        if assumed:
            print("Assumed, to check by other means:\n" + "\n".join(f"  - {a}" for a in assumed))
    print(", ".join(f"{n} {w}" for w, n in counts.items()))
    if set(counts) == {"skipped"}:
        print("englib: every claim was skipped, so nothing was decided", file=sys.stderr)
        return 2
    return status


if __name__ == "__main__":
    sys.exit(main())
