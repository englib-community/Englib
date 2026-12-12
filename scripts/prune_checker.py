#!/usr/bin/env python3
"""Delete what the command-line checker does not need, for its container image (Dockerfile).

    python3 scripts/prune_checker.py MODULES.txt TOOLCHAIN_DIR

MODULES.txt is the output of scripts/CheckerModules.lean: the modules the checker loads. In the
toolchain and in every built package of this checkout (.lake/build and .lake/packages/*), this
keeps the files the Lean interpreter reads for those modules (.olean, .olean.private,
.olean.server, .ir) and deletes the rest: other modules, editor indexes (.ilean), hashes, build
traces, C code, static libraries, the C compiler, sources of the dependencies and every program of
the toolchain but `lean`. The image's test (.github/workflows/image.yml) then checks every example
certificate, so a file deleted by mistake shows up as a failure there.
"""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
#: Extensions of the built files the interpreter reads.
KEEP_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
#: The only program of the toolchain the checker runs.
KEEP_PROGRAMS = {"lean"}


def module_of(lib: Path, f: Path) -> tuple[str, str]:
    """The module a built file belongs to, and the file's extension (from the first dot)."""
    rel = f.relative_to(lib)
    stem, _, ext = rel.name.partition(".")
    return ".".join(rel.parts[:-1] + (stem,)), "." + ext


def prune_lib(lib: Path, modules: set[str]) -> int:
    """Delete the files of `lib` (a lib/lean folder) that the checker does not read."""
    freed = 0
    for f in sorted(lib.rglob("*")):
        if f.is_file() or f.is_symlink():
            mod, ext = module_of(lib, f)
            if mod in modules and ext in KEEP_SUFFIXES:
                continue
            if f.suffix == ".so":          # the toolchain's shared libraries
                continue
            freed += f.lstat().st_size
            f.unlink()
    for d in sorted((p for p in lib.rglob("*") if p.is_dir()), reverse=True):
        if not any(d.iterdir()):
            d.rmdir()
    return freed


def main() -> int:
    modules = set(Path(sys.argv[1]).read_text().split())
    toolchain = Path(sys.argv[2])
    if "Englib.Cert.Check" not in modules:
        print("prune_checker: the module list does not contain Englib.Cert.Check", file=sys.stderr)
        return 2
    freed = prune_lib(toolchain / "lib" / "lean", modules)
    for p in (toolchain / "bin").iterdir():
        if p.name not in KEEP_PROGRAMS:
            freed += p.lstat().st_size if p.is_file() else 0
            p.unlink() if p.is_file() or p.is_symlink() else shutil.rmtree(p)
    for d in ("src", "include", "share"):
        shutil.rmtree(toolchain / d, ignore_errors=True)
    for p in (toolchain / "lib").iterdir():  # the C compiler's files; Lean's are in lib/lean
        if p.name != "lean":
            p.unlink() if p.is_file() or p.is_symlink() else shutil.rmtree(p)
    packages = [ROOT] + sorted((ROOT / ".lake" / "packages").iterdir())
    for pkg in packages:
        lib = pkg / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            freed += prune_lib(lib, modules)
        for d in ("ir", "bin"):
            shutil.rmtree(pkg / ".lake" / "build" / d, ignore_errors=True)
        if pkg != ROOT:                    # keep only the build of each dependency
            for p in pkg.iterdir():
                if p.name != ".lake":
                    p.unlink() if p.is_file() or p.is_symlink() else shutil.rmtree(p)
    print(f"prune_checker: {len(modules)} modules kept, {freed / 1e9:.2f} GB deleted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
