"""The Englib certificate checker, compiled for this platform.

``path()`` gives the program; ``main()`` runs it with the command line's arguments (the
``englib-check`` command). The program checks certificates against theorems proved in Lean: exit
status 0 when every certificate is verified, 1 when one is rejected, 2 for a usage error.
"""
from __future__ import annotations

import os
import stat
import subprocess
import sys
from pathlib import Path

__all__ = ["path", "main"]


def path() -> Path:
    """The path of the compiled checker in this package.

    Raises ``FileNotFoundError`` when the package was installed without it (a source checkout:
    build the checker with ``lake build englib-check`` instead).
    """
    name = "englib-check.exe" if os.name == "nt" else "englib-check"
    p = Path(__file__).resolve().parent / "bin" / name
    if not p.is_file():
        raise FileNotFoundError(f"no compiled checker at {p}; install a wheel of englib-check "
                                "for your platform")
    if os.name != "nt" and not os.access(p, os.X_OK):
        try:
            p.chmod(p.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        except OSError:
            pass
    return p


def main() -> None:
    """Run the checker with this command line's arguments and exit with its status."""
    exe = str(path())
    if os.name == "nt":
        sys.exit(subprocess.call([exe, *sys.argv[1:]]))
    os.execv(exe, [exe, *sys.argv[1:]])
