"""The ANZSRC 2020 field of each Englib module, read from the module itself.

Each model module states its field in its docstring, in a last section:

    ## Field

    ANZSRC 2020 `400705`

so that adding a module never edits a shared list. docs/classification.json keeps only the
classification itself (groups, fields and their names). Used by check_layers.py and
classification.py.
"""

from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "Englib"
FIELD = re.compile(r"^## Field\n\nANZSRC 2020 `(\d{6})`$", re.M)


def module_fields() -> dict[str, str]:
    """Each module (without the `Englib.` prefix) that states a field, and its 6-digit code."""
    out = {}
    for f in sorted(LIB.rglob("*.lean")):
        m = FIELD.search(f.read_text(encoding="utf-8"))
        if m:
            out[".".join(f.relative_to(LIB).with_suffix("").parts)] = m.group(1)
    return dict(sorted(out.items()))
