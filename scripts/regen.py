#!/usr/bin/env python3
"""Regenerate every generated file, in the right order. Run it after adding or changing a module,
a certificate kind, a schema or an example, and after a merge conflict in a generated file
(never resolve those by hand).

    python3 scripts/regen.py           # rewrite them
    python3 scripts/regen.py --check   # fail if one is out of date (what CI checks)

Generated: Englib.lean and Englib/Cert/Registry.lean (mk_all.py), docs/classification.md
(classification.py), docs/validation.md and Englib/Cert/Range/Required.lean
(validation.py), schemas/englib-certificate.schema.json and Englib/Cert/Fields.lean (schemas.py), python/englib_cert/__init__.py (py_exports.py), the table of kinds in
docs/certificate-format.md (kinds_index.py), the tables of docs/fields/ (field_tables.py),
docs/examples-by-problem.md (examples_index.py), llms.txt (gen_llms_txt.py).
"""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STEPS = ["mk_all.py", "classification.py", "validation.py", "schemas.py", "py_exports.py", "kinds_index.py",
         "field_tables.py", "examples_index.py", "gen_llms_txt.py"]


def main() -> int:
    flag = ["--check"] if "--check" in sys.argv else []
    failed = [s for s in STEPS
              if subprocess.run([sys.executable, str(ROOT / "scripts" / s), *flag]).returncode]
    if failed:
        print(f"regen: failed: {', '.join(failed)}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
