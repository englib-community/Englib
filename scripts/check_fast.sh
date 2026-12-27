#!/usr/bin/env bash
# The quick checks of CI, locally, in one command (a few seconds without --lean).
#
#   scripts/check_fast.sh           # generated files, layers, documents, line lengths
#   scripts/check_fast.sh --lean    # also the Lean ones: schema fields against the readers,
#                                   # Lint.lean, and the test files that differ from main
#                                   # (needs `lake build` first)
#
# It does not build Englib: run `nice -n 19 lake build --wfail` for the modules you changed,
# and leave the full build and the examples to CI.
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
fail=0
step() { echo "== $*"; "$@" || fail=1; }
step python3 scripts/regen.py --check
step python3 scripts/check_layers.py
step python3 scripts/check_guide.py
step python3 scripts/check_ml_guide.py
step python3 scripts/check_docs.py
step python3 -m unittest discover -s python/tests
step python3 scripts/check_slides.py
# Lines of at most 100 characters in the Lean files that differ from main.
step python3 - <<'PY'
import subprocess, sys
files = subprocess.run(["git", "diff", "--name-only", "--diff-filter=d", "origin/main", "--",
                        "*.lean"], capture_output=True, text=True).stdout.split()
files += subprocess.run(["git", "ls-files", "--others", "--exclude-standard", "--", "*.lean"],
                        capture_output=True, text=True).stdout.split()
bad = [f"{f}:{i}: {len(l.rstrip(chr(10)))} characters" for f in sorted(set(files))
       for i, l in enumerate(open(f, encoding="utf-8"), 1) if len(l.rstrip("\n")) > 100]
print("\n".join(bad) or f"line lengths: OK ({len(set(files))} changed Lean files)")
sys.exit(1 if bad else 0)
PY
if [ "${1:-}" = "--lean" ]; then
  tmp="$(mktemp)"
  step bash -c "nice -n 19 lake env lean scripts/LitFields.lean > '$tmp' && \
    python3 scripts/schemas.py --check --lean '$tmp'"
  rm -f "$tmp"
  step nice -n 19 lake env lean scripts/Lint.lean
  for t in $( (git diff --name-only --diff-filter=d origin/main -- 'Tests/*.lean'; \
      git ls-files --others --exclude-standard -- 'Tests/*.lean') | sort -u); do
    step nice -n 19 lake env lean "$t"
  done
fi
[ $fail = 0 ] && echo "check_fast: OK" || echo "check_fast: FAILED"
exit $fail
