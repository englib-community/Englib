- The axiom audit (`scripts/CheckAxioms.lean`) runs in under a minute instead of about 40 (CI)
  or 70 (a slow machine): one search marks every constant reachable from Englib, instead of a
  separate walk through Mathlib for each of 45,000 declarations. It is exact (no cached partial
  results, so the order of declarations cannot hide an axiom), names every declaration that
  reaches a forbidden axiom, and cross-checks a sample against Lean's own `collectAxioms`.
