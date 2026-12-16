- The axiom audit (`scripts/CheckAxioms.lean`) runs in under half a minute instead of about 40
  (CI) or 70 (a slow machine). It now gives two independent answers that must agree: Lean's
  own `collectAxioms` for every declaration, reading the axiom lists Lean records in the build
  files (`loadExts := true`, which the old audit missed, so it walked Mathlib again for each of
  45,000 declarations), and one search over the terms. The search is not trusted: its result
  must pass a closure check, proved sufficient in the script (`closedB_hashSet`). On failure the
  audit names every declaration that uses a forbidden axiom.
