- **Lean `v4.37.1`, Mathlib and Physlib to match.** Mathlib's new linter asks for the names of projections, which
  `Core.Bounds`, the trusses, the frames and a few others now use.
- The checker refuses JSON nested deeper than 10,000 levels (`Json.Parser.maxDepth`), after Lean's own parser: a
  hostile file could use hundreds of megabytes of memory.
- The native checker no longer holds OpenSSL, which Lean's runtime brought in: 24.5 MB stripped instead of 29.
- Every week, `lake check --paranoid` checks all proofs with independent proof checkers besides Lean's kernel
  (`.github/workflows/proof-checkers.yml`).
