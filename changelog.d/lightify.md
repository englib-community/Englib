- 171 kinds of 405 now check without Mathlib (`englib-check-light`: 6.9 MB stripped, 1.7 MB
  compressed, the same answers as `englib-check` on 415 example certificates).
  `scripts/lightify.py` splits a model into `Defs` (what its checker runs) and its theorems, and
  moves a checker's theorems that need Mathlib to `Meaning`; a definition stated over any field
  gets a copy over `Rat` with a proof that the two agree (`xQ_eq`).
