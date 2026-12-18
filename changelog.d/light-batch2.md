- Light checker: 16 more checker modules run without Mathlib (heat loss, runoff, bonds,
  Landauer limit, recovery, queues, Erlang B, enzymes, dosing, availability, spares, chemical
  equilibrium, chemostat biomass, model references, bar error and radioactive decay);
  their theorems about verified certificates are in `Meaning`.
  - Many older models get a `Defs` copy of what their checks run, over `Rat` and `Nat`.
  - `scripts/lightify.py` skips `omit … in`, `include … in` and `set_option … in` lines when
    it looks for a definition, drops `omit … in` in `Defs` copies of generic code, and wraps
    lines that grow over 100 characters before it builds.
  - `scripts/wrap_lean.py` cuts a line that goes on a string only between words of the string.
