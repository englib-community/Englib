# Ten good first issues

Each block is one issue, ready to paste into a new issue with the label `good first issue`. Check
before opening that nobody has done it meanwhile.

## 1. Give a certificate example to ten pages of kinds (no Lean)

Most pages of `docs/kinds/` describe a certificate and show none. Choose one field and ten of its
kinds. **Do**: add a short ```` ```json ```` block to each page, taken from or cut down from a
`valid_*` file of `examples/certificates/`. **Done when**: each block is accepted by
`englib-check` and `python3 scripts/check_docs.py` passes. Start with `beam`, `bearing`, `boiler`.

## 2. Add the missing examples of two kinds (no Lean)

`truss-equilibrium` has no example file, `flame-temperature` no `valid_*` file. **Do**: add them to
`examples/certificates/`, through a script in `examples/python/`. **Done when**: every `valid_*`
passes, every `invalid_*` fails, and `python3 scripts/regen.py --check` passes.

## 3. Write a certificate from Julia (no Lean)

**Do**: add `examples/julia/lyapunov.jl`, which computes a Lyapunov matrix for a small discrete
system and writes a `lyapunov` certificate with exact fractions (`docs/certificate-format.md`).
**Done when**: `englib-check` accepts it, and refuses a variant with one entry changed.

## 4. Submit the result of another solver to the benchmark (no Lean)

**Do**: solve the heated plate of `benchmarks/solver-results/README.md` with CalculiX, FEniCS or
another program, and add the result as its "Run it" section says. **Done when**:
`python3 evaluate.py NAME` gives a row, and the pull request says which program and version.

## 5. Try the installation on Windows or macOS (no Lean)

**Do**: on a clean machine, follow the first example of the README with `pip`. **Done when**: the
issue lists each command, what it printed, and every place where the instructions were unclear.

## 6. Add units from NIST SP 811 (a little Lean)

Add the acre and the short ton to `customaryUnits`. **Files**:
`Englib/Core/UnitCheck/Defs.lean`, `python/englib_cert/units.py`, `Tests/UnitCheck.lean`, the kind
page. Use the international acre, 4046.8564224 m² exactly (43 560 square feet of 0.3048 m): the
table of NIST SP 811 gives the acre of the US survey foot, which is slightly larger. **Done when**:
the factors are exact fractions, each with its source (NIST SP 811,
<https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication811e2008.pdf>) in a comment,
and the tests pass.

## 7. Rounding of `-x` (Lean, easy)

In `Englib/Core/Float.lean`:

```lean
/-- Rounding to nearest, ties to even, is odd. -/
theorem roundRaw_neg (B : Binary) (x : ℚ) : B.roundRaw (-x) = -B.roundRaw x
```

**Done when**: it is proved with no `sorry`, and `lake build --wfail` passes.

## 8. Directed rounding is monotone (Lean, medium)

`roundRaw_mono` (`Englib/Core/TreeEnsemble.lean`) is about rounding to nearest. Move it and add,
in `Englib/Core/Float.lean`:

```lean
/-- Rounding in any of the four directions never reverses an order. -/
theorem roundDirRaw_mono (B : Binary) (hp : 1 ≤ B.p) (d : Dir) : Monotone (B.roundDirRaw d)
```

## 9. Rounding toward zero in the FloatLib bridge (Lean, easy)

In `bridges/floatlib/EnglibFloatLib.lean`, after `roundAt_down`:

```lean
/-- **Rounding toward zero is the same function.** -/
theorem roundAt_zero (h : Agrees B fmt) (x : ℚ) :
    Model.roundAt fmt (x : ℝ) .towardZero = (B.roundDirRaw .towardZero x : ℝ)
```

`round_eq` does most of it: what is left is that the two roundings to an integer agree.

## 10. `bfloat16` and `e5m2` in the FloatLib bridge (Lean, easy)

```lean
theorem agrees_bfloat16 : Agrees Binary.bfloat16 FloatFormat.bfloat16
theorem agrees_e5m2 : Agrees Binary.e5m2 FloatFormat.e5m2
```

**Done when**: `cd bridges/floatlib && lake build` passes.
