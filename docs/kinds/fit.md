# Fit certificates

| `kind` | Claim |
|---|---|
| `"fit"` | a hole-and-shaft fit (`H7/g6`) gives the gap or overlap the design needs |

A shaft goes into a hole. Neither is made exactly to size: each may be off by a small amount,
within limits named by a code. `H7` is a hole and `g6` a shaft; the pair `H7/g6` is a *fit*.
The *gap* is hole size minus shaft size. A negative gap is an *overlap*: the shaft must be
pressed in.

A `fit` certificate gives `diameter` (mm, above 0, up to 120), `fit` (`"H7/g6"`) and,
optionally, what the design needs: `minClearance` and `maxClearance` in µm (negative values
are overlaps). Englib reads the limits from its catalog (`Fits.tolerances`).

**What it proves** (`VerifiedFit.within`): any hole and shaft made within their limits have a gap
between the two values asked for.

**Report.**
- A fail says which way and proposes a common fit that passes: `H7/k6 at 40 mm is too tight:
  the parts can overlap by 18 µm, but the design needs a gap of at least 5 µm. Fix: use H7/g6
  (gap 9 to 50 µm, so the parts always slide)`.
- A pass names a common fit that also passes and is easier to make, if there is one: `H8/f7
  also passes and is easier to make (parts may vary by 64 µm in all, instead of 41)`.

**Catalog.** Common tolerances (c11, d9, f7, g6, h6, h7, h9, h11, k6, n6, p6, s6, u6 and C11,
D9, F8, G7, H7, H8, H9, H11, K7, N7, P7, S7, U7) from 0 to 120 mm, from the table on
Wikipedia's "Engineering fit" page. Every cell was checked: tolerances of the same grade have the
same width in each size band. One cell (c11, 6–10 mm) failed that check and is corrected in the
source file, which explains how. Common fits: the ISO 286-1 hole-basis list (H11/c11 to H7/u6).
Both are secondary sources, still to be checked against ISO 286-2.

Schema: [`schemas/fit.schema.json`](../../schemas/fit.schema.json); definitions:
`Englib/Mechanical/Machine/Fits.lean`, `Englib/Cert/Mechanical/Machine/Fits.lean`.
