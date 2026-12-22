/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Binary floating-point formats and rounding to nearest: definitions

The definitions of `Englib.Core.Float` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Float

/-- `2 ^ q` for an integer `q`, as a fraction. -/
def pow2 : Int → Rat
  | .ofNat n => 2 ^ n
  | .negSucc n => 1 / 2 ^ (n + 1)

/-- `⌊log₂ |x|⌋`, the exponent of the leading bit of `x ≠ 0`: `2 ^ e ≤ |x| < 2 ^ (e + 1)`
(`Englib.Float.log2Q_spec`). Computed from the bit lengths of the numerator and the
denominator, with one comparison of integers. Meaningless for `x = 0`. -/
def log2Q (x : Rat) : Int :=
  let n := x.num.natAbs
  let d := x.den
  let a := n.log2
  let b := d.log2
  if d * 2 ^ a ≤ n * 2 ^ b then (a : Int) - b else (a : Int) - b - 1

/-- `s` rounded to the nearest integer, ties to the even one. -/
def rne (s : Rat) : Int :=
  let f := s.floor
  let r := s - f
  if r < 1 / 2 then f
  else if 1 / 2 < r then f + 1
  else if f % 2 = 0 then f else f + 1

/-- A binary floating-point format with finite numbers `m · 2^q`, `|m| < 2^p`, of precision `p`
(bits of the significand, the leading one included) and greatest exponent `emax`; its least
exponent is `emin = 1 − emax`. These are the parameters of the binary formats of IEEE 754-2019
(clause 3.3, with `b = 2`); this structure does not model infinities, NaNs or signed zeros. -/
structure Binary where
  /-- The precision: bits of the significand, the leading one included. -/
  p : Nat
  /-- The greatest exponent. -/
  emax : Nat
  deriving Repr, Inhabited, DecidableEq

namespace Binary

/-- IEEE 754-2019 `binary16` (clause 3.6: precision 11, `emax` 15). -/
def binary16 : Binary := ⟨11, 15⟩

/-- IEEE 754-2019 `binary32` (clause 3.6: precision 24, `emax` 127), `float` in C. -/
def binary32 : Binary := ⟨24, 127⟩

/-- IEEE 754-2019 `binary64` (clause 3.6: precision 53, `emax` 1023), `double` in C. -/
def binary64 : Binary := ⟨53, 1023⟩

/-- The format of a name: `"binary16"`, `"binary32"` or `"binary64"`. -/
def ofName : String → Option Binary
  | "binary16" => some binary16
  | "binary32" => some binary32
  | "binary64" => some binary64
  | _ => none

/-- The least exponent of the last bit, `emin − p + 1 = 2 − emax − p`: every finite number is a
multiple of `2 ^ qmin` (the spacing of the subnormal numbers). -/
def qmin (B : Binary) : Int := 2 - (B.emax : Int) - B.p

/-- The exponent of the last bit of the result of rounding `x`: `⌊log₂ |x|⌋ − p + 1`, at least
`qmin` (below `2 ^ emin`, the subnormal numbers, all with the last bit `2 ^ qmin`). -/
def quantum (B : Binary) (x : Rat) : Int :=
  if x = 0 then B.qmin else max (log2Q x - B.p + 1) B.qmin

/-- `x` rounded to nearest, ties to even, with the exponent range unbounded above: `x / 2^q`
rounded to an integer, times `2^q`, for `q = quantum x`. -/
def roundRaw (B : Binary) (x : Rat) : Rat :=
  let q := B.quantum x
  (rne (x / pow2 q) : Rat) * pow2 q

/-- The largest finite number, `(2 − 2^(1 − p)) · 2^emax`. -/
def maxFinite (B : Binary) : Rat := (2 - 2 / 2 ^ B.p) * 2 ^ B.emax

/-- `x` rounded to nearest, ties to even, or `none` when the result overflows: when the result
with an unbounded exponent range exceeds the largest finite number in magnitude (the rounding
to nearest then gives an infinity; IEEE 754-2019, clauses 4.3.1 and 7.4, to be reviewed). -/
def round (B : Binary) (x : Rat) : Option Rat :=
  let r := B.roundRaw x
  if (if r < 0 then -r else r) ≤ B.maxFinite then some r else none

/-- The unit roundoff `u = 2^(−p)`: the relative error of rounding to nearest, for normal
numbers. -/
def u (B : Binary) : Rat := 1 / 2 ^ B.p

/-- `eta = 2^(emin − p)`, half the spacing of the subnormal numbers: the absolute error of
rounding to nearest below `2 ^ emin`. -/
def eta (B : Binary) : Rat := 1 / 2 ^ (B.p + B.emax - 1)

end Binary

/-- A floating-point format, through its error model: rounding an exact result `x` with
`|x| ≤ max` gives `y` with `|y − x| ≤ u |x| + eta`. -/
structure Fmt where
  /-- The unit roundoff: the relative error of rounding to nearest, for normal numbers. -/
  u : Rat
  /-- The absolute error of rounding to nearest among the subnormal numbers. -/
  eta : Rat
  /-- The largest finite number: up to it, rounding to nearest does not overflow. -/
  max : Rat
  deriving Repr, Inhabited

/-- The binary format of precision `p` (bits of the significand, the leading one included) and
greatest exponent `emax` (least exponent `emin = 1 − emax`), rounding to nearest:
`u = 2^(−p)`, `eta = 2^(emin − p)` (half the spacing of subnormal numbers), and the largest
finite number `(2 − 2^(1 − p)) 2^emax`. -/
def Fmt.binary (p emax : Nat) : Fmt where
  u := 1 / 2 ^ p
  eta := 1 / 2 ^ (p + emax - 1)
  max := (2 - 2 / 2 ^ p) * 2 ^ emax

/-- IEEE 754-2019 `binary16` (clause 3.6: precision 11, `emax` 15). -/
def Fmt.binary16 : Fmt := .binary 11 15

/-- IEEE 754-2019 `binary32` (clause 3.6: precision 24, `emax` 127), `float` in C. -/
def Fmt.binary32 : Fmt := .binary 24 127

/-- IEEE 754-2019 `binary64` (clause 3.6: precision 53, `emax` 1023), `double` in C. -/
def Fmt.binary64 : Fmt := .binary 53 1023

/-- The format of a name: `"binary16"`, `"binary32"` or `"binary64"`. -/
def Fmt.ofName : String → Option Fmt
  | "binary16" => some .binary16
  | "binary32" => some .binary32
  | "binary64" => some .binary64
  | _ => none

/-- The absolute value of a fraction. -/
def qabs (q : Rat) : Rat := if q < 0 then -q else q

/-- `x` rounded up to a fraction with a power of two below, keeping about 64 significant bits, so
that bounds stay short. -/
def upQ (x : Rat) : Rat :=
  let s : Rat := 2 ^ (64 + x.den.log2 - x.num.natAbs.log2)
  ((-(-(x * s)).floor : Int) : Rat) / s

/-- `x` rounded down, as `upQ`. -/
def downQ (x : Rat) : Rat := -upQ (-x)

end Float

end Englib
