/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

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

/-- The rounding directions of IEEE 754-2019 that its clause 4.3.3 requires for binary formats:
to nearest, ties to even (`roundTiesToEven`, clause 4.3.1, the default for binary formats), and
the directed roundings toward `+∞`, `−∞` and `0` (`roundTowardPositive`, `roundTowardNegative`,
`roundTowardZero`, clause 4.3.2). `roundTiesToAway` (clause 4.3.1), not required for binary
formats, is not modelled. -/
inductive Dir where
  /-- To nearest, ties to even. -/
  | tiesToEven
  /-- Toward `+∞` (up). -/
  | towardPositive
  /-- Toward `−∞` (down). -/
  | towardNegative
  /-- Toward `0` (truncation). -/
  | towardZero
  deriving Repr, Inhabited, DecidableEq

/-- A fraction rounded to an integer in the direction `d` (up as `−⌊−s⌋`). -/
def Dir.toInt : Dir → Rat → Int
  | .tiesToEven, s => rne s
  | .towardPositive, s => -(-s).floor
  | .towardNegative, s => s.floor
  | .towardZero, s => if s < 0 then -(-s).floor else s.floor

/-- The direction of a name: `"tiesToEven"`, `"towardPositive"`, `"towardNegative"` or
`"towardZero"`. -/
def Dir.ofName : String → Option Dir
  | "tiesToEven" => some .tiesToEven
  | "towardPositive" => some .towardPositive
  | "towardNegative" => some .towardNegative
  | "towardZero" => some .towardZero
  | _ => none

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

/-- IEEE 754-2019 `binary128` (clause 3.6: precision 113, `emax` 16383). -/
def binary128 : Binary := ⟨113, 16383⟩

/-- The least extended format of `binary64` that IEEE 754-2019 recommends (clause 3.7,
Table 3.7: precision at least 64, `emax` at least 16383), such as the 80-bit format of the x87
unit of x86 processors (`long double` with many C compilers there). A wider extended format
rounds with smaller errors and overflows later: its results satisfy this format's error model
(`Float.rounds_binary_mono`). -/
def binary64Extended : Binary := ⟨64, 16383⟩

/-- `bfloat16`: 1 sign bit, 8 exponent bits, 7 trailing significand bits and an exponent bias of
127 (OCP 8-bit Floating Point Specification (OFP8), Revision 1.0, 2023, clause 4.1, after
Google, "The bfloat16 numerical format"): precision 8 and `emax` 127, the 16 high bits of a
`binary32` encoding (`Float.Binary.bfloat16_decode`). No standard defines it: it is defined by
its use, as this truncated `binary32`. The model rounds to nearest, ties to even, as Google's
Cloud TPU documentation ("Improve your model's performance with bfloat16") says of conversions
from `binary32`; a certificate may ask for another direction where its checker allows it. The
same page says that TPUs flush `bfloat16` subnormal numbers to zero, with the model
`Fmt.flush`, and accumulate matrix products in `binary32`. -/
def bfloat16 : Binary := ⟨8, 127⟩

/-- `E5M2` of the OCP 8-bit Floating Point Specification (OFP8), Revision 1.0, 2023: 5 exponent
bits with bias 15, 2 trailing significand bits (clause 5.1, Table 1: `emax` 15, `emin` −14),
infinities and NaNs encoded as in IEEE 754 (Table 2): precision 3 and `emax` 15, largest finite
number 57344. -/
def e5m2 : Binary := ⟨3, 15⟩

/-- The grid of `E4M3` of the OCP 8-bit Floating Point Specification (OFP8), Revision 1.0, 2023:
precision 4 and `emin` −6 (clause 5.1, Table 1), so the numbers `n · 2^q`, `|n| < 16`, `q ≥ −9`.
`E4M3` has no infinities and gives its top exponent to finite numbers (`emax` 8, Table 1), but
its largest number is 448 (Table 2, `S.1111.110`), since `S.1111.111` is NaN: it is this
format with the exponent unbounded above, cut at 448 (`Fmt.e4m3`). -/
def e4m3Grid : Binary := ⟨4, 7⟩

/-- The largest number of `E4M3`, 448 (`max_E4M3`, OFP8 Revision 1.0, clause 5.1, Table 2). -/
def e4m3Max : Rat := 448

/-- The format of a name: `"binary16"`, `"binary32"`, `"binary64"`, `"binary128"`,
`"binary64Extended"`, `"bfloat16"` or `"e5m2"` (`E4M3` is not of this kind: `Fmt.ofName`). -/
def ofName : String → Option Binary
  | "binary16" => some binary16
  | "binary32" => some binary32
  | "binary64" => some binary64
  | "binary128" => some binary128
  | "binary64Extended" => some binary64Extended
  | "bfloat16" => some bfloat16
  | "e5m2" => some e5m2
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

/-- `x` rounded in the direction `d`, with the exponent range unbounded above: `x / 2^q` rounded
to an integer in the direction `d`, times `2^q`, for `q = quantum x`. For `.tiesToEven` it is
`roundRaw`. -/
def roundDirRaw (B : Binary) (d : Dir) (x : Rat) : Rat :=
  let q := B.quantum x
  (d.toInt (x / pow2 q) : Rat) * pow2 q

/-- The largest finite number, `(2 − 2^(1 − p)) · 2^emax`. -/
def maxFinite (B : Binary) : Rat := (2 - 2 / 2 ^ B.p) * 2 ^ B.emax

/-- `x` rounded to nearest, ties to even, or `none` when the result overflows: when the result
with an unbounded exponent range exceeds the largest finite number in magnitude (IEEE 754-2019
clause 7.4 defines overflow so; rounding to nearest then gives an infinity, clauses 4.3.1 and
7.4 a). -/
def round (B : Binary) (x : Rat) : Option Rat :=
  let r := B.roundRaw x
  if (if r < 0 then -r else r) ≤ B.maxFinite then some r else none

/-- The unit roundoff `u = 2^(−p)`: the relative error of rounding to nearest, for normal
numbers. -/
def u (B : Binary) : Rat := 1 / 2 ^ B.p

/-- `eta = 2^(emin − p)`, half the spacing of the subnormal numbers: the absolute error of
rounding to nearest below `2 ^ emin`. -/
def eta (B : Binary) : Rat := 1 / 2 ^ (B.p + B.emax - 1)

/-- The least positive normal number, `2 ^ emin = 2 ^ (1 − emax)`: below it in magnitude, the
numbers of the format are subnormal. -/
def minNormal (B : Binary) : Rat := 1 / 2 ^ (B.emax - 1)

/-- The width `w` of the biased exponent field of the binary interchange format with greatest
exponent `emax = 2^(w − 1) − 1` (IEEE 754-2019, clause 3.4: `emax = bias = 2^(w − 1) − 1`): 5,
8 and 11 for `binary16`, `binary32` and `binary64`. -/
def expBits (B : Binary) : Nat := (B.emax + 1).log2 + 1

/-- The number of bits `k = 1 + w + (p − 1)` of an encoding in the binary interchange format:
16, 32 and 64 for `binary16`, `binary32` and `binary64` (IEEE 754-2019, clause 3.4). -/
def width (B : Binary) : Nat := 1 + B.expBits + (B.p - 1)

/-- The fields of the number encoded by the low `width` bits of `bits` in the binary interchange
format (IEEE 754-2019, clause 3.4): `(negative, n, q)` for the number `± n · 2^q`, `n < 2^p`.
The bits hold a sign `S`, a biased exponent `E` (`w` bits) and a trailing significand `T`
(`p − 1` bits). `E = 0` encodes `±0` and the subnormal numbers, `n = T` and `q = qmin`;
`1 ≤ E ≤ 2^w − 2` the normal numbers, `n = 2^(p − 1) + T` and `q = E − emax − p + 1`;
`E = 2^w − 1` infinities and NaNs, for which the result is `none`. -/
def decodeParts (B : Binary) (bits : Nat) : Option (Bool × Nat × Int) :=
  let t := B.p - 1
  let w := B.expBits
  let T := bits % 2 ^ t
  let E := (bits / 2 ^ t) % 2 ^ w
  let neg := (bits / 2 ^ (t + w)) % 2 = 1
  if E = 2 ^ w - 1 then none
  else if E = 0 then some (neg, T, B.qmin)
  else some (neg, 2 ^ t + T, (E : Int) - B.emax - t)

/-- The number encoded by the low `width` bits of `bits` in the binary interchange format (IEEE
754-2019, clause 3.4), from its fields (`decodeParts`): `none` for infinities and NaNs. A
negative zero is `0`. -/
def decode (B : Binary) (bits : Nat) : Option Rat :=
  (B.decodeParts bits).map fun (neg, n, q) => (if neg then -1 else 1) * (n : Rat) * pow2 q

/-- The fields of the `E4M3` number encoded by the low 8 bits of `bits` (OFP8 Revision 1.0,
clause 5.1: sign `S`, biased exponent `E` of 4 bits with bias 7, trailing significand `M` of 3
bits): `(negative, n, q)` for `± n · 2^q`, or `none` for the NaN `S.1111.111` (Table 2; there
are no infinities). `E = 0` gives `n = M`, `q = −9`; otherwise `n = 8 + M`, `q = E − 10`. -/
def decodeE4M3Parts (bits : Nat) : Option (Bool × Nat × Int) :=
  let M := bits % 8
  let E := (bits / 8) % 16
  let neg := (bits / 128) % 2 = 1
  if E = 15 ∧ M = 7 then none
  else if E = 0 then some (neg, M, -9)
  else some (neg, 8 + M, (E : Int) - 10)

/-- The `E4M3` number encoded by the low 8 bits of `bits`, or `none` for NaN. -/
def decodeE4M3 (bits : Nat) : Option Rat :=
  (decodeE4M3Parts bits).map fun (neg, n, q) => (if neg then -1 else 1) * (n : Rat) * pow2 q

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

/-- The error model of the binary format `B`, rounding to nearest. -/
def Binary.fmt (B : Binary) : Fmt := .binary B.p B.emax

/-- The error model of a directed rounding (toward `+∞`, `−∞` or `0`) in a format whose
rounding to nearest has the model `F`: twice the relative and the absolute errors, the same
largest number (a directed rounding moves a number by less than one unit in the last place, to
nearest by at most half of one; `Binary.roundDirRaw_err`). -/
def Fmt.directed (F : Fmt) : Fmt := { F with u := 2 * F.u, eta := 2 * F.eta }

/-- The error model of the rounding direction `d` in a format whose rounding to nearest has the
model `F`. -/
def Fmt.withDir (F : Fmt) : Dir → Fmt
  | .tiesToEven => F
  | _ => F.directed

/-- `E4M3` of the OCP 8-bit Floating Point Specification (OFP8), Revision 1.0, 2023, rounding to
nearest, ties to even (clause 5.2.1): the model of its grid `Binary.e4m3Grid` (`u = 2^(−4)`,
`eta = 2^(−10)`, half the spacing `2^(−9)` of its subnormal numbers) up to its largest number
448. Above 448 a conversion saturates to 448 or gives NaN (clause 5.2.1, Table 3): the model
says nothing there, and a check must keep every result at most 448 (`Float.rounds_e4m3`). -/
def Fmt.e4m3 : Fmt := { Binary.e4m3Grid.fmt with max := Binary.e4m3Max }

/-- The format of a name: those of `Binary.ofName` and `"e4m3"`. -/
def Fmt.ofName : String → Option Fmt
  | "e4m3" => some Fmt.e4m3
  | s => (Binary.ofName s).map Binary.fmt

/-- The error model of a format whose results smaller than `tiny` in magnitude may be flushed to
zero: `tiny` added to the absolute error. With `tiny` the least positive normal number, this
covers flushing subnormal results to zero (a result tiny before or after rounding replaced by
`0`; `Float.rounds_flush`). -/
def Fmt.flush (F : Fmt) (tiny : Rat) : Fmt := { F with eta := F.eta + tiny }

/-- The error model of an operation rounded first in the format `W` (wider, as a rule: the
registers or the accumulator), then possibly again in `F` (when the result is stored): relative
error `u_W + u_F + u_W u_F`, absolute error `eta_W (1 + u_F) + eta_F`, and the largest exact
result that neither rounding overflows. It covers both results, rounded once or twice
(`Float.rounds_twice`, `Float.Rounds.twice_left`), so it serves a program that keeps some
intermediate results in `W` and stores others in `F`, and double rounding. -/
def Fmt.twice (W F : Fmt) : Fmt where
  u := W.u + F.u + W.u * F.u
  eta := W.eta * (1 + F.u) + F.eta
  max := min W.max ((F.max - W.eta) / (1 + W.u))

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
