/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs
public import Englib.Core.NeuralNet.Rounded.Defs

/-!
# Network graphs run in floating point: definitions

The definitions of `Englib.Core.NeuralNet.GraphFloat` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (Fmt qabs upQ downQ)

/-- The larger of `|p|` and `|q|`: a bound on `|x|` for every `x` between `p` and `q`. -/
def amax (p q : Rat) : Rat := max (qabs p) (qabs q)

/-! ### Sums of two vectors -/

/-- The error of the rounding in `P.acc` of a sum `s` with `|s| ≤ M`: `u M + η`. -/
def addErr1 (P : Prec) (M : Rat) : Rat := P.acc.u * M + P.acc.eta

/-- The bound on the error of one entry of a sum of two vectors, `|s| ≤ M`: rounded in `P.acc`
(error `E₁ = addErr1`), then in `P.out` if there is one: `E₁ + u'' (M + E₁) + η''`. -/
def addErr (P : Prec) (M : Rat) : Rat :=
  let E1 := addErr1 P M
  E1 + (fmtOr P.out (M + E1)).u * (M + E1) + (fmtOr P.out (M + E1)).eta

/-- The conditions of `addErr`: `u` and `η` of each format at least 0, and neither rounding can
overflow (`M` at most the largest number of `P.acc`, `M + E₁` of `P.out`). -/
def addOk (P : Prec) (M : Rat) : Bool :=
  let E1 := addErr1 P M
  let Fo := fmtOr P.out (M + E1)
  decide (0 ≤ P.acc.u) && decide (0 ≤ P.acc.eta) && decide (M ≤ P.acc.max) &&
    decide (0 ≤ Fo.u) && decide (0 ≤ Fo.eta) && decide (M + E1 ≤ Fo.max)

/-- The lower bound of an entry of a sum as run, its exact range being `[lo, hi]`. -/
def addLo (P : Prec) (lo hi : Rat) : Rat := downQ (lo - addErr P (amax lo hi))

/-- The upper bound of an entry of a sum as run, its exact range being `[lo, hi]`. -/
def addHi (P : Prec) (lo hi : Rat) : Rat := upQ (hi + addErr P (amax lo hi))

/-! ### Leaky ReLU -/

/-- Whether the product `a x` of a leaky ReLU is exact in floating point: for the slopes 0 and
1 (`0 · x = 0`, `1 · x = x`). For other slopes the product is rounded. -/
def leakyExact (a : Rat) : Bool := a == 0 || a == 1

/-- The bound on the error of the product `a x` of a leaky ReLU, `lo ≤ x < 0`, rounded as an
entry of a sum (in `P.acc`, then in `P.out` if there is one): `addErr P |a lo|` (as
`|a x| ≤ |a lo|`), and 0 if `lo ≥ 0` (no input below 0, nothing rounded). -/
def leakyErr (P : Prec) (a lo : Rat) : Rat := if lo < 0 then addErr P (qabs (a * lo)) else 0

/-- The lower bound of a leaky ReLU of slope `a` as run, its input in `[lo, hi]`: the exact
lower bound `leakyLo`, less the rounding error unless the product is exact. -/
def leakyLoF (P : Prec) (a lo hi : Rat) : Rat :=
  if leakyExact a then leakyLo a lo hi else downQ (leakyLo a lo hi - leakyErr P a lo)

/-- The upper bound of a leaky ReLU of slope `a` as run, its input in `[lo, hi]`: the exact
upper bound `leakyHi`, plus the rounding error unless the product is exact. -/
def leakyHiF (P : Prec) (a lo hi : Rat) : Rat :=
  if leakyExact a then leakyHi a lo hi else upQ (leakyHi a lo hi + leakyErr P a lo)

/-- The conditions of a leaky ReLU as run: nothing if the product is exact, otherwise those of
`addOk` for a product at most `|a lo|` in magnitude (`u` and `η` at least 0, no overflow). -/
def leakyOkF (P : Prec) (a lo _hi : Rat) : Bool :=
  leakyExact a || addOk P (qabs (a * lo))

/-! ### Sparse rows -/

/-- The weights of a sparse row. -/
def rowW (ps : List (Nat × Rat)) : List Rat := ps.map (·.2)

/-- The entries of `v` a sparse row reads, in its order. -/
def rowX (ps : List (Nat × Rat)) (v : Array Rat) : List Rat := ps.map fun p => at0 v p.1

/-! ### The declared accuracy of the library -/

/-- **The declared accuracy of the elementary functions of the library** that computes the
smooth activations, each `none` if not declared. Each is a number `c` of unit roundoffs of the
format of the sums (`P.acc`, with `u` and `η`): the library is assumed to return, for an exact
value `r`, a number within `c (u |r| + η)` of `r`. A correctly rounded function has `c = 1`; one
whose documented error is at most `k` units in the last place has `c = 2 k` (an ulp of `r` is at
most `2 u |r|`, or `2 η` among the subnormal numbers). **These are assumptions**, about a
program the checker does not see: nothing here proves them.
* `exp`: the exponential (for the sigmoid computed as `1 / (1 + e^(−x))` and for the softmax);
* `sigmoid`: a library sigmoid, used instead of the exponential when declared;
* `tanh`: a library hyperbolic tangent;
* `sin`, `cos`: a library sine and cosine;
* `shift`: whether the softmax subtracts the largest input from every input before the
  exponentials (as most libraries do, to avoid an overflow), `true` by default. -/
structure Lib where
  /-- The error of the exponential, in unit roundoffs of the format of the sums. -/
  exp : Option Rat := none
  /-- The error of a library sigmoid, in unit roundoffs of the format of the sums. -/
  sigmoid : Option Rat := none
  /-- The error of the library's hyperbolic tangent, in unit roundoffs. -/
  tanh : Option Rat := none
  /-- Whether the softmax subtracts the largest input first. -/
  shift : Bool := true
  /-- The error of the library's sine, in unit roundoffs. -/
  sin : Option Rat := none
  /-- The error of the library's cosine, in unit roundoffs. -/
  cos : Option Rat := none
  deriving Repr, Inhabited

/-- No library accuracy declared: the sigmoid, tanh and softmax are refused. -/
def Lib.undeclared : Lib := {}

/-! ### One rounding, the rounding of an output, a library function -/

/-- The bound on the error of one rounding in `F` of an exact result in `[lo, hi]`:
`u M + η`, `M = amax lo hi` bounding its magnitude. -/
def rndErr (F : Fmt) (lo hi : Rat) : Rat := F.u * amax lo hi + F.eta

/-- The lower bound of a result rounded once in `F`, the exact one in `[lo, hi]`. -/
def rndLo (F : Fmt) (lo hi : Rat) : Rat := downQ (lo - rndErr F lo hi)

/-- The upper bound of a result rounded once in `F`, the exact one in `[lo, hi]`. -/
def rndHi (F : Fmt) (lo hi : Rat) : Rat := upQ (hi + rndErr F lo hi)

/-- The conditions of `rndErr`: `u` and `η` at least 0, and no overflow (`amax lo hi` at most
the largest number of `F`). -/
def rndOk (F : Fmt) (lo hi : Rat) : Bool :=
  decide (0 ≤ F.u) && decide (0 ≤ F.eta) && decide (amax lo hi ≤ F.max)

/-- The bound on the error of the rounding of a result `|t| ≤ M` to `P.out` (0 if there is no
such format): `u'' M + η''`. -/
def outErr (P : Prec) (M : Rat) : Rat := (fmtOr P.out M).u * M + (fmtOr P.out M).eta

/-- The conditions of `outErr`: `u''` and `η''` at least 0, `M` at most the largest number of
`P.out`. -/
def outOk (P : Prec) (M : Rat) : Bool :=
  decide (0 ≤ (fmtOr P.out M).u) && decide (0 ≤ (fmtOr P.out M).eta) &&
    decide (M ≤ (fmtOr P.out M).max)

/-- The declared error of a library function of accuracy `c` (unit roundoffs of `F`) at a value
at most `M` in magnitude: `c (u M + η)`. -/
def libErr (F : Fmt) (c M : Rat) : Rat := c * (F.u * M + F.eta)

/-- The lower bound of a library function of declared accuracy `c` whose exact value lies in
`[a, b]`, its result rounded to `P.out` if there is one: `a − E` less the error of that rounding,
`E = libErr` at `amax a b`. -/
def libLo (P : Prec) (c a b : Rat) : Rat :=
  let E := libErr P.acc c (amax a b)
  downQ (a - E - outErr P (amax (a - E) (b + E)))

/-- The upper bound of a library function of declared accuracy `c` whose exact value lies in
`[a, b]`, as `libLo`. -/
def libHi (P : Prec) (c a b : Rat) : Rat :=
  let E := libErr P.acc c (amax a b)
  upQ (b + E + outErr P (amax (a - E) (b + E)))

/-- The conditions of `libLo`, `libHi`: `c`, `u` and `η` at least 0, and the conditions of the
rounding to `P.out` (`outOk`). -/
def libOk (P : Prec) (c a b : Rat) : Bool :=
  let E := libErr P.acc c (amax a b)
  decide (0 ≤ c) && decide (0 ≤ P.acc.u) && decide (0 ≤ P.acc.eta) &&
    outOk P (amax (a - E) (b + E))

/-! ### The exponential of the library -/

/-- A lower bound, at least 0, of the library's exponential of declared accuracy `c` at any
`z ≥ lo`: `e^lo (1 − c u) − c η`, with `e^lo` bounded below by `expDn`. -/
def expLoF (F : Fmt) (c lo : Rat) : Rat :=
  max 0 (downQ (expDn lo * (1 - c * F.u) - c * F.eta))

/-- An upper bound of the library's exponential of declared accuracy `c` at any `z ≤ hi`:
`e^hi (1 + c u) + c η`, with `e^hi` bounded above by `expUp`. -/
def expHiF (F : Fmt) (c hi : Rat) : Rat := upQ (expUp hi * (1 + c * F.u) + c * F.eta)

/-- The conditions of `expLoF`, `expHiF` at `z ≤ hi`: `c`, `u`, `η` at least 0, `c u ≤ 1`, and
`e^hi` at most the largest number of `F` (the exponential does not overflow). -/
def expOkF (F : Fmt) (c hi : Rat) : Bool :=
  decide (0 ≤ c) && decide (0 ≤ F.u) && decide (0 ≤ F.eta) && decide (c * F.u ≤ 1) &&
    decide (expUp hi ≤ F.max)

/-- The largest value of the exponential as run before the rounding of the output, for `x ≤ hi`:
`e^hi` and the declared error there. -/
def expTop (F : Fmt) (c hi : Rat) : Rat := expUp hi + libErr F c (expUp hi)

/-- The lower bound of an output of the operation `exp` as run, its input at least `lo` and at most
`hi`: that of the library's exponential, less the error of the rounding to `P.out`. -/
def expLoO (P : Prec) (c lo hi : Rat) : Rat :=
  downQ (max 0 (expDn lo - libErr P.acc c (expUp hi)) - outErr P (expTop P.acc c hi))

/-- The upper bound of an output of the operation `exp` as run, as `expLoO`. -/
def expHiO (P : Prec) (c _lo hi : Rat) : Rat :=
  upQ (expTop P.acc c hi + outErr P (expTop P.acc c hi))

/-- The conditions of `expLoO`, `expHiO`: those of the exponential (`expOkF`) and of the rounding to
`P.out`. -/
def expOkO (P : Prec) (c _lo hi : Rat) : Bool :=
  expOkF P.acc c hi && outOk P (expTop P.acc c hi)

/-! ### Results rounded once: products, squares and reciprocals -/

/-- The conditions of an operation whose exact results are rounded one by one as an entry of a sum
(`addOk`), besides its own. -/
def roundOk (P : Prec) (bs : Array (Array Rat × Array Rat)) (op : GOp) : Bool :=
  op.ok bs && (List.zipWith (fun lo hi => addOk P (amax lo hi)) (op.box bs).1.toList
    (op.box bs).2.toList).all id

/-- The box of an operation whose exact results are rounded one by one: the exact box widened. -/
def roundBox (P : Prec) (bs : Array (Array Rat × Array Rat)) (op : GOp) :
    Array Rat × Array Rat :=
  let b := op.box bs
  ((List.zipWith (addLo P) b.1.toList b.2.toList).toArray,
    (List.zipWith (addHi P) b.1.toList b.2.toList).toArray)

/-! ### The sigmoid -/

/-- The lower bound of the denominator `1 + e^(−x)` of the sigmoid as run, rounded in `F`, for
`x` in `[lo, hi]`, the exponential of declared accuracy `c`. -/
def sigSl (F : Fmt) (c lo hi : Rat) : Rat :=
  rndLo F (1 + expLoF F c (-hi)) (1 + expHiF F c (-lo))

/-- The upper bound of the denominator `1 + e^(−x)` of the sigmoid as run, as `sigSl`. -/
def sigSh (F : Fmt) (c lo hi : Rat) : Rat :=
  rndHi F (1 + expLoF F c (-hi)) (1 + expHiF F c (-lo))

/-- The lower bound of the sigmoid `1 / (1 + e^(−x))` as run, `x` in `[lo, hi]`: the quotient
between `1 / sigSh` and `1 / sigSl`, rounded in `P.acc`, then in `P.out` if there is one. -/
def sigLoE (P : Prec) (c lo hi : Rat) : Rat :=
  addLo P (1 / sigSh P.acc c lo hi) (1 / sigSl P.acc c lo hi)

/-- The upper bound of the sigmoid `1 / (1 + e^(−x))` as run, as `sigLoE`. -/
def sigHiE (P : Prec) (c lo hi : Rat) : Rat :=
  addHi P (1 / sigSh P.acc c lo hi) (1 / sigSl P.acc c lo hi)

/-- The conditions of `sigLoE`, `sigHiE`: those of the exponential at `−lo`, of the rounding of
`1 + e^(−x)`, a denominator above 0, and those of the rounding of the quotient. -/
def sigOkE (P : Prec) (c lo hi : Rat) : Bool :=
  let F := P.acc
  expOkF F c (-lo) && rndOk F (1 + expLoF F c (-hi)) (1 + expHiF F c (-lo)) &&
    decide (0 < sigSl F c lo hi) && addOk P (amax (1 / sigSh F c lo hi) (1 / sigSl F c lo hi))

/-- The lower bound of the sigmoid as run with the library `L`, `x` in `[lo, hi]`: the library
sigmoid if declared (`libLo` over the exact range `[sigLo lo, sigHi hi]`), otherwise through the
exponential (`sigLoE`); 0 if neither is declared (`sigOkL` refuses it). -/
def sigLoL (P : Prec) (L : Lib) (lo hi : Rat) : Rat :=
  match L.sigmoid, L.exp with
  | some c, _ => libLo P c (sigLo lo) (sigHi hi)
  | none, some c => sigLoE P c lo hi
  | none, none => 0

/-- The upper bound of the sigmoid as run with the library `L`, as `sigLoL`. -/
def sigHiL (P : Prec) (L : Lib) (lo hi : Rat) : Rat :=
  match L.sigmoid, L.exp with
  | some c, _ => libHi P c (sigLo lo) (sigHi hi)
  | none, some c => sigHiE P c lo hi
  | none, none => 0

/-- The conditions of the sigmoid as run with the library `L`: those of the library sigmoid or
of the sigmoid through the exponential, `false` if neither is declared. -/
def sigOkL (P : Prec) (L : Lib) (lo hi : Rat) : Bool :=
  match L.sigmoid, L.exp with
  | some c, _ => libOk P c (sigLo lo) (sigHi hi)
  | none, some c => sigOkE P c lo hi
  | none, none => false

/-! ### The hyperbolic tangent -/

/-- The lower bound of tanh as run with the library `L`, `x` in `[lo, hi]`: `libLo` over the
exact range `[2 sigLo (2 lo) − 1, 2 sigHi (2 hi) − 1]` (`tanh x = 2 σ(2x) − 1`); 0 if the
library's tanh is not declared (`tanhOkL` refuses it). -/
def tanhLoL (P : Prec) (L : Lib) (lo hi : Rat) : Rat :=
  match L.tanh with
  | some c => libLo P c (2 * sigLo (2 * lo) - 1) (2 * sigHi (2 * hi) - 1)
  | none => 0

/-- The upper bound of tanh as run with the library `L`, as `tanhLoL`. -/
def tanhHiL (P : Prec) (L : Lib) (lo hi : Rat) : Rat :=
  match L.tanh with
  | some c => libHi P c (2 * sigLo (2 * lo) - 1) (2 * sigHi (2 * hi) - 1)
  | none => 0

/-- The conditions of tanh as run with the library `L`: those of `libLo`, `false` if the
library's tanh is not declared. -/
def tanhOkL (P : Prec) (L : Lib) (lo hi : Rat) : Bool :=
  match L.tanh with
  | some c => libOk P c (2 * sigLo (2 * lo) - 1) (2 * sigHi (2 * hi) - 1)
  | none => false

/-! ### The softmax -/

/-- The largest entry of a list (0 for the empty list). -/
def lmax : List Rat → Rat
  | [] => 0
  | a :: as => as.foldr max a

/-- The lower bound of an input less the largest input, `x_i − m`, rounded in `F`: the exact
difference lies in `[lo − Mu, min 0 (hi − Ml)]`, `Mu` and `Ml` the largest upper and lower ends
of the inputs. -/
def zLo (F : Fmt) (Mu Ml lo hi : Rat) : Rat := rndLo F (lo - Mu) (min 0 (hi - Ml))

/-- The upper bound of `x_i − m` rounded in `F`, as `zLo`. -/
def zHi (F : Fmt) (Mu Ml lo hi : Rat) : Rat := rndHi F (lo - Mu) (min 0 (hi - Ml))

/-- The conditions of `zLo`, `zHi`. -/
def zOk (F : Fmt) (Mu Ml lo hi : Rat) : Bool := rndOk F (lo - Mu) (min 0 (hi - Ml))

/-- The box of the arguments of the exponentials of a softmax over the box `[l, u]`: `x_i − m`
rounded in `F` if `shift` (`m` the largest input), `x_i` itself otherwise. -/
def softZ (F : Fmt) (shift : Bool) (l u : List Rat) : List Rat × List Rat :=
  if shift then
    (List.zipWith (zLo F (lmax u) (lmax l)) l u, List.zipWith (zHi F (lmax u) (lmax l)) l u)
  else (l, u)

/-- The conditions of `softZ`: those of each rounding if `shift`. -/
def softZOk (F : Fmt) (shift : Bool) (l u : List Rat) : Bool :=
  !shift || (List.zipWith (zOk F (lmax u) (lmax l)) l u).all id

/-- The box of the exponentials of a softmax as run, the exponential of declared accuracy `c`:
`expLoF`, `expHiF` over the box of `softZ`. -/
def softE (F : Fmt) (shift : Bool) (c : Rat) (l u : List Rat) : List Rat × List Rat :=
  let z := softZ F shift l u
  (List.zipWith (fun a _ => expLoF F c a) z.1 z.2, List.zipWith (fun _ b => expHiF F c b) z.1 z.2)

/-- `P`: a bound on `(1 + u)^n` for a sum of `n + 1` terms, from `(1 + u)^n ≤ 1 / (1 − n u)`. -/
def softPn (F : Fmt) (n : Nat) : Rat := upQ (1 / (1 - n * F.u))

/-- The bound on the error of the sum of the `n + 1` exponentials, in any order, their sum at
most `B`: `(P − 1) B + n P η`. -/
def softES (F : Fmt) (n : Nat) (B : Rat) : Rat := (softPn F n - 1) * B + n * softPn F n * F.eta

/-- The lower bound of a quotient `e_i / S`, `e_i` in `[a, b]`, the exponentials summing to at
most `B`, the sum `S` within `ES` of theirs: `a / (a + C)`, `C = B − b + ES` bounding
`S − e_i` above. -/
def softQLo (B ES a b : Rat) : Rat := a / (a + (B - b + ES))

/-- The upper bound of a quotient `e_i / S`, `e_i` in `[a, b]`, the lower bounds of the
exponentials summing to `A`, their sum at least `A'`: with `D = A − a − ES` bounding `S − e_i`
below, `b / (b + D)` if `D ≥ 0`, otherwise `b / (A' − ES)` (`A' − ES` bounding `S` below). -/
def softQHi (A A' ES a b : Rat) : Rat :=
  let D := A - a - ES
  if 0 ≤ D then b / (b + D) else b / (A' - ES)

/-- A lower bound of the sum of the exponentials of a softmax as run, `A` the sum of their lower
bounds: if `shift`, also the lower bound of the exponential of the largest input less itself
(`m − m`, rounded: within `η` of 0), as that exponential is one of the terms. -/
def softA (F : Fmt) (shift : Bool) (c A : Rat) : Rat :=
  if shift then max A (expLoF F c (rndLo F 0 0)) else A

/-- The conditions of `softA`: those of the rounding of `m − m` and of its exponential, if
`shift`. -/
def softAOk (F : Fmt) (shift : Bool) (c : Rat) : Bool :=
  !shift || (rndOk F 0 0 && expOkF F c (rndHi F 0 0))

/-- The box of a softmax as run over the box `[l, u]`, the exponential of declared accuracy `c`:
each entry the quotient of `softQLo`, `softQHi`, rounded in `P.acc` then in `P.out` if there is
one (`addLo`, `addHi`). -/
def softBoxF (P : Prec) (shift : Bool) (c : Rat) (l u : List Rat) : List Rat × List Rat :=
  let e := softE P.acc shift c l u
  let A := e.1.sum
  let B := e.2.sum
  let A' := softA P.acc shift c A
  let ES := softES P.acc (e.1.length - 1) B
  (List.zipWith (fun a b => addLo P (softQLo B ES a b) (softQHi A A' ES a b)) e.1 e.2,
    List.zipWith (fun a b => addHi P (softQLo B ES a b) (softQHi A A' ES a b)) e.1 e.2)

/-- The conditions of `softBoxF`: those of the shift and of each exponential, `n u < 1` and no
partial sum overflows (`P (B + n η) ≤ max`), a sum above 0 (`A' − ES > 0`, `A' = softA`), and
for each entry, `a ≥ 0`, `B − b + ES ≥ 0` and the conditions of the rounding of the quotient. -/
def softOkF (P : Prec) (shift : Bool) (c : Rat) (l u : List Rat) : Bool :=
  let F := P.acc
  let z := softZ F shift l u
  let e := softE F shift c l u
  let n := e.1.length - 1
  let A := e.1.sum
  let B := e.2.sum
  let A' := softA F shift c A
  let ES := softES F n B
  softZOk F shift l u && (List.zipWith (fun _ b => expOkF F c b) z.1 z.2).all id &&
    softAOk F shift c &&
    decide (0 ≤ F.u) && decide (0 ≤ F.eta) && decide (n * F.u < 1) &&
    decide (softPn F n * (B + n * F.eta) ≤ F.max) && decide (0 < A' - ES) &&
    (List.zipWith (fun a b => decide (0 ≤ a) && decide (0 ≤ B - b + ES) &&
      addOk P (amax (softQLo B ES a b) (softQHi A A' ES a b))) e.1 e.2).all id

/-! ### The sine and cosine -/

/-- The lower bound of a library function of declared accuracy, its exact value in `[a, b]`
(`libLo`), 0 if none is declared (`optOk` refuses it). -/
def optLo (P : Prec) (c : Option Rat) (a b : Rat) : Rat :=
  match c with
  | some c => libLo P c a b
  | none => 0

/-- The upper bound of a library function of declared accuracy, as `optLo`. -/
def optHi (P : Prec) (c : Option Rat) (a b : Rat) : Rat :=
  match c with
  | some c => libHi P c a b
  | none => 0

/-- The conditions of `optLo`, `optHi`: `false` if no accuracy is declared. -/
def optOk (P : Prec) (c : Option Rat) (a b : Rat) : Bool :=
  match c with
  | some c => libOk P c a b
  | none => false

/-! ### The graph -/

/-- The conditions of an operation run in floating point with the precisions `P` and the library
`L`: every row of an affine map meets `rowOk`, every entry of a sum `addOk` (and the two vectors
have the same length), every entry of a leaky ReLU `leakyOkF`, every group of a max pooling is
nonempty, every product, square and reciprocal `roundOk`. **The sigmoid, tanh, softmax,
exponential, sine and cosine are refused** (`false`) unless the accuracy of the
library they need is declared in `L` (`sigOkL`, `tanhOkL`, `softOkF`, `expOkO`, `optOk`): their
value in floating point depends on the library, whose accuracy is then assumed, not proved. -/
def GOp.okF (P : Prec) (L : Lib) (bs : Array (Array Rat × Array Rat)) : GOp → Bool
  | .affine s rows b =>
    (rows.toList.zip b.toList).all fun r =>
      rowOk P (rowW r.1.toList) r.2 (rowX r.1.toList (nodeB bs s).1)
        (rowX r.1.toList (nodeB bs s).2)
  | .relu _ => true
  | .leaky s a =>
    (List.zipWith (leakyOkF P a) (nodeB bs s).1.toList (nodeB bs s).2.toList).all id
  | .add a b =>
    (nodeB bs a).1.size == (nodeB bs b).1.size &&
      (List.zipWith (fun lo hi => addOk P (amax lo hi))
        (List.zipWith (· + ·) (nodeB bs a).1.toList (nodeB bs b).1.toList)
        (List.zipWith (· + ·) (nodeB bs a).2.toList (nodeB bs b).2.toList)).all id
  | .maxpool _ groups => groups.all (·.size > 0)
  | .sigmoid s =>
    (L.sigmoid.isSome || L.exp.isSome) &&
      (List.zipWith (sigOkL P L) (nodeB bs s).1.toList (nodeB bs s).2.toList).all id
  | .tanh s =>
    L.tanh.isSome &&
      (List.zipWith (tanhOkL P L) (nodeB bs s).1.toList (nodeB bs s).2.toList).all id
  | .softmax s =>
    match L.exp with
    | some c => softOkF P L.shift c (nodeB bs s).1.toList (nodeB bs s).2.toList
    | none => false
  | .softrows s n =>
    match L.exp with
    | some c => decide (0 < n) &&
        (List.range ((nodeB bs s).1.size / n)).all (fun k => softOkF P L.shift c
          (rowAt n (nodeB bs s).1 k).toList (rowAt n (nodeB bs s).2 k).toList) &&
        (nodeB bs s).1.size % n == 0
    | none => false
  | .mul a b => roundOk P bs (.mul a b)
  | .square s => roundOk P bs (.square s)
  | .recip s => roundOk P bs (.recip s)
  | .exp s =>
    match L.exp with
    | some c => (List.zipWith (expOkO P c) (nodeB bs s).1.toList (nodeB bs s).2.toList).all id
    | none => false
  | .sin s => (List.zipWith (fun lo hi => optOk P L.sin (TrigLine.sinLow lo hi)
      (TrigLine.sinHigh lo hi)) (nodeB bs s).1.toList (nodeB bs s).2.toList).all id
  | .cos s => (List.zipWith (fun lo hi => optOk P L.cos (TrigLine.cosLow lo hi)
      (TrigLine.cosHigh lo hi)) (nodeB bs s).1.toList (nodeB bs s).2.toList).all id

/-- The box of an operation's output as run in floating point, from the boxes of the nodes
before it: the exact box of `GOp.box`, widened by the rounding errors (affine rows: `rowLo`,
`rowHi`; sums: `addLo`, `addHi`; leaky ReLU: `leakyLoF`, `leakyHiF`); ReLU and max pooling are
exact. The sigmoid, tanh and softmax: the bounds as run with the library `L` (`sigLoL`,
`tanhLoL`, `softBoxF`, `expLoO`, `optLo`), meaningless where `GOp.okF` refuses them (no accuracy
declared). -/
def GOp.boxF (P : Prec) (L : Lib) (bs : Array (Array Rat × Array Rat)) :
    GOp → Array Rat × Array Rat
  | .affine s rows b =>
    ((List.zipWith (fun row bi => rowLo P (rowW row.toList) bi
        (rowX row.toList (nodeB bs s).1) (rowX row.toList (nodeB bs s).2))
        rows.toList b.toList).toArray,
      (List.zipWith (fun row bi => rowHi P (rowW row.toList) bi
        (rowX row.toList (nodeB bs s).1) (rowX row.toList (nodeB bs s).2))
        rows.toList b.toList).toArray)
  | .relu s => ((nodeB bs s).1.map (max 0), (nodeB bs s).2.map (max 0))
  | .leaky s a =>
    ((List.zipWith (leakyLoF P a) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray,
      (List.zipWith (leakyHiF P a) (nodeB bs s).1.toList
        (nodeB bs s).2.toList).toArray)
  | .add a b =>
    let lo := List.zipWith (· + ·) (nodeB bs a).1.toList (nodeB bs b).1.toList
    let hi := List.zipWith (· + ·) (nodeB bs a).2.toList (nodeB bs b).2.toList
    ((List.zipWith (addLo P) lo hi).toArray, (List.zipWith (addHi P) lo hi).toArray)
  | .maxpool s groups => (groups.map (gmax (nodeB bs s).1), groups.map (gmax (nodeB bs s).2))
  | .sigmoid s =>
    ((List.zipWith (sigLoL P L) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray,
      (List.zipWith (sigHiL P L) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray)
  | .tanh s =>
    ((List.zipWith (tanhLoL P L) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray,
      (List.zipWith (tanhHiL P L) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray)
  | .softmax s =>
    match L.exp with
    | some c =>
      ((softBoxF P L.shift c (nodeB bs s).1.toList (nodeB bs s).2.toList).1.toArray,
        (softBoxF P L.shift c (nodeB bs s).1.toList (nodeB bs s).2.toList).2.toArray)
    | none => (#[], #[])
  | .softrows s n =>
    match L.exp with
    | some c =>
      let m := (nodeB bs s).1.size
      let row (k : Nat) := softBoxF P L.shift c (rowAt n (nodeB bs s).1 k).toList
        (rowAt n (nodeB bs s).2 k).toList
      (ofRows n m fun k => (row k).1.toArray, ofRows n m fun k => (row k).2.toArray)
    | none => (#[], #[])
  | .mul a b => roundBox P bs (.mul a b)
  | .square s => roundBox P bs (.square s)
  | .recip s => roundBox P bs (.recip s)
  | .exp s =>
    match L.exp with
    | some c =>
      ((List.zipWith (expLoO P c) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray,
        (List.zipWith (expHiO P c) (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray)
    | none => (#[], #[])
  | .sin s =>
    ((List.zipWith (fun lo hi => optLo P L.sin (TrigLine.sinLow lo hi) (TrigLine.sinHigh lo hi))
        (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray,
      (List.zipWith (fun lo hi => optHi P L.sin (TrigLine.sinLow lo hi) (TrigLine.sinHigh lo hi))
        (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray)
  | .cos s =>
    ((List.zipWith (fun lo hi => optLo P L.cos (TrigLine.cosLow lo hi) (TrigLine.cosHigh lo hi))
        (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray,
      (List.zipWith (fun lo hi => optHi P L.cos (TrigLine.cosLow lo hi) (TrigLine.cosHigh lo hi))
        (nodeB bs s).1.toList (nodeB bs s).2.toList).toArray)

/-- One step of the propagation: the flag and the boxes so far, with the conditions and the
box of one more operation. -/
def gStepF (P : Prec) (L : Lib) (r : Bool × Array (Array Rat × Array Rat)) (op : GOp) :
    Bool × Array (Array Rat × Array Rat) :=
  (r.1 && op.okF P L r.2, r.2.push (op.boxF P L r.2))

/-- Interval propagation through the graph as run in floating point with the library `L`:
whether every operation met its conditions, and the boxes of all the nodes. -/
def gBoxesF (P : Prec) (L : Lib) (ops : List GOp) (l u : Array Rat) :
    Bool × Array (Array Rat × Array Rat) :=
  ops.foldl (gStepF P L) (true, #[(l, u)])

/-- The box of the output of a network graph run in floating point with the library `L` over the
input box `[l, u]`, and whether every operation met its conditions. -/
def gBoundsF (P : Prec) (L : Lib) (ops : List GOp) (l u : Array Rat) :
    Bool × Array Rat × Array Rat :=
  let r := gBoxesF P L ops l u
  (r.1, (nodeB r.2 ops.length).1, (nodeB r.2 ops.length).2)

end NeuralNet

end Englib
