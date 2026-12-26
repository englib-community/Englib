/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Rounded.Defs

/-!
# The gap between a ReLU network run in floating point and in exact arithmetic: definitions

The definitions of `Englib.Core.NeuralNet.FloatGap` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib: the gaps `gaps` and the tighter gaps
`gapsT` that the checker computes.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (qabs upQ downQ)

/-- `l − e`, componentwise (the shorter length is used). -/
def subL (l e : List Rat) : List Rat := List.zipWith (· - ·) l e

/-- `u + e`, componentwise (the shorter length is used). -/
def addL (u e : List Rat) : List Rat := List.zipWith (· + ·) u e

/-- `Σ |w_i| e_i`: a bound on `|w · (x' − x)|` when `|x'_i − x_i| ≤ e_i`. -/
def absDot : List Rat → List Rat → Rat
  | w :: ws, e :: es => qabs w * e + absDot ws es
  | _, _ => 0

/-- The gap of a row: a bound on `|y' − (w · x + b)|` for every output `y'` of the row run in
floating point on an input `x'` with `|x' − x| ≤ e`, `x` in the box `[l, u]`. It is the rounding
error of the row over the widened box `[l − e, u + e]` (`rowErr`, where `x'` lies) plus
`Σ |w_i| e_i` (the error carried in from the inputs), rounded up. It is a bound only if the row
meets the conditions of `rowErr` (`rowOk`) on the widened box, which `gaps` checks. -/
def rowGap (P : Prec) (w : List Rat) (b : Rat) (l u e : List Rat) : Rat :=
  upQ (rowErr P w b (subL l e) (addL u e) + absDot w e)

/-- The gaps of the rows of a layer. -/
def layerGap (P : Prec) (L : Layer) (l u e : List Rat) : List Rat :=
  List.zipWith (fun w b => rowGap P w b l u e) L.W L.b

/-- The gaps after ReLU: `min g (max 0 (h + g))` for a row with gap `g` whose exact value is at
most `h`. `max 0` does not increase a distance, and when `h + g ≤ 0` both the exact and the
float values are at most `0`, so ReLU gives `0` to both: no error left. -/
def reluGap (hi g : List Rat) : List Rat :=
  List.zipWith (fun h d => min d (max 0 (h + d))) hi g

/-- A gap of `0` for every input (the network as run reads the same inputs). -/
def zeros (l : List Rat) : List Rat := l.map fun _ => 0

/-- Propagation of exact intervals and gaps through the network, starting from the box `[l, u]`
of the exact values and their gaps `e`: whether every row met the conditions of its error bound
(`rowOk`, on the widened box), and the gaps of the outputs. -/
def gaps (P : Prec) : List Layer → List Rat → List Rat → List Rat → Bool × List Rat
  | [], _, _, e => (true, e)
  | [L], l, u, e => (layerOk P L (subL l e) (addL u e), layerGap P L l u e)
  | L :: Ls, l, u, e =>
    let r := gaps P Ls (relu (affLo L l u)) (relu (affHi L l u))
      (reluGap (affHi L l u) (layerGap P L l u e))
    (layerOk P L (subL l e) (addL u e) && r.1, r.2)

/-- `y` is within `g` of `z`: same lengths and `|y_k − z_k| ≤ g_k` componentwise. -/
def Near : List Rat → List Rat → List Rat → Prop
  | [], [], [] => True
  | y :: ys, z :: zs, g :: gs => y - z ≤ g ∧ z - y ≤ g ∧ Near ys zs gs
  | _, _, _ => False

/-- `a ≤ b` componentwise, with the same lengths. -/
def leAll : List Rat → List Rat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && leAll as bs
  | _, _ => false

/-! ### Tighter gaps

The gaps of `gaps`, tightened in three ways, each sound and none larger (`gapsT`):

* **Signs of the terms.** Every partial sum of a row, in any order, is a difference of a part of
  the positive terms and a part of the negative ones, so its magnitude is at most the larger of
  their two totals (`rowM`), not their sum (`rowA`): the bound on the sum's rounding error uses
  that (`rowErrT`).
* **The box of the values as run.** They lie in the widened box `[l − e, u + e]` and also in a
  box propagated as `boundsF` does (`RowOut.lo`, `RowOut.hi`); after ReLU that box starts at `0`.
  The rounding error of a row is taken over the intersection (`clampLo`, `clampHi`).
* **ReLU.** Both values after ReLU are at least `0` and at most the upper bounds of the exact and
  the run values, which bounds their distance (`reluGapT`); a row off both ways gets the gap `0`.
-/

/-- `Σ max(0, w_i l_i, w_i u_i)`: a bound on the sum of the positive parts of the products
`w_i x_i` over the box. -/
def sumPos : List Rat → List Rat → List Rat → Rat
  | w :: ws, l :: ls, u :: us => max 0 (max (w * l) (w * u)) + sumPos ws ls us
  | _, _, _ => 0

/-- `Σ max(0, −w_i l_i, −w_i u_i)`: a bound on the sum of the negative parts of the products
`w_i x_i` over the box (as positive numbers). -/
def sumNeg : List Rat → List Rat → List Rat → Rat
  | w :: ws, l :: ls, u :: us => max 0 (max (-(w * l)) (-(w * u))) + sumNeg ws ls us
  | _, _, _ => 0

/-- `M`: the larger of the totals of the positive and of the negative terms of a row (bias and
products) over the box, a bound on every partial sum of the row, in any order; at most `rowA`. -/
def rowM (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  max (sumPos w l u + max 0 b) (sumNeg w l u + max 0 (-b))

/-- `M'`: `M` for the products as rounded (each moves by at most `u' |w_i x_i| + η'`). -/
def rowM' (P : Prec) (n : Nat) (A M : Rat) : Rat :=
  M + (fmtOr P.prod A).u * A + n * (fmtOr P.prod A).eta

/-- The bound on the error of a row's sum, before the rounding of its output, with `M` in place of
`A` in the rounding of the sums: `(P − 1) M' + n P η + u' A + n η'`. At most `rowErr1A`. -/
def rowErrT1 (P : Prec) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  let n := nProd w l
  let A := rowA w b l u
  let Pa := rowP P n
  (Pa - 1) * rowM' P n A (rowM w b l u) + n * Pa * P.acc.eta + (fmtOr P.prod A).u * A +
    n * (fmtOr P.prod A).eta

/-- The bound on the error of a row: `E₁` (`rowErrT1`) and the rounding of the output, at most
`M + E₁` in magnitude: `E₁ + u'' (M + E₁) + η''`. At most `rowErr`. -/
def rowErrT (P : Prec) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  let M := rowM w b l u
  let E1 := rowErrT1 P w b l u
  E1 + (fmtOr P.out (M + E1)).u * (M + E1) + (fmtOr P.out (M + E1)).eta

/-- The conditions of `rowErrT`: those of `rowOk` with `M` in place of `A` where the bound allows
(every one of them follows from `rowOk`). -/
def rowOkT (P : Prec) (w : List Rat) (b : Rat) (l u : List Rat) : Bool :=
  let n := nProd w l
  let A := rowA w b l u
  let M := rowM w b l u
  let Fp := fmtOr P.prod A
  let E1 := rowErrT1 P w b l u
  let Fo := fmtOr P.out (M + E1)
  decide (0 ≤ P.acc.u) && decide (0 ≤ P.acc.eta) && decide (n * P.acc.u < 1) &&
    decide (0 ≤ Fp.u) && decide (0 ≤ Fp.eta) && decide (A ≤ Fp.max) &&
    decide (rowP P n * (rowM' P n A M + n * P.acc.eta) ≤ P.acc.max) &&
    decide (0 ≤ Fo.u) && decide (0 ≤ Fo.eta) && decide (M + E1 ≤ Fo.max)

/-- The lower ends of the box of the values as run: `max (l − e) f`, kept at most `u + e` so that
the box stays inside the widened one (`f`: a lower bound of the values as run). -/
def clampLo : List Rat → List Rat → List Rat → List Rat → List Rat
  | l :: ls, u :: us, e :: es, f :: fs => min (max (l - e) f) (u + e) :: clampLo ls us es fs
  | _, _, _, _ => []

/-- The upper ends of the box of the values as run: `min (u + e) f`, kept at least `l − e`
(`f`: an upper bound of the values as run). -/
def clampHi : List Rat → List Rat → List Rat → List Rat → List Rat
  | l :: ls, u :: us, e :: es, f :: fs => max (min (u + e) f) (l - e) :: clampHi ls us es fs
  | _, _, _, _ => []

/-- What one row gives (`rowT`): whether it meets its conditions, its gap, bounds on its value as
run and bounds on its exact value. -/
structure RowOut where
  /-- Whether the row meets the conditions of its error bound (`rowOkT`). -/
  ok : Bool
  /-- The gap: a bound on the distance between the value as run and the exact value. -/
  gap : Rat
  /-- A lower bound of the value as run. -/
  lo : Rat
  /-- An upper bound of the value as run. -/
  hi : Rat
  /-- A lower bound of the exact value. -/
  al : Rat
  /-- An upper bound of the exact value. -/
  ah : Rat
  deriving Repr, Inhabited

/-- One row `w`, bias `b`: the exact values in `[l, u]`, the values as run within `e` of them and
in `[bl, bh]`. With `E = rowErrT` over `[bl, bh]`: the gap `E + Σ |w_i| e_i` (rounded up), the
value as run between `dotLo + b − E` and `dotHi + b + E` over `[bl, bh]` and within the gap of
the exact range `[al, ah]`. -/
def rowT (P : Prec) (w : List Rat) (b : Rat) (l u e bl bh : List Rat) : RowOut :=
  let E := rowErrT P w b bl bh
  let al := dotLo w l u + b
  let ah := dotHi w l u + b
  let g := upQ (E + absDot w e)
  ⟨rowOkT P w b bl bh, g, max (downQ (dotLo w bl bh + b - E)) (al - g),
    min (upQ (dotHi w bl bh + b + E)) (ah + g), al, ah⟩

/-- The rows of a layer (`rowT`). -/
def layerT (P : Prec) (L : Layer) (l u e bl bh : List Rat) : List RowOut :=
  List.zipWith (fun w b => rowT P w b l u e bl bh) L.W L.b

/-- The gaps after ReLU, for rows with exact values at most `h`, values as run at most `f` and gap
`d`: `min d (min (max 0 (h + d)) (max (max 0 h) (max 0 f)))`. Both values after ReLU lie in
`[0, max (max 0 h) (max 0 f)]`; the rest is `reluGap`. -/
def reluGapT : List Rat → List Rat → List Rat → List Rat
  | h :: hs, f :: fs, d :: ds =>
    min d (min (max 0 (h + d)) (max (max 0 h) (max 0 f))) :: reluGapT hs fs ds
  | _, _, _ => []

/-- **The tighter gaps**: propagation through the network of the exact box `[l, u]`, the gaps `e`
and the box `[fl, fh]` of the values as run: whether every row met its conditions (`rowOkT`, on
the box `clampLo`, `clampHi`), and the gaps of the outputs. Start with `e = 0` and `[fl, fh] =
[l, u]` (both networks read the same inputs). -/
def gapsT (P : Prec) : List Layer → List Rat → List Rat → List Rat → List Rat → List Rat →
    Bool × List Rat
  | [], _, _, e, _, _ => (true, e)
  | [L], l, u, e, fl, fh =>
    let rs := layerT P L l u e (clampLo l u e fl) (clampHi l u e fh)
    (rs.all (·.ok), rs.map (·.gap))
  | L :: Ls, l, u, e, fl, fh =>
    let rs := layerT P L l u e (clampLo l u e fl) (clampHi l u e fh)
    let ah := rs.map (·.ah)
    let hi := rs.map (·.hi)
    let r := gapsT P Ls (relu (rs.map (·.al))) (relu ah) (reluGapT ah hi (rs.map (·.gap)))
      (relu (rs.map (·.lo))) (relu hi)
    (rs.all (·.ok) && r.1, r.2)

end NeuralNet

end Englib
