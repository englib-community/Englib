/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Defs
public import Englib.Core.Float.Defs

/-!
# Feed-forward ReLU networks in floating point: definitions

The definitions of `Englib.Core.NeuralNet.Rounded` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (Fmt qabs upQ downQ)

/-- A bound on `Σ |w_i x_i|` over the box: `Σ max (|w_i l_i|, |w_i u_i|)`. -/
def sumAbs : List Rat → List Rat → List Rat → Rat
  | w :: ws, l :: ls, u :: us => max (qabs (w * l)) (qabs (w * u)) + sumAbs ws ls us
  | _, _, _ => 0

/-- The number of products in a row: `min` of the lengths of the row and the input. -/
def nProd (w l : List Rat) : Nat := min w.length l.length

/-- `A`: a bound on `|b| + Σ |w_i x_i|` over the box. -/
def rowA (w : List Rat) (b : Rat) (l u : List Rat) : Rat := sumAbs w l u + qabs b

/-- `P`: a bound on `(1 + u)^n`, from `(1 + u)^n ≤ 1 / (1 − n u)`. -/
def rowP (F : Fmt) (n : Nat) : Rat := upQ (1 / (1 - n * F.u))

/-- `A'`: a bound on the sum of the absolute values of the bias and the rounded products. -/
def rowA' (F : Fmt) (n : Nat) (A : Rat) : Rat := (1 + F.u) * A + n * F.eta

/-- The conditions of the error bound of a row: `u` and `eta` at least 0, `n u < 1`, and no
product or partial sum overflows. -/
def rowOk (F : Fmt) (w : List Rat) (b : Rat) (l u : List Rat) : Bool :=
  let n := nProd w l
  let A := rowA w b l u
  decide (0 ≤ F.u) && decide (0 ≤ F.eta) && decide (n * F.u < 1) && decide (A ≤ F.max) &&
    decide (rowP F n * (rowA' F n A + n * F.eta) ≤ F.max)

/-- The bound on the rounding error of a row: `(P − 1) A' + n P eta + u A + n eta`. -/
def rowErr (F : Fmt) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  let n := nProd w l
  let A := rowA w b l u
  let P := rowP F n
  (P - 1) * rowA' F n A + n * P * F.eta + F.u * A + n * F.eta

/-- The lower bound of a row's rounded output over the box. -/
def rowLo (F : Fmt) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  downQ (dotLo w l u + b - rowErr F w b l u)

/-- The upper bound of a row's rounded output over the box. -/
def rowHi (F : Fmt) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  upQ (dotHi w l u + b + rowErr F w b l u)

/-- Every row of a layer meets `rowOk`. -/
def layerOk (F : Fmt) (L : Layer) (l u : List Rat) : Bool :=
  (L.W.zip L.b).all fun r => rowOk F r.1 r.2 l u

/-- Lower bounds of a layer's rounded outputs. -/
def fLo (F : Fmt) (L : Layer) (l u : List Rat) : List Rat :=
  List.zipWith (fun w b => rowLo F w b l u) L.W L.b

/-- Upper bounds of a layer's rounded outputs. -/
def fHi (F : Fmt) (L : Layer) (l u : List Rat) : List Rat :=
  List.zipWith (fun w b => rowHi F w b l u) L.W L.b

/-- Interval propagation through the network in floating point: whether every row met its
conditions, and lower and upper bounds of the outputs. -/
def boundsF (F : Fmt) : List Layer → List Rat → List Rat → Bool × List Rat × List Rat
  | [], l, u => (true, l, u)
  | [L], l, u => (layerOk F L l u, fLo F L l u, fHi F L l u)
  | L :: Ls, l, u =>
    let r := boundsF F Ls (relu (fLo F L l u)) (relu (fHi F L l u))
    (layerOk F L l u && r.1, r.2)

end NeuralNet

end Englib
