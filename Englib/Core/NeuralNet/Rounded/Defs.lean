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

/-- The precisions of a network as run (mixed precision as GPUs and other accelerators run it):
the products rounded in `prod` (`none`: exact, as tensor cores compute the products of `binary16`
or `bfloat16` numbers before summing them in `binary32`), the sums in `acc`, in any order, and each
output of a row rounded once more in `out` (`none`: kept as summed; `binary16` when the next layer
reads its inputs in that format). One format for everything: `Prec.uniform`. -/
structure Prec where
  /-- The format of the products, `none` if they are exact. -/
  prod : Option Fmt
  /-- The format of the sums (the accumulator). -/
  acc : Fmt
  /-- The format each output is rounded to, `none` if it is kept as summed. -/
  out : Option Fmt := none
  deriving Repr, Inhabited

/-- Products, sums and outputs in the one format `F`. -/
def Prec.uniform (F : Fmt) : Prec := ⟨some F, F, none⟩

/-- The format `F` if there is one, otherwise exact arithmetic (no error) up to `M`. -/
def fmtOr : Option Fmt → Rat → Fmt
  | some F, _ => F
  | none, M => ⟨0, 0, M⟩

/-- `A'`: a bound on the sum of the absolute values of the bias and the products as rounded
(`A` bounding them exactly). -/
def rowA' (P : Prec) (n : Nat) (A : Rat) : Rat :=
  (1 + (fmtOr P.prod A).u) * A + n * (fmtOr P.prod A).eta

/-- `P`: a bound on `(1 + u)^n` for the sums, from `(1 + u)^n ≤ 1 / (1 − n u)`. -/
def rowP (P : Prec) (n : Nat) : Rat := upQ (1 / (1 - n * P.acc.u))

/-- The bound on the error of the sum of a row of `n` products, before the rounding of its output,
`A` bounding `|b| + Σ |w_i x_i|`: with `u, η` of the sums and `u', η'` of the products,
`(P − 1) A' + n P η + u' A + n η'`. -/
def rowErr1A (P : Prec) (n : Nat) (A : Rat) : Rat :=
  let Pa := rowP P n
  (Pa - 1) * rowA' P n A + n * Pa * P.acc.eta + (fmtOr P.prod A).u * A +
    n * (fmtOr P.prod A).eta

/-- The bound on the error of a row of `n` products, `A` bounding `|b| + Σ |w_i x_i|`: `E₁`
(`rowErr1A`), and the rounding of the output, at most `A + E₁` in magnitude:
`E₁ + u'' (A + E₁) + η''`. -/
def rowErrA (P : Prec) (n : Nat) (A : Rat) : Rat :=
  let E1 := rowErr1A P n A
  E1 + (fmtOr P.out (A + E1)).u * (A + E1) + (fmtOr P.out (A + E1)).eta

/-- The bound on the error of a row over the box. -/
def rowErr (P : Prec) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  rowErrA P (nProd w l) (rowA w b l u)

/-- The conditions of the error bound of a row of `n` products: `u` and `eta` of each format at
least 0, `n u < 1` for the sums, and no product, partial sum or output can overflow. -/
def rowOkA (P : Prec) (n : Nat) (A : Rat) : Bool :=
  let Fp := fmtOr P.prod A
  let E1 := rowErr1A P n A
  let Fo := fmtOr P.out (A + E1)
  decide (0 ≤ P.acc.u) && decide (0 ≤ P.acc.eta) && decide (n * P.acc.u < 1) &&
    decide (0 ≤ Fp.u) && decide (0 ≤ Fp.eta) && decide (A ≤ Fp.max) &&
    decide (rowP P n * (rowA' P n A + n * P.acc.eta) ≤ P.acc.max) &&
    decide (0 ≤ Fo.u) && decide (0 ≤ Fo.eta) && decide (A + E1 ≤ Fo.max)

/-- The conditions of the error bound of a row over the box. -/
def rowOk (P : Prec) (w : List Rat) (b : Rat) (l u : List Rat) : Bool :=
  rowOkA P (nProd w l) (rowA w b l u)

/-- The lower bound of a row's rounded output over the box. -/
def rowLo (P : Prec) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  downQ (dotLo w l u + b - rowErr P w b l u)

/-- The upper bound of a row's rounded output over the box. -/
def rowHi (P : Prec) (w : List Rat) (b : Rat) (l u : List Rat) : Rat :=
  upQ (dotHi w l u + b + rowErr P w b l u)

/-- Every row of a layer meets `rowOk`. -/
def layerOk (P : Prec) (L : Layer) (l u : List Rat) : Bool :=
  (L.W.zip L.b).all fun r => rowOk P r.1 r.2 l u

/-- Lower bounds of a layer's rounded outputs. -/
def fLo (P : Prec) (L : Layer) (l u : List Rat) : List Rat :=
  List.zipWith (fun w b => rowLo P w b l u) L.W L.b

/-- Upper bounds of a layer's rounded outputs. -/
def fHi (P : Prec) (L : Layer) (l u : List Rat) : List Rat :=
  List.zipWith (fun w b => rowHi P w b l u) L.W L.b

/-- Interval propagation through the network as run: whether every row met its conditions, and
lower and upper bounds of the outputs. -/
def boundsF (P : Prec) : List Layer → List Rat → List Rat → Bool × List Rat × List Rat
  | [], l, u => (true, l, u)
  | [L], l, u => (layerOk P L l u, fLo P L l u, fHi P L l u)
  | L :: Ls, l, u =>
    let r := boundsF P Ls (relu (fLo P L l u)) (relu (fHi P L l u))
    (layerOk P L l u && r.1, r.2)

end NeuralNet

end Englib
