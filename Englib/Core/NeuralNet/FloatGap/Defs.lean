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
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (qabs upQ)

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

end NeuralNet

end Englib
