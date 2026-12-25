/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.FloatGap.Defs

/-!
# Equivalence of two ReLU networks over a box: definitions

The definitions of `Englib.Core.NeuralNet.Equiv` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib: layers with an affine map per output
after the dense map (`PLayer`), their fusion into dense layers (`PLayer.fuse`), and the bounds
`gapsE` on the difference of the outputs of two networks.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- A dense layer followed by an affine map per output: `x ↦ scale ⊙ (W x + b) + shift`
(componentwise product and sum), as a batch normalisation at inference does after a dense layer
(`scale = γ / √(σ² + ε)`, `shift = β − scale · μ`, given here as exact rationals). Without
`scale` there is no scaling, without `shift` no shift. -/
structure PLayer where
  /-- The weights, one row per output. -/
  W : List (List Rat)
  /-- The biases, one per output. -/
  b : List Rat
  /-- The factor of each output, if any. -/
  scale : Option (List Rat) := none
  /-- The number added to each output after the scaling, if any. -/
  shift : Option (List Rat) := none
  deriving Repr, Inhabited

/-- The dense part of a layer: `x ↦ W x + b`. -/
def PLayer.dense (L : PLayer) : Layer := ⟨L.W, L.b⟩

/-- The affine map per output: `z ↦ scale ⊙ z + shift` (the shorter length is used; a missing
`scale` or `shift` changes nothing). -/
def postMap (scale shift : Option (List Rat)) (z : List Rat) : List Rat :=
  let z1 := match scale with
    | none => z
    | some s => List.zipWith (· * ·) s z
  match shift with
  | none => z1
  | some t => List.zipWith (· + ·) z1 t

/-- The map of a layer: `x ↦ scale ⊙ (W x + b) + shift`. -/
def PLayer.apply (L : PLayer) (x : List Rat) : List Rat :=
  postMap L.scale L.shift (affine L.dense x)

/-- The output of a network of such layers: each layer's map (`PLayer.apply`), with `relu`
between the layers (after the affine map per output), none after the last. -/
def evalP : List PLayer → List Rat → List Rat
  | [], x => x
  | [L], x => L.apply x
  | L :: Ls, x => evalP Ls (relu (L.apply x))

/-- A dense layer with each output multiplied by a factor: row `i` of `W` and `b_i` times
`s_i`. -/
def scaleL (s : List Rat) (L : Layer) : Layer :=
  ⟨List.zipWith (fun si row => row.map (si * ·)) s L.W, List.zipWith (· * ·) s L.b⟩

/-- A dense layer with a number added to each output: `b_i + t_i`. -/
def shiftL (t : List Rat) (L : Layer) : Layer := ⟨L.W, List.zipWith (· + ·) L.b t⟩

/-- **Fusion**: the dense layer that computes the same map as the layer with its affine map per
output, `(scale ⊙ W) x + (scale ⊙ b + shift)` (`PLayer.affine_fuse`). -/
def PLayer.fuse (L : PLayer) : Layer :=
  let L1 := match L.scale with
    | none => L.dense
    | some s => scaleL s L.dense
  match L.shift with
  | none => L1
  | some t => shiftL t L1

/-- The bound on the difference of two rows: `w1, b1` read `x1` in `[l1, u1]`, `w2, b2` read
`x2` in `[l2, u2]`, with `|x2 − x1| ≤ e`. Since
`w2 · x2 + b2 − (w1 · x1 + b1) = (w2 − w1) · x1 + (b2 − b1) + w2 · (x2 − x1)`, the difference
is at most `max(hi, −lo) + Σ |w2_i| e_i` in magnitude, with `[lo, hi]` the range of
`(w2 − w1) · x1 + (b2 − b1)` over `[l1, u1]` (at most `Σ |w2_i − w1_i| |x1_i| + |b2 − b1|`).
The same with the roles exchanged, `(w2 − w1) · x2 + (b2 − b1) + w1 · (x2 − x1)`, gives a
second bound; the row's bound is the smaller. It needs rows of the same length
(`sameRows`). -/
def rowDiff (w1 : List Rat) (b1 : Rat) (w2 : List Rat) (b2 : Rat) (l1 u1 l2 u2 e : List Rat) :
    Rat :=
  let d := subL w2 w1
  let c := b2 - b1
  min (max (dotHi d l1 u1 + c) (-(dotLo d l1 u1 + c)) + absDot w2 e)
    (max (dotHi d l2 u2 + c) (-(dotLo d l2 u2 + c)) + absDot w1 e)

/-- The bounds `rowDiff` of the rows of two layers, row by row. -/
def rowsDiff : List (List Rat) → List Rat → List (List Rat) → List Rat → List Rat → List Rat →
    List Rat → List Rat → List Rat → List Rat
  | w1 :: W1, b1 :: B1, w2 :: W2, b2 :: B2, l1, u1, l2, u2, e =>
    rowDiff w1 b1 w2 b2 l1 u1 l2 u2 e :: rowsDiff W1 B1 W2 B2 l1 u1 l2 u2 e
  | _, _, _, _, _, _, _, _, _ => []

/-- The bounds on the difference of the outputs of two layers (`rowDiff`, before ReLU). -/
def layerDiff (L1 L2 : Layer) (l1 u1 l2 u2 e : List Rat) : List Rat :=
  rowsDiff L1.W L1.b L2.W L2.b l1 u1 l2 u2 e

/-- Two layers have the same shape: as many rows and biases in both, and rows of the same
length, pairwise. -/
def sameRows : List (List Rat) → List Rat → List (List Rat) → List Rat → Bool
  | w1 :: W1, _ :: B1, w2 :: W2, _ :: B2 => w1.length == w2.length && sameRows W1 B1 W2 B2
  | [], [], [], [] => true
  | _, _, _, _ => false

/-- **The bounds on the difference of two networks**: propagation, layer by layer, of the box
`[l1, u1]` of the values of the first network, the box `[l2, u2]` of those of the second
(interval propagation, as `bounds`) and a bound `e` on their distance: whether the two networks
have the same shape (as many layers, `sameRows` for each pair), and the bounds on the difference
of the outputs. A layer's bounds are `layerDiff`; after ReLU they become `reluGapT`: ReLU does
not increase a distance, and a row at most `0` in both networks gives `0` in both. Start with
`e = 0` and the same box for both (both networks read the same inputs). -/
def gapsE : List Layer → List Layer → List Rat → List Rat → List Rat → List Rat → List Rat →
    Bool × List Rat
  | [], [], _, _, _, _, e => (true, e)
  | [L1], [L2], l1, u1, l2, u2, e =>
    (sameRows L1.W L1.b L2.W L2.b, layerDiff L1 L2 l1 u1 l2 u2 e)
  | L1 :: Ls1, L2 :: Ls2, l1, u1, l2, u2, e =>
    let h1 := affHi L1 l1 u1
    let h2 := affHi L2 l2 u2
    let r := gapsE Ls1 Ls2 (relu (affLo L1 l1 u1)) (relu h1) (relu (affLo L2 l2 u2)) (relu h2)
      (reluGapT h1 h2 (layerDiff L1 L2 l1 u1 l2 u2 e))
    (sameRows L1.W L1.b L2.W L2.b && r.1, r.2)
  | _, _, _, _, _, _, _ => (false, [])

end NeuralNet

end Englib
