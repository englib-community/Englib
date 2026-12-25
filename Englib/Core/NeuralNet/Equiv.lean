/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Equiv.Defs
public import Englib.Core.NeuralNet.FloatGap

/-!
# Equivalence of two ReLU networks over a box

Two feed-forward ReLU networks of the same shape, both in exact arithmetic: a network and its
pruned copy (small weights set to `0`), its copy with weights rounded (to a floating-point format
or to a number of decimal digits), or the same network before and after an exporter's rewriting.
This module bounds the distance of their outputs at the same input, for every input `x` of a box:
`|eval net2 x − eval net1 x| ≤ g`, output by output. It is the gap of
`Englib.Core.NeuralNet.FloatGap` (a network as run against its exact twin) for any pair of
networks, without rounding.

**The method.** Layer by layer, the values `x1` of the first network lie in a box `[l1, u1]`,
those of the second, `x2`, in a box `[l2, u2]` (interval propagation, as `bounds`), and
`|x2 − x1| ≤ e` componentwise (`e = 0` for the inputs, read by both). For a row `w1, b1` of the
first network and the row `w2, b2` of the second,

`w2 · x2 + b2 − (w1 · x1 + b1) = (w2 − w1) · x1 + (b2 − b1) + w2 · (x2 − x1)`:

the first two terms lie in the range of `(w2 − w1) · x1 + (b2 − b1)` over `[l1, u1]` (at most
`Σ |w2_i − w1_i| |x1_i| + |b2 − b1|` in magnitude, and `0` when the rows are equal), the last is
at most `Σ |w2_i| e_i`. Exchanging the roles gives a second bound, with the range over `[l2, u2]`
and `Σ |w1_i| e_i`; the row's bound is the smaller (`rowDiff`, `row_diff`). ReLU does not
increase a distance, and a row at most `0` in both networks gives `0` in both (`reluGapT`,
`relu_nearT`). That is `gapsE`.

**An affine map per output** (`PLayer`): the first network may have, after each dense map, a
factor and a shift per output, `scale ⊙ (W x + b) + shift`, as a batch normalisation at inference
does. Such a layer computes the same map as the dense layer `(scale ⊙ W, scale ⊙ b + shift)`
(`PLayer.fuse`, `PLayer.affine_fuse`), so the network equals its fused network (`evalP_eq_eval`),
and a second network that is the exact fusion of the first gets the bound `0`.

## Main definitions

* `NeuralNet.PLayer`, `NeuralNet.evalP`, `NeuralNet.PLayer.fuse` (in
  `Englib.Core.NeuralNet.Equiv.Defs`): layers with an affine map per output, and their fusion.
* `NeuralNet.gapsE` (in `Englib.Core.NeuralNet.Equiv.Defs`): the bounds on the difference.

## Main statements

* `NeuralNet.eval_near_gapsE`: **two networks of the same shape give, at every input of the box,
  outputs within the propagated bounds of each other**.
* `NeuralNet.eval_near_of_cellsE`: the same on a split of the box, against claimed gaps.
* `NeuralNet.evalP_eq_eval`: a network with affine maps per output equals its fused network.
* `NeuralNet.evalP_near_of_cellsE`: the bound for a first network with affine maps per output.

## Implementation notes

Both networks are in exact arithmetic (for a network as run in floating point or in integers,
see `Englib.Core.NeuralNet.FloatGap` and `Englib.Core.NeuralNet.QuantGap`; the distances add by
the triangle inequality). The two networks must have the same shape: as many layers, and layers
of the same sizes (`sameRows`); networks of different hidden widths (a distilled network, a
pruned network with its zero rows removed) are not covered: pad the smaller with zero rows and
columns. The bound is by intervals, so it grows with the depth (by about `Σ |w_i|` per layer) and
with the width of the box; splitting the box tightens it. The gaps are absolute, componentwise.

## Tags

neural network, ReLU, equivalence, pruning, rounding of weights, batch normalisation, fusion

## Summary

- Contents: the distance between the outputs of two ReLU networks of the same shape at the same
  input; layers with an affine map per output (batch normalisation) and their fusion
- Results: **every input in a box gives, through two networks of the same shape, outputs within
  the propagated bounds of each other**; a network equals its fused network
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-! ### Fusion of an affine map per output -/

/-- A row multiplied by a factor gives the dot product multiplied by it. -/
lemma dot_map_mul (s : ℚ) : ∀ (row x : List ℚ), dot (row.map (s * ·)) x = s * dot row x
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | w :: ws, x :: xs => by
    have ih := dot_map_mul s ws xs
    simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

/-- The rows of `scaleL`: each output is multiplied by its factor. -/
lemma zipWith_scale (x : List ℚ) : ∀ (s : List ℚ) (W : List (List ℚ)) (b : List ℚ),
    List.zipWith (fun row bi => dot row x + bi)
      (List.zipWith (fun si row => row.map (si * ·)) s W) (List.zipWith (· * ·) s b) =
    List.zipWith (· * ·) s (List.zipWith (fun row bi => dot row x + bi) W b)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | si :: s, w :: W, bi :: b => by
    simp only [List.zipWith_cons_cons, zipWith_scale x s W b, dot_map_mul, mul_add]

/-- The rows of `shiftL`: each output gets its number added. -/
lemma zipWith_shift (x : List ℚ) : ∀ (W : List (List ℚ)) (b t : List ℚ),
    List.zipWith (fun row bi => dot row x + bi) W (List.zipWith (· + ·) b t) =
    List.zipWith (· + ·) (List.zipWith (fun row bi => dot row x + bi) W b) t
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | w :: W, bi :: b, ti :: t => by
    simp only [List.zipWith_cons_cons, zipWith_shift x W b t, add_assoc]

/-- `scaleL` multiplies each output of the layer by its factor. -/
theorem affine_scaleL (s : List ℚ) (L : Layer) (x : List ℚ) :
    affine (scaleL s L) x = List.zipWith (· * ·) s (affine L x) :=
  zipWith_scale x s L.W L.b

/-- `shiftL` adds its number to each output of the layer. -/
theorem affine_shiftL (t : List ℚ) (L : Layer) (x : List ℚ) :
    affine (shiftL t L) x = List.zipWith (· + ·) (affine L x) t :=
  zipWith_shift x L.W L.b t

/-- **Fusion is exact**: the fused dense layer computes the map of the layer with its affine map
per output, `scale ⊙ (W x + b) + shift`, at every input. -/
theorem PLayer.affine_fuse (L : PLayer) (x : List ℚ) : affine L.fuse x = L.apply x := by
  rcases L with ⟨W, b, _ | s, _ | t⟩ <;>
    simp [PLayer.fuse, PLayer.apply, postMap, PLayer.dense, affine_scaleL, affine_shiftL]

/-- **A network with affine maps per output equals its fused network**, at every input. -/
theorem evalP_eq_eval : ∀ (net : List PLayer) (x : List ℚ),
    evalP net x = eval (net.map PLayer.fuse) x
  | [], _ => rfl
  | [L], x => by simp [evalP, eval, PLayer.affine_fuse]
  | L :: L' :: Ls, x => by
    have ih := evalP_eq_eval (L' :: Ls) (relu (L.apply x))
    simp only [List.map_cons] at ih
    simp only [evalP, eval, List.map_cons, PLayer.affine_fuse, ih]

/-! ### The difference of two networks -/

/-- **The difference of two rows**: `x1` in `[l1, u1]`, `x2` in `[l2, u2]` and within `e` of
`x1`, rows of the same length: the two values differ by at most `rowDiff`. -/
theorem row_diff {w1 w2 l1 u1 l2 u2 e x1 x2 : List ℚ} (b1 b2 : ℚ) (h1 : InBox l1 u1 x1)
    (h2 : InBox l2 u2 x2) (hn : Near x2 x1 e) (hlen : w1.length = w2.length) :
    dot w2 x2 + b2 - (dot w1 x1 + b1) ≤ rowDiff w1 b1 w2 b2 l1 u1 l2 u2 e ∧
    dot w1 x1 + b1 - (dot w2 x2 + b2) ≤ rowDiff w1 b1 w2 b2 l1 u1 l2 u2 e := by
  have d1 := dot_mem (subL w2 w1) l1 u1 x1 h1
  have d2 := dot_mem (subL w2 w1) l2 u2 x2 h2
  rw [dot_subL w2 w1 x1 hlen.symm] at d1
  rw [dot_subL w2 w1 x2 hlen.symm] at d2
  have a1 := abs_sub_le_iff.1 (dot_sub_le w2 x2 x1 e hn)
  have a2 := abs_sub_le_iff.1 (dot_sub_le w1 x2 x1 e hn)
  have m1 := le_max_left (dotHi (subL w2 w1) l1 u1 + (b2 - b1))
    (-(dotLo (subL w2 w1) l1 u1 + (b2 - b1)))
  have m2 := le_max_right (dotHi (subL w2 w1) l1 u1 + (b2 - b1))
    (-(dotLo (subL w2 w1) l1 u1 + (b2 - b1)))
  have m3 := le_max_left (dotHi (subL w2 w1) l2 u2 + (b2 - b1))
    (-(dotLo (subL w2 w1) l2 u2 + (b2 - b1)))
  have m4 := le_max_right (dotHi (subL w2 w1) l2 u2 + (b2 - b1))
    (-(dotLo (subL w2 w1) l2 u2 + (b2 - b1)))
  simp only [rowDiff, le_min_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [d1.1, d1.2, d2.1, d2.2, a1.1, a1.2, a2.1, a2.2]

/-- The rows of two layers of the same shape stay within `rowsDiff` of each other. -/
lemma rows_diff {l1 u1 l2 u2 e x1 x2 : List ℚ} (h1 : InBox l1 u1 x1) (h2 : InBox l2 u2 x2)
    (hn : Near x2 x1 e) : ∀ (W1 : List (List ℚ)) (B1 : List ℚ) (W2 : List (List ℚ))
    (B2 : List ℚ), sameRows W1 B1 W2 B2 = true →
    Near (List.zipWith (fun row bi => dot row x2 + bi) W2 B2)
      (List.zipWith (fun row bi => dot row x1 + bi) W1 B1) (rowsDiff W1 B1 W2 B2 l1 u1 l2 u2 e)
  | w1 :: W1, b1 :: B1, w2 :: W2, b2 :: B2, hs => by
    simp only [sameRows, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨c1, c2⟩ := row_diff b1 b2 h1 h2 hn hs.1
    exact ⟨c1, c2, rows_diff h1 h2 hn W1 B1 W2 B2 hs.2⟩
  | [], [], [], [], _ => trivial
  | [], _ :: _, _, _, hs | [], [], _ :: _, _, hs | [], [], [], _ :: _, hs
  | _ :: _, [], _, _, hs | _ :: _, _ :: _, [], _, hs | _ :: _, _ :: _, _ :: _, [], hs => by
    simp [sameRows] at hs

/-- **Two layers of the same shape stay within `layerDiff` of each other** (before ReLU). -/
theorem layer_diff (L1 L2 : Layer) {l1 u1 l2 u2 e x1 x2 : List ℚ} (h1 : InBox l1 u1 x1)
    (h2 : InBox l2 u2 x2) (hn : Near x2 x1 e) (hs : sameRows L1.W L1.b L2.W L2.b = true) :
    Near (affine L2 x2) (affine L1 x1) (layerDiff L1 L2 l1 u1 l2 u2 e) :=
  rows_diff h1 h2 hn L1.W L1.b L2.W L2.b hs

/-- **Two networks of the same shape give, at every input of the box, outputs within the
propagated bounds of each other**: if `x1` lies in `[l1, u1]`, `x2` in `[l2, u2]` and within `e`
of `x1`, and the shapes agree (`(gapsE …).1`), then `eval net2 x2` is within `(gapsE …).2` of
`eval net1 x1`, output by output. -/
theorem eval_near_gapsE : ∀ (net1 net2 : List Layer) {l1 u1 l2 u2 e x1 x2 : List ℚ},
    (gapsE net1 net2 l1 u1 l2 u2 e).1 = true → InBox l1 u1 x1 → InBox l2 u2 x2 → Near x2 x1 e →
    Near (eval net2 x2) (eval net1 x1) (gapsE net1 net2 l1 u1 l2 u2 e).2
  | [], [], _, _, _, _, _, _, _, _, _, _, hn => hn
  | [L1], [L2], _, _, _, _, _, _, _, hok, h1, h2, hn => layer_diff L1 L2 h1 h2 hn hok
  | L1 :: L1' :: Ls1, L2 :: L2' :: Ls2, _, _, _, _, _, _, _, hok, h1, h2, hn => by
    simp only [gapsE, Bool.and_eq_true] at hok ⊢
    exact eval_near_gapsE (L1' :: Ls1) (L2' :: Ls2) hok.2 (relu_mem (affine_mem L1 h1))
      (relu_mem (affine_mem L2 h2))
      (relu_nearT (affine_mem L1 h1) (affine_mem L2 h2) (layer_diff L1 L2 h1 h2 hn hok.1))
  | [], _ :: _, _, _, _, _, _, _, _, hok, _, _, _ | _ :: _, [], _, _, _, _, _, _, _, hok, _, _, _
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, hok, _, _, _
  | _ :: _ :: _, [_], _, _, _, _, _, _, _, hok, _, _, _ => by
    simp [gapsE] at hok

/-- **Equivalence by cells**: if on every cell of the split box the two networks have the same
shape and the propagated bounds on their difference are at most the claimed `G`, every input `x`
of the box gives outputs of the two networks within `G` of each other. -/
theorem eval_near_of_cellsE (net1 net2 : List Layer) {l u G : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (gapsE net1 net2 c.1 c.2 c.1 c.2 (zeros c.1)).1 = true ∧
      leAll (gapsE net1 net2 c.1 c.2 c.1 c.2 (zeros c.1)).2 G = true)
    {x : List ℚ} (hx : InBox l u x) : Near (eval net2 x) (eval net1 x) G := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact (eval_near_gapsE net1 net2 (h c hc).1 hcx hcx (near_zeros hcx)).mono (h c hc).2

/-- **Equivalence by cells, the first network with affine maps per output**: the check of
`eval_near_of_cellsE` on the fused first network bounds the distance of the second network to
the first as given (`evalP`: each affine map per output applied after its dense map). -/
theorem evalP_near_of_cellsE (net1 : List PLayer) (net2 : List Layer) {l u G : List ℚ}
    {ks : List ℕ} (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks,
      (gapsE (net1.map PLayer.fuse) net2 c.1 c.2 c.1 c.2 (zeros c.1)).1 = true ∧
      leAll (gapsE (net1.map PLayer.fuse) net2 c.1 c.2 c.1 c.2 (zeros c.1)).2 G = true)
    {x : List ℚ} (hx : InBox l u x) : Near (eval net2 x) (evalP net1 x) G := by
  rw [evalP_eq_eval]
  exact eval_near_of_cellsE _ net2 hlen hk h hx

/-- The range of the dot product with the difference of a row and itself is `0`. -/
lemma dot_subL_self : ∀ (w l u : List ℚ),
    dotHi (subL w w) l u = 0 ∧ dotLo (subL w w) l u = 0
  | [], _, _ => by simp [subL, dotHi, dotLo]
  | _ :: _, [], _ => by simp [subL, dotHi, dotLo]
  | _ :: _, _ :: _, [] => by simp [subL, dotHi, dotLo]
  | a :: w, _ :: l, _ :: u => by
    have ih := dot_subL_self w l u
    simp only [subL] at ih
    simp only [subL, List.zipWith_cons_cons, dotHi, dotLo, sub_self, zero_mul, le_refl,
      ↓reduceIte, zero_add]
    exact ih

/-- Nothing is carried in from inputs at distance `0`. -/
lemma absDot_zeros : ∀ (w l : List ℚ), absDot w (zeros l) = 0
  | [], _ => by simp [absDot]
  | _ :: _, [] => by simp [absDot, zeros]
  | a :: w, _ :: l => by
    have ih := absDot_zeros w l
    simp only [zeros] at ih
    simp only [zeros, List.map_cons, absDot, mul_zero, zero_add]
    exact ih

/-- **A row is within `0` of itself**: the bound of a row against an equal row, both reading the
same inputs (distance `0`), is exactly `0`, whatever the box. So a first layer equal in both
networks (as after an exact fusion) adds nothing to the difference. -/
theorem rowDiff_self (w : List ℚ) (b : ℚ) (l u : List ℚ) :
    rowDiff w b w b l u l u (zeros l) = 0 := by
  simp [rowDiff, (dot_subL_self w l u).1, (dot_subL_self w l u).2, absDot_zeros w l]

end NeuralNet

end Englib
