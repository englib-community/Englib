/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.FloatGap.Defs
public import Englib.Core.NeuralNet.Rounded

/-!
# The gap between a ReLU network run in floating point and in exact arithmetic

`Englib.Core.NeuralNet.Rounded` bounds the outputs of a network **as run** in floating point,
and `Englib.Core.NeuralNet` those of its exact twin. Neither says how far apart the two are at
the same input: a property proved of the exact network (by `relu-proof`, say) carries over to
the deployed one only within that distance. This module bounds it: for every input `x` of a box,
every output `y'` of the network run in floating point at `x` (`EvalF`: every rounding the model
of `Rounded` allows, every order of the sums) and the exact output `y = eval net x`,
`|y'_k − y_k| ≤ g_k` for each output `k`.

**The method.** Layer by layer, the exact values `x` lie in an interval `[l, u]` (interval
propagation, as `bounds`) and the values as run, `x'`, within `e` of them: `|x' − x| ≤ e`
componentwise (`e = 0` for the inputs, read by both). So `x'` lies in the widened box
`[l − e, u + e]`, where the rounding error of a row is at most `rowErr` (`neuron_err`); the error
carried in from the inputs is at most `Σ |w_i| e_i` (`dot_sub_le`). Their sum, rounded up, is the
row's gap (`rowGap`). ReLU does not increase a distance (`max 0` is 1-Lipschitz), and a row whose
exact value is at most `h` with `h + g ≤ 0` has `0` for both values after ReLU: its gap becomes
`min g (max 0 (h + g))` (`reluGap`, `relu_near`).

## Main definitions

* `NeuralNet.gaps`: the propagated gaps, with the conditions of the error bounds.
* `NeuralNet.Near`: `|y_k − z_k| ≤ g_k` for every `k`, with the same lengths.

## Main statements

* `NeuralNet.evalF_near_gaps`: **every input in the box gives, run in floating point, outputs
  within the propagated gaps of the exact outputs at the same input**.
* `NeuralNet.evalF_near_of_cells`: the same on a split of the box, against claimed gaps.

## Implementation notes

The model of floating point is that of `Englib.Core.NeuralNet.Rounded` (rounding to nearest
with relative error `u` and absolute error `eta`, sums in any order, mixed precision); the
inputs are the same numbers for both networks (an input that is not a number of the format is
rounded before the network runs: that rounding is not covered, put the rounded input in the
box). The gaps are absolute, componentwise; no relative or normwise form is given. The bound
grows with the depth: each layer multiplies the gaps by about `Σ |w_i|`.

## Tags

neural network, ReLU, floating point, rounding error, IEEE 754, forward error, exact arithmetic

## Summary

- Contents: the distance between a ReLU network run in floating point and its exact twin, at
  the same input
- Results: **every input in a box gives, in floating point, outputs within the propagated gaps
  of the exact outputs**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (Fmt Rounds TSum abs_sum_le pow_le_inv rounded qabs upQ qabs_eq
  le_upQ)

/-- An input within `e` of a point of the box `[l, u]` lies in the widened box
`[l − e, u + e]`. -/
lemma inBox_widen : ∀ {l u x a e : List ℚ}, InBox l u x → Near a x e →
    InBox (subL l e) (addL u e) a
  | [], [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, ⟨hl, hu, h⟩, ⟨h1, h2, h'⟩ =>
    ⟨by linarith, by linarith, inBox_widen h h'⟩

/-- **The error carried in from the inputs**: inputs within `e` of each other give dot products
within `Σ |w_i| e_i`. -/
lemma dot_sub_le : ∀ (w a x e : List ℚ), Near a x e → |dot w a - dot w x| ≤ absDot w e
  | [], _, _, _, _ => by simp [dot, absDot]
  | _ :: _, [], [], [], _ => by simp [dot, absDot]
  | w :: ws, a :: as, x :: xs, e :: es, ⟨h1, h2, h⟩ => by
    have ih := dot_sub_le ws as xs es h
    have hd : ∀ v vs, dot (w :: ws) (v :: vs) = w * v + dot ws vs := fun _ _ => by simp [dot]
    rw [hd, hd]
    simp only [absDot, qabs_eq]
    have hw : |w * a - w * x| ≤ |w| * e := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨h1, h2⟩) (abs_nonneg w)
    have q : w * a + dot ws as - (w * x + dot ws xs) =
        (w * a - w * x) + (dot ws as - dot ws xs) := by ring
    rw [q]
    exact (abs_add_le _ _).trans (add_le_add hw ih)

/-- **One row: its gap.** An input `a` within `e` of an input `x` of the box gives, run in
floating point, an output within `rowGap` of the exact value at `x`. -/
theorem row_near {P : Prec} {w l u e x a : List ℚ} {b y : ℚ} (hx : InBox l u x)
    (hn : Near a x e) (hok : rowOk P w b (subL l e) (addL u e) = true)
    (hy : Neuron P w a b y) :
    y - (dot w x + b) ≤ rowGap P w b l u e ∧ dot w x + b - y ≤ rowGap P w b l u e := by
  have h1 := neuron_err (inBox_widen hx hn) hok hy
  have h2 := dot_sub_le w a x e hn
  have h3 := le_upQ (rowErr P w b (subL l e) (addL u e) + absDot w e)
  have q : y - (dot w x + b) = (y - (b + dot w a)) + (dot w a - dot w x) := by ring
  have h4 : |y - (dot w x + b)| ≤ rowGap P w b l u e := by
    unfold rowGap
    rw [q]
    exact (abs_add_le _ _).trans (by linarith)
  exact abs_sub_le_iff.1 h4

/-- The rows of a layer: their gaps. -/
lemma rows_near {P : Prec} {l u e x a : List ℚ} (hx : InBox l u x) (hn : Near a x e) :
    ∀ (W : List (List ℚ)) (b y : List ℚ),
    ((W.zip b).all fun r => rowOk P r.1 r.2 (subL l e) (addL u e)) = true →
    List.Forall₂ (fun (r : List ℚ × ℚ) yi => Neuron P r.1 a r.2 yi) (W.zip b) y →
    Near y (List.zipWith (fun row bi => dot row x + bi) W b)
      (List.zipWith (fun w b => rowGap P w b l u e) W b)
  | [], _, y, _, h => by cases h; simp [Near]
  | _ :: _, [], y, _, h => by cases h; simp [Near]
  | w :: W, bi :: b, y, hok, h => by
    cases h with
    | cons hy h =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok
      obtain ⟨c1, c2⟩ := row_near hx hn hok.1 hy
      exact ⟨c1, c2, rows_near hx hn W b _ hok.2 h⟩

/-- **A layer, as run, stays within its gaps of the exact layer.** -/
theorem layer_near {P : Prec} (L : Layer) {l u e x a z : List ℚ} (hx : InBox l u x)
    (hn : Near a x e) (hok : layerOk P L (subL l e) (addL u e) = true) (hz : LayerF P L a z) :
    Near z (affine L x) (layerGap P L l u e) :=
  rows_near hx hn L.W L.b z hok hz

/-- ReLU on one value: the distance after `max 0` is at most `g` and at most `max 0 (h + g)`
if the exact value is at most `h`. -/
lemma relu_gap_le {z h a g : ℚ} (hz : z ≤ h) (h1 : a - z ≤ g) (h2 : z - a ≤ g) :
    max 0 a - max 0 z ≤ min g (max 0 (h + g)) ∧ max 0 z - max 0 a ≤ min g (max 0 (h + g)) := by
  refine ⟨le_min ?_ ?_, le_min ?_ ?_⟩ <;> (simp only [max_def]; split_ifs <;> linarith)

/-- **ReLU keeps the gaps**, and removes them where the exact value and its gap stay below `0`
(`reluGap`). -/
lemma relu_near : ∀ {lo hi z a g : List ℚ}, InBox lo hi z → Near a z g →
    Near (relu a) (relu z) (reluGap hi g)
  | [], [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, ⟨_, hz, hb⟩, ⟨h1, h2, hn⟩ => by
    obtain ⟨c1, c2⟩ := relu_gap_le hz h1 h2
    exact ⟨c1, c2, relu_near hb hn⟩

/-- **Every input in the box gives, run in floating point, outputs within the propagated gaps of
the exact outputs**: if `x` lies in `[l, u]`, the input `a` as run is within `e` of `x`, and every
row met its conditions, every output `y` of the network as run at `a` (`EvalF`, any rounding of
the model, any order of the sums) is within `(gaps P net l u e).2` of `eval net x`. -/
theorem evalF_near_gaps (P : Prec) : ∀ (net : List Layer) {l u e x a y : List ℚ},
    (gaps P net l u e).1 = true → InBox l u x → Near a x e → EvalF P net a y →
    Near y (eval net x) (gaps P net l u e).2
  | [], _, _, _, _, _, _, _, _, hn, hy => by simp only [EvalF] at hy; subst hy; exact hn
  | [L], _, _, _, _, _, _, hok, hx, hn, hy => layer_near L hx hn hok hy
  | L :: L' :: Ls, _, _, _, _, _, _, hok, hx, hn, hy => by
    simp only [gaps, Bool.and_eq_true] at hok ⊢
    obtain ⟨z, hz, hy⟩ := hy
    exact evalF_near_gaps P (L' :: Ls) hok.2 (relu_mem (affine_mem L hx))
      (relu_near (affine_mem L hx) (layer_near L hx hn hok.1 hz)) hy

/-- An input is within `0` of itself. -/
lemma near_zeros : ∀ {l u x : List ℚ}, InBox l u x → Near x x (zeros l)
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩ => ⟨by simp, by simp, near_zeros h⟩

/-- Larger gaps: `leAll g G` and `Near y z g` give `Near y z G`. -/
theorem Near.mono : ∀ {y z g G : List ℚ}, Near y z g → leAll g G = true → Near y z G
  | [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨h1, h2, h⟩, hG => by
    simp only [leAll, Bool.and_eq_true, decide_eq_true_eq] at hG
    exact ⟨h1.trans hG.1, h2.trans hG.1, Near.mono h hG.2⟩

/-- `Near` componentwise: `|y_k − z_k| ≤ g_k` for every index `k` (`getD` gives `0` past the
end, where it says nothing). -/
theorem Near.abs_sub_le : ∀ {y z g : List ℚ}, Near y z g →
    ∀ k, |y.getD k 0 - z.getD k 0| ≤ g.getD k 0
  | [], [], [], _, _ => by simp
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2, _⟩, 0 => by simpa using abs_sub_le_iff.2 ⟨h1, h2⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩, k + 1 => by simpa using Near.abs_sub_le h k

/-- `Near` keeps the lengths: `y`, `z` and `g` have the same length. -/
theorem Near.length : ∀ {y z g : List ℚ}, Near y z g → y.length = z.length ∧ z.length = g.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [(Near.length h).1, (Near.length h).2]

/-- **Gaps by cells**: if on every cell of the split box every row meets its conditions and the
propagated gaps are at most the claimed `G`, every input `x` of the box gives, run in floating
point, outputs within `G` of the exact outputs at `x`. -/
theorem evalF_near_of_cells (P : Prec) (net : List Layer) {l u G : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (gaps P net c.1 c.2 (zeros c.1)).1 = true ∧
      leAll (gaps P net c.1 c.2 (zeros c.1)).2 G = true)
    {x y : List ℚ} (hx : InBox l u x) (hy : EvalF P net x y) : Near y (eval net x) G := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact (evalF_near_gaps P net (h c hc).1 hcx (near_zeros hcx) hy).mono (h c hc).2

end NeuralNet

end Englib
