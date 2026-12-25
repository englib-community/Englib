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
`min g (max 0 (h + g))` (`reluGap`, `relu_near`). That is `gaps`.

**Tighter gaps** (`gapsT`, what the checker computes), each step at most that of `gaps`:
* every partial sum of a row, in any order, is a part of its positive terms less a part of its
  negative ones, so it is at most the larger of their totals `M` (`rowM`) in magnitude, where
  `rowErr` uses their sum `A`: the rounding of the sums is bounded with `M` (`tsum_errPN`,
  `neuron_errT`). With weights of both signs this is the main gain (about a quarter of the gap
  on a random network);
* the values as run also lie in a box propagated as `boundsF` does, `0` at least after ReLU; the
  rounding error is taken over its intersection with the widened box (`clampLo`, `clampHi`,
  `inBox_clamp`);
* after ReLU both values lie in `[0, max(h, f, 0)]`, `f` an upper bound of the value as run, which
  bounds their distance (`reluGapT`, `relu_nearT`): `0` for a row off both ways.

## Main definitions

* `NeuralNet.gaps`: the propagated gaps, with the conditions of the error bounds.
* `NeuralNet.gapsT` (in `Englib.Core.NeuralNet.FloatGap.Defs`): the tighter gaps.
* `NeuralNet.Near`: `|y_k − z_k| ≤ g_k` for every `k`, with the same lengths.

## Main statements

* `NeuralNet.evalF_near_gaps`: **every input in the box gives, run in floating point, outputs
  within the propagated gaps of the exact outputs at the same input**.
* `NeuralNet.evalF_near_gapsT`: the same with the tighter gaps.
* `NeuralNet.evalF_near_of_cells`, `NeuralNet.evalF_near_of_cellsT`: the same on a split of the
  box, against claimed gaps.
* `NeuralNet.tsum_errPN`: the error of a floating-point sum in any order, bounded with the larger
  of the totals of its positive and of its negative terms.

## Implementation notes

The model of floating point is that of `Englib.Core.NeuralNet.Rounded` (rounding to nearest
with relative error `u` and absolute error `eta`, sums in any order, mixed precision); the
inputs are the same numbers for both networks (an input that is not a number of the format is
rounded before the network runs: that rounding is not covered, put the rounded input in the
box). The gaps are absolute, componentwise; no relative or normwise form is given. The bound
grows with the depth: each layer multiplies the gaps by about `Σ |w_i|`. It holds for every order
of the sums, so it stays well above what a run at random inputs shows (worst-case roundings
rarely line up).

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
  le_upQ downQ_le)

/-- An input within `e` of a point of the box `[l, u]` lies in the widened box
`[l − e, u + e]`. -/
lemma inBox_widen : ∀ {l u x a e : List ℚ}, InBox l u x → Near a x e →
    InBox (subL l e) (addL u e) a
  | [], [], [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, ⟨hl, hu, h⟩, ⟨h1, h2, h'⟩ =>
    ⟨by linarith, by linarith, inBox_widen h h'⟩

/-- A dot product of a difference of rows of the same length. -/
lemma dot_subL : ∀ (a b x : List ℚ), a.length = b.length → dot (subL a b) x = dot a x - dot b x
  | [], [], _, _ => by simp [dot, subL]
  | _ :: _, _ :: _, [], _ => by simp [dot, subL]
  | a :: as, b :: bs, v :: x, h => by
    have ih := dot_subL as bs x (by simpa using h)
    have hd : ∀ c cs d ds, dot (c :: cs) (d :: ds) = c * d + dot cs ds := fun _ _ _ _ => by
      simp [dot]
    simp only [subL, List.zipWith_cons_cons] at ih ⊢
    rw [hd, hd, hd, ih]
    ring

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

/-! ### Tighter gaps -/

/-- The sum of the positive parts `max 0 t` of the terms of a list. -/
def posSum (l : List ℚ) : ℚ := (l.map (max 0)).sum

/-- The sum of the negative parts `max 0 (−t)` of the terms of a list (a positive number). -/
def negSum (l : List ℚ) : ℚ := (l.map fun t => max 0 (-t)).sum

/-- `posSum` of a list with a first term. -/
lemma posSum_cons (a : ℚ) (l : List ℚ) : posSum (a :: l) = max 0 a + posSum l := by
  simp [posSum]

/-- `negSum` of a list with a first term. -/
lemma negSum_cons (a : ℚ) (l : List ℚ) : negSum (a :: l) = max 0 (-a) + negSum l := by
  simp [negSum]

/-- `posSum` of two lists joined. -/
lemma posSum_append (l₁ l₂ : List ℚ) : posSum (l₁ ++ l₂) = posSum l₁ + posSum l₂ := by
  simp [posSum]

/-- `negSum` of two lists joined. -/
lemma negSum_append (l₁ l₂ : List ℚ) : negSum (l₁ ++ l₂) = negSum l₁ + negSum l₂ := by
  simp [negSum]

/-- `posSum` is at least `0`. -/
lemma posSum_nonneg (l : List ℚ) : 0 ≤ posSum l :=
  List.sum_nonneg (by simp)

/-- `negSum` is at least `0`. -/
lemma negSum_nonneg (l : List ℚ) : 0 ≤ negSum l :=
  List.sum_nonneg (by simp)

/-- A sum is its positive parts less its negative parts. -/
lemma sum_eq_pos_sub_neg : ∀ l : List ℚ, l.sum = posSum l - negSum l
  | [] => by simp [posSum, negSum]
  | a :: l => by
    rw [posSum_cons, negSum_cons, List.sum_cons, sum_eq_pos_sub_neg l]
    have : max 0 a - max 0 (-a) = a := by
      rcases le_total 0 a with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    linarith

/-- **A sum is at most the larger of its positive and negative parts** in magnitude. -/
lemma abs_sum_le_max {l : List ℚ} {M : ℚ} (hp : posSum l ≤ M) (hn : negSum l ≤ M) :
    |l.sum| ≤ M := by
  rw [sum_eq_pos_sub_neg, abs_le]
  constructor <;> linarith [posSum_nonneg l, negSum_nonneg l]

/-- **The error of a floating-point sum in any order, by the signs of its terms**: with `k` terms
whose positive parts and negative parts each sum to at most `M`, if
`(1 + u)^(k−1) (M + (k − 1) eta) ≤ max`, then the sum is within
`((1 + u)^(k−1) − 1) M + (k − 1)(1 + u)^(k−1) eta` of the exact one. `Float.TSum.err` with `M` in
place of `Σ |t|`: every partial sum, whatever the order, is at most `M` in magnitude. -/
theorem tsum_errPN {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {l : List ℚ} {r : ℚ}
    (h : TSum F l r) {M : ℚ} :
    posSum l ≤ M → negSum l ≤ M →
    (1 + F.u) ^ (l.length - 1) * (M + (l.length - 1 : ℕ) * F.eta) ≤ F.max →
    |r - l.sum| ≤ ((1 + F.u) ^ (l.length - 1) - 1) * M +
      (l.length - 1 : ℕ) * (1 + F.u) ^ (l.length - 1) * F.eta := by
  induction h with
  | leaf a => intro _ _ _; simp
  | @node l₁ l₂ r₁ r₂ r h₁ h₂ hr ih₁ ih₂ =>
    intro hp hn hmax
    have p₁ := h₁.length_pos
    have p₂ := h₂.length_pos
    have hs : |(l₁ ++ l₂).sum| ≤ M := abs_sum_le_max hp hn
    have hM : 0 ≤ M := (posSum_nonneg _).trans hp
    rw [posSum_append] at hp
    rw [negSum_append] at hn
    have hp₁ : posSum l₁ ≤ M := by linarith [posSum_nonneg l₂]
    have hp₂ : posSum l₂ ≤ M := by linarith [posSum_nonneg l₁]
    have hn₁ : negSum l₁ ≤ M := by linarith [negSum_nonneg l₂]
    have hn₂ : negSum l₂ ≤ M := by linarith [negSum_nonneg l₁]
    set q : ℚ := 1 + F.u
    have hq : 1 ≤ q := by linarith
    set m₁ := l₁.length - 1
    set m₂ := l₂.length - 1
    have hlen : (l₁ ++ l₂).length - 1 = m₁ + m₂ + 1 := by simp [m₁, m₂]; omega
    rw [hlen] at hmax ⊢
    rw [List.sum_append] at hs ⊢
    set Q := q ^ (m₁ + m₂)
    have hP : q ^ (m₁ + m₂ + 1) = q * Q := by rw [pow_succ]; ring
    rw [hP] at hmax ⊢
    have hQ : Q = q ^ m₁ * q ^ m₂ := pow_add q m₁ m₂
    have hQ1 : 1 ≤ Q := one_le_pow₀ hq
    have hP₁ : q ^ m₁ ≤ Q := pow_le_pow_right₀ hq (by omega)
    have hP₂ : q ^ m₂ ≤ Q := pow_le_pow_right₀ hq (by omega)
    have h1P₁ : 1 ≤ q ^ m₁ := one_le_pow₀ hq
    have h1P₂ : 1 ≤ q ^ m₂ := one_le_pow₀ hq
    push_cast at hmax ⊢
    have hm₁ : (0 : ℚ) ≤ m₁ := Nat.cast_nonneg _
    have hm₂ : (0 : ℚ) ≤ m₂ := Nat.cast_nonneg _
    -- The bound for the whole sum, at least that of each part.
    have hB : Q * (M + (m₁ + m₂) * F.eta) ≤ q * Q * (M + (m₁ + m₂ + 1) * F.eta) := by
      have h0 : 0 ≤ Q * (M + (m₁ + m₂) * F.eta) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hq h0
      have h2 : 0 ≤ q * Q * F.eta := by positivity
      have e : q * Q * (M + (m₁ + m₂ + 1) * F.eta) =
          q * (Q * (M + (m₁ + m₂) * F.eta)) + q * Q * F.eta := by ring
      rw [e]; linarith
    have g₁ : q ^ m₁ * (M + m₁ * F.eta) ≤ Q * (M + (m₁ + m₂) * F.eta) :=
      mul_le_mul hP₁ (by nlinarith) (by positivity) (by positivity)
    have g₂ : q ^ m₂ * (M + m₂ * F.eta) ≤ Q * (M + (m₁ + m₂) * F.eta) :=
      mul_le_mul hP₂ (by nlinarith) (by positivity) (by positivity)
    have e₁ := ih₁ hp₁ hn₁ (by linarith)
    have e₂ := ih₂ hp₂ hn₂ (by linarith)
    -- The errors of the two parts together.
    have hE : |r₁ - l₁.sum| + |r₂ - l₂.sum| ≤ (Q - 1) * M + (m₁ + m₂) * Q * F.eta := by
      have k : q ^ m₁ + q ^ m₂ - 2 ≤ Q - 1 := by rw [hQ]; nlinarith
      have k₀ := mul_le_mul_of_nonneg_right k hM
      have k₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP₁ hm₁) he
      have k₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP₂ hm₂) he
      linarith
    have b₁₂ : |r₁ + r₂| ≤ M + ((Q - 1) * M + (m₁ + m₂) * Q * F.eta) := by
      have e : r₁ + r₂ = (l₁.sum + l₂.sum) + (r₁ - l₁.sum) + (r₂ - l₂.sum) := by ring
      rw [e]
      have t₁ := abs_add_le (l₁.sum + l₂.sum + (r₁ - l₁.sum)) (r₂ - l₂.sum)
      have t₂ := abs_add_le (l₁.sum + l₂.sum) (r₁ - l₁.sum)
      linarith
    have hround := hr (by linarith)
    have tri : |r - (l₁.sum + l₂.sum)| ≤
        |r - (r₁ + r₂)| + |r₁ - l₁.sum| + |r₂ - l₂.sum| := by
      have := abs_add_le (r - (r₁ + r₂)) (r₁ - l₁.sum)
      have := abs_add_le (r - (r₁ + r₂) + (r₁ - l₁.sum)) (r₂ - l₂.sum)
      have e : r - (l₁.sum + l₂.sum) = r - (r₁ + r₂) + (r₁ - l₁.sum) + (r₂ - l₂.sum) := by ring
      rw [e]; linarith
    have uB := mul_le_mul_of_nonneg_left b₁₂ hu
    have hqu : q = 1 + F.u := rfl
    have hη : F.eta ≤ q * Q * F.eta := by
      have h1 : 1 ≤ q * Q := one_le_mul_of_one_le_of_one_le hq hQ1
      have h2 := mul_le_mul_of_nonneg_right h1 he
      linarith
    clear_value Q q
    subst hqu
    linarith [tri, hround, uB, hE, hη]
  | @perm l l' r h hp ih =>
    intro hp' hn' hmax
    have hs : l'.sum = l.sum := hp.sum_eq.symm
    have hP : posSum l' = posSum l := ((hp.map _).sum_eq).symm
    have hN : negSum l' = negSum l := ((hp.map _).sum_eq).symm
    rw [← hp.length_eq] at hmax ⊢
    rw [hs]
    exact ih (hP ▸ hp') (hN ▸ hn') hmax

/-- The products of a row with an input of the box: their positive parts sum to at most
`sumPos`, their negative parts to at most `sumNeg`. -/
lemma prodsPN : ∀ (w l u x : List ℚ), InBox l u x →
    posSum (List.zipWith (· * ·) w x) ≤ sumPos w l u ∧
    negSum (List.zipWith (· * ·) w x) ≤ sumNeg w l u
  | [], _, _, _, _ => by simp [posSum, negSum, sumPos, sumNeg]
  | _ :: _, [], [], [], _ => by simp [posSum, negSum, sumPos, sumNeg]
  | w :: ws, l :: ls, u :: us, x :: xs, ⟨hl, hu, h⟩ => by
    obtain ⟨i1, i2⟩ := prodsPN ws ls us xs h
    simp only [List.zipWith_cons_cons, posSum_cons, negSum_cons, sumPos, sumNeg]
    have hx : w * x ≤ max (w * l) (w * u) ∧ -(w * x) ≤ max (-(w * l)) (-(w * u)) := by
      rcases le_total 0 w with hw | hw
      · have a1 := mul_le_mul_of_nonneg_left hl hw
        have a2 := mul_le_mul_of_nonneg_left hu hw
        exact ⟨le_max_of_le_right a2, le_max_of_le_left (by linarith)⟩
      · have a1 := mul_le_mul_of_nonpos_left hl hw
        have a2 := mul_le_mul_of_nonpos_left hu hw
        exact ⟨le_max_of_le_left a1, le_max_of_le_right (by linarith)⟩
    exact ⟨add_le_add (max_le_max le_rfl hx.1) i1, add_le_add (max_le_max le_rfl hx.2) i2⟩

/-- Rounded products: the positive parts and the negative parts of the rounded values each sum
to at most those of the exact values plus `u Σ |t| + n eta`. -/
lemma roundedPN {F : Fmt} : ∀ {ts ps : List ℚ}, List.Forall₂ (Rounds F) ts ps →
    (∀ t ∈ ts, |t| ≤ F.max) →
    posSum ps ≤ posSum ts + F.u * (ts.map abs).sum + ts.length * F.eta ∧
    negSum ps ≤ negSum ts + F.u * (ts.map abs).sum + ts.length * F.eta
  | [], [], .nil, _ => by simp [posSum, negSum]
  | t :: ts, p :: ps, .cons hr h, hm => by
    obtain ⟨i1, i2⟩ := roundedPN h (fun s hs => hm s (by simp [hs]))
    have e := abs_sub_le_iff.1 (hr (hm t (by simp)))
    have h0 := abs_nonneg (p - t)
    have hr' := hr (hm t (by simp))
    have c1 : max 0 p ≤ max 0 t + (F.u * |t| + F.eta) :=
      max_le (by linarith [le_max_left 0 t]) (by linarith [le_max_right 0 t])
    have c2 : max 0 (-p) ≤ max 0 (-t) + (F.u * |t| + F.eta) :=
      max_le (by linarith [le_max_left 0 (-t)]) (by linarith [le_max_right 0 (-t)])
    simp only [posSum_cons, negSum_cons, List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    constructor <;> linarith

/-- A row's bound `M` is at least `0`. -/
lemma rowM_nonneg (w : List ℚ) (b : ℚ) (l u : List ℚ) (hx : ∃ x, InBox l u x) :
    0 ≤ rowM w b l u := by
  obtain ⟨x, hx⟩ := hx
  have := (posSum_nonneg _).trans (prodsPN w l u x hx).1
  exact le_trans (add_nonneg this (le_max_left 0 b)) (le_max_left _ _)

/-- **One row, as run: its error, by the signs of its terms.** Every input in the box gives an
output within `rowErrT` of the exact value `b + w · x` at the same input, if `rowOkT`. -/
theorem neuron_errT {P : Prec} {w l u x : List ℚ} {b y : ℚ} (hx : InBox l u x)
    (hok : rowOkT P w b l u = true) (hy : Neuron P w x b y) :
    |y - (b + dot w x)| ≤ rowErrT P w b l u := by
  have hM0 := rowM_nonneg w b l u ⟨x, hx⟩
  simp only [rowOkT, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, he⟩, hnu⟩, hpu⟩, hpe⟩, hA⟩, hP⟩, hou⟩, hoe⟩, hO⟩ := hok
  obtain ⟨ps, s, hR, hT, hY⟩ := hy
  set ts := List.zipWith (· * ·) w x
  set n := nProd w l
  set A := rowA w b l u
  set M := rowM w b l u
  set Pa := rowP P n
  set F := P.acc
  set Fp := fmtOr P.prod A
  set M' := rowM' P n A M
  set E1 := rowErrT1 P w b l u
  set Fo := fmtOr P.out (M + E1)
  have hR' : List.Forall₂ (Rounds Fp) ts ps := hR.imp fun {_ _} h => h.fmtOr A
  obtain ⟨s1, s2, s3⟩ := prods w l u x hx
  obtain ⟨t1, t2⟩ := prodsPN w l u x hx
  have hAb : sumAbs w l u + |b| = A := by simp [A, rowA, qabs_eq]
  have hts : (ts.map abs).sum ≤ A := by linarith [abs_nonneg b]
  have htm : ∀ t ∈ ts, |t| ≤ Fp.max := fun t ht => by
    have := abs_le_sum_abs ht; linarith
  obtain ⟨r1, -, r3⟩ := rounded hR' htm
  obtain ⟨q1, q2⟩ := roundedPN hR' htm
  rw [s3] at r1 r3 q1 q2
  have hMp : sumPos w l u + max 0 b ≤ M := le_max_left _ _
  have hMn : sumNeg w l u + max 0 (-b) ≤ M := le_max_right _ _
  have e0 : Fp.u * (ts.map abs).sum ≤ Fp.u * A := mul_le_mul_of_nonneg_left hts hpu
  have hM' : M' = M + Fp.u * A + n * Fp.eta := rfl
  have hpos : posSum (b :: ps) ≤ M' := by rw [posSum_cons, hM']; linarith
  have hneg : negSum (b :: ps) ≤ M' := by rw [negSum_cons, hM']; linarith
  have hM'0 : 0 ≤ M' := (posSum_nonneg _).trans hpos
  have hpow : (1 + F.u) ^ n ≤ Pa := (pow_le_inv hu hnu).trans (le_upQ _)
  have hpow1 : 1 ≤ (1 + F.u) ^ n := one_le_pow₀ (by linarith)
  have hlen : (b :: ps).length - 1 = n := by simp [r3, n]
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have guard : (1 + F.u) ^ n * (M' + n * F.eta) ≤ F.max :=
    le_trans (mul_le_mul hpow le_rfl (by positivity) (by linarith)) hP
  have err := tsum_errPN hu he hT hpos hneg (by rw [hlen]; exact guard)
  rw [hlen] at err
  have e1 : ((1 + F.u) ^ n - 1) * M' ≤ (Pa - 1) * M' :=
    mul_le_mul_of_nonneg_right (by linarith) hM'0
  have e2 : (n : ℚ) * (1 + F.u) ^ n * F.eta ≤ n * Pa * F.eta := by
    have := mul_le_mul_of_nonneg_left hpow hn0
    exact mul_le_mul_of_nonneg_right this he
  have hsum : (b :: ps).sum = b + ps.sum := List.sum_cons
  rw [hsum] at err
  have total1 : |s - (b + dot w x)| ≤ E1 := by
    have tri := abs_add_le (s - (b + ps.sum)) (ps.sum - ts.sum)
    have q : s - (b + dot w x) = s - (b + ps.sum) + (ps.sum - ts.sum) := by rw [← s1]; ring
    simp only [E1, rowErrT1]
    rw [q]
    linarith
  have hdot : |b + dot w x| ≤ M := by
    have hb : b + dot w x = (b :: ts).sum := by rw [List.sum_cons, s1]
    rw [hb]
    exact abs_sum_le_max (by rw [posSum_cons]; linarith) (by rw [negSum_cons]; linarith)
  have hs : |s| ≤ M + E1 := by
    have := abs_sub_abs_le_abs_sub s (b + dot w x); linarith
  have hout := hY.fmtOr (M + E1) (hs.trans hO)
  have e4 : Fo.u * |s| ≤ Fo.u * (M + E1) := mul_le_mul_of_nonneg_left hs hou
  have tri := abs_add_le (y - s) (s - (b + dot w x))
  have q : y - (b + dot w x) = y - s + (s - (b + dot w x)) := by ring
  simp only [rowErrT]
  rw [q]
  linarith

/-- A value within `e` of a point of `[l, u]` and in `[fl, fh]` lies in the box of `clampLo` and
`clampHi`. -/
lemma inBox_clamp : ∀ {x l u a e fl fh : List ℚ}, InBox l u x → Near a x e → InBox fl fh a →
    InBox (clampLo l u e fl) (clampHi l u e fh) a := by
  intro x
  induction x with
  | nil =>
    intro l u a e fl fh h1 h2 h3
    rcases l with _ | ⟨_, _⟩ <;> rcases u with _ | ⟨_, _⟩ <;> simp only [InBox] at h1
    rcases a with _ | ⟨_, _⟩ <;> rcases e with _ | ⟨_, _⟩ <;> simp only [Near] at h2
    rcases fl with _ | ⟨_, _⟩ <;> rcases fh with _ | ⟨_, _⟩ <;> simp only [InBox] at h3
    trivial
  | cons x xs ih =>
    intro l u a e fl fh h1 h2 h3
    rcases l with _ | ⟨l, ls⟩ <;> rcases u with _ | ⟨u, us⟩ <;> simp only [InBox] at h1
    rcases a with _ | ⟨a, as⟩ <;> rcases e with _ | ⟨e, es⟩ <;> simp only [Near] at h2
    rcases fl with _ | ⟨f, fs⟩ <;> rcases fh with _ | ⟨g, gs⟩ <;> simp only [InBox] at h3
    obtain ⟨hl, hu, h⟩ := h1
    obtain ⟨n1, n2, h'⟩ := h2
    obtain ⟨f1, f2, h''⟩ := h3
    exact ⟨min_le_of_left_le (max_le (by linarith) f1),
      le_max_of_le_left (le_min (by linarith) f2), ih h h' h''⟩

/-- **One row, tighter**: an input `a` within `e` of an input `x` of the box `[l, u]` and in the
box `[bl, bh]` gives, run in floating point, an output within the gap of `rowT` of the exact value
at `x`, between its bounds `lo` and `hi`; the exact value lies between `al` and `ah`. -/
theorem row_nearT {P : Prec} {w l u e bl bh x a : List ℚ} {b y : ℚ} (hx : InBox l u x)
    (hn : Near a x e) (hb : InBox bl bh a) (hok : rowOkT P w b bl bh = true)
    (hy : Neuron P w a b y) :
    y - (dot w x + b) ≤ (rowT P w b l u e bl bh).gap ∧
    dot w x + b - y ≤ (rowT P w b l u e bl bh).gap ∧
    (rowT P w b l u e bl bh).lo ≤ y ∧ y ≤ (rowT P w b l u e bl bh).hi ∧
    (rowT P w b l u e bl bh).al ≤ dot w x + b ∧ dot w x + b ≤ (rowT P w b l u e bl bh).ah := by
  have h1 := abs_le.1 (neuron_errT hb hok hy)
  have h2 := abs_le.1 (dot_sub_le w a x e hn)
  have h3 := le_upQ (rowErrT P w b bl bh + absDot w e)
  obtain ⟨d1, d2⟩ := dot_mem w l u x hx
  obtain ⟨d3, d4⟩ := dot_mem w bl bh a hb
  simp only [rowT]
  refine ⟨by linarith, by linarith, max_le ((downQ_le _).trans (by linarith)) (by linarith),
    le_min (le_trans (by linarith) (le_upQ _)) (by linarith), by linarith, by linarith⟩

/-- The rows of a layer, tighter. -/
lemma rows_nearT {P : Prec} {l u e bl bh x a : List ℚ} (hx : InBox l u x) (hn : Near a x e)
    (hb : InBox bl bh a) : ∀ (W : List (List ℚ)) (b y : List ℚ),
    ((List.zipWith (fun w b => rowT P w b l u e bl bh) W b).all (·.ok)) = true →
    List.Forall₂ (fun (r : List ℚ × ℚ) yi => Neuron P r.1 a r.2 yi) (W.zip b) y →
    Near y (List.zipWith (fun row bi => dot row x + bi) W b)
        ((List.zipWith (fun w b => rowT P w b l u e bl bh) W b).map (·.gap)) ∧
      InBox ((List.zipWith (fun w b => rowT P w b l u e bl bh) W b).map (·.lo))
        ((List.zipWith (fun w b => rowT P w b l u e bl bh) W b).map (·.hi)) y ∧
      InBox ((List.zipWith (fun w b => rowT P w b l u e bl bh) W b).map (·.al))
        ((List.zipWith (fun w b => rowT P w b l u e bl bh) W b).map (·.ah))
        (List.zipWith (fun row bi => dot row x + bi) W b)
  | [], _, y, _, h => by cases h; simp [Near, InBox]
  | _ :: _, [], y, _, h => by cases h; simp [Near, InBox]
  | w :: W, bi :: b, y, hok, h => by
    cases h with
    | cons hy h =>
      simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at hok
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := row_nearT (w := w) (b := bi) hx hn hb hok.1 hy
      obtain ⟨i1, i2, i3⟩ := rows_nearT hx hn hb W b _ hok.2 h
      exact ⟨⟨c1, c2, i1⟩, ⟨c3, c4, i2⟩, ⟨c5, c6, i3⟩⟩

/-- **A layer, as run, tighter**: within the gaps of `layerT` of the exact layer, inside the
bounds of the values as run; the exact values inside theirs. -/
theorem layer_nearT {P : Prec} (L : Layer) {l u e bl bh x a z : List ℚ} (hx : InBox l u x)
    (hn : Near a x e) (hb : InBox bl bh a) (hok : (layerT P L l u e bl bh).all (·.ok) = true)
    (hz : LayerF P L a z) :
    Near z (affine L x) ((layerT P L l u e bl bh).map (·.gap)) ∧
      InBox ((layerT P L l u e bl bh).map (·.lo)) ((layerT P L l u e bl bh).map (·.hi)) z ∧
      InBox ((layerT P L l u e bl bh).map (·.al)) ((layerT P L l u e bl bh).map (·.ah))
        (affine L x) :=
  rows_nearT hx hn hb L.W L.b z hok hz

/-- ReLU on one value, tighter: the distance after `max 0` is at most `g`, at most
`max 0 (h + g)`, and at most `max (max 0 h) (max 0 f)` if the exact value is at most `h` and the
value as run at most `f`. -/
lemma relu_gap_leT {z h a f g : ℚ} (hz : z ≤ h) (ha : a ≤ f) (h1 : a - z ≤ g) (h2 : z - a ≤ g) :
    max 0 a - max 0 z ≤ min g (min (max 0 (h + g)) (max (max 0 h) (max 0 f))) ∧
    max 0 z - max 0 a ≤ min g (min (max 0 (h + g)) (max (max 0 h) (max 0 f))) := by
  obtain ⟨c1, c2⟩ := relu_gap_le hz h1 h2
  have m1 : max 0 a ≤ max 0 f := max_le_max le_rfl ha
  have m2 : max 0 z ≤ max 0 h := max_le_max le_rfl hz
  have m3 := le_max_left (max 0 h) (max 0 f)
  have m4 := le_max_right (max 0 h) (max 0 f)
  have z0 := le_max_left 0 z
  have a0 := le_max_left 0 a
  refine ⟨le_min (c1.trans (min_le_left _ _)) (le_min (c1.trans (min_le_right _ _)) ?_),
    le_min (c2.trans (min_le_left _ _)) (le_min (c2.trans (min_le_right _ _)) ?_)⟩ <;>
    linarith

/-- **ReLU keeps the gaps**, and tightens them with the upper bounds of the exact values and of
the values as run (`reluGapT`). -/
lemma relu_nearT : ∀ {z lo hi a flo fhi g : List ℚ}, InBox lo hi z → InBox flo fhi a →
    Near a z g → Near (relu a) (relu z) (reluGapT hi fhi g) := by
  intro z
  induction z with
  | nil =>
    intro lo hi a flo fhi g h1 h2 h3
    rcases lo with _ | ⟨_, _⟩ <;> rcases hi with _ | ⟨_, _⟩ <;> simp only [InBox] at h1
    rcases a with _ | ⟨_, _⟩ <;> rcases g with _ | ⟨_, _⟩ <;> simp only [Near] at h3
    rcases flo with _ | ⟨_, _⟩ <;> rcases fhi with _ | ⟨_, _⟩ <;> simp only [InBox] at h2
    trivial
  | cons z zs ih =>
    intro lo hi a flo fhi g h1 h2 h3
    rcases lo with _ | ⟨_, _⟩ <;> rcases hi with _ | ⟨_, _⟩ <;> simp only [InBox] at h1
    rcases a with _ | ⟨_, _⟩ <;> rcases g with _ | ⟨_, _⟩ <;> simp only [Near] at h3
    rcases flo with _ | ⟨_, _⟩ <;> rcases fhi with _ | ⟨_, _⟩ <;> simp only [InBox] at h2
    obtain ⟨_, hz, hb⟩ := h1
    obtain ⟨_, ha, hb'⟩ := h2
    obtain ⟨n1, n2, hn⟩ := h3
    have c := relu_gap_leT hz ha n1 n2
    exact ⟨c.1, c.2, ih hb hb' hn⟩

/-- **Every input in the box gives, run in floating point, outputs within the tighter gaps of the
exact outputs**: if `x` lies in `[l, u]`, the input `a` as run is within `e` of `x` and lies in
`[fl, fh]`, and every row met its conditions, every output `y` of the network as run at `a`
(`EvalF`) is within `(gapsT P net l u e fl fh).2` of `eval net x`. -/
theorem evalF_near_gapsT (P : Prec) : ∀ (net : List Layer) {l u e fl fh x a y : List ℚ},
    (gapsT P net l u e fl fh).1 = true → InBox l u x → Near a x e → InBox fl fh a →
    EvalF P net a y → Near y (eval net x) (gapsT P net l u e fl fh).2
  | [], _, _, _, _, _, _, _, _, _, _, hn, _, hy => by
    simp only [EvalF] at hy; subst hy; exact hn
  | [L], _, _, _, _, _, _, _, _, hok, hx, hn, hf, hy =>
    (layer_nearT L hx hn (inBox_clamp hx hn hf) hok hy).1
  | L :: L' :: Ls, _, _, _, _, _, _, _, _, hok, hx, hn, hf, hy => by
    simp only [gapsT, Bool.and_eq_true] at hok ⊢
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨c1, c2, c3⟩ := layer_nearT L hx hn (inBox_clamp hx hn hf) hok.1 hz
    exact evalF_near_gapsT P (L' :: Ls) hok.2 (relu_mem c3) (relu_nearT c3 c2 c1)
      (relu_mem c2) hy

/-- **Tighter gaps by cells**: if on every cell of the split box every row meets its conditions
and the gaps of `gapsT` are at most the claimed `G`, every input `x` of the box gives, run in
floating point, outputs within `G` of the exact outputs at `x`. -/
theorem evalF_near_of_cellsT (P : Prec) (net : List Layer) {l u G : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (gapsT P net c.1 c.2 (zeros c.1) c.1 c.2).1 = true ∧
      leAll (gapsT P net c.1 c.2 (zeros c.1) c.1 c.2).2 G = true)
    {x y : List ℚ} (hx : InBox l u x) (hy : EvalF P net x y) : Near y (eval net x) G := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact (evalF_near_gapsT P net (h c hc).1 hcx (near_zeros hcx) hcx hy).mono (h c hc).2

end NeuralNet

end Englib
