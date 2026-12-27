/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.NeuralLoop.Flow.Defs
public import Englib.Control.NeuralLoop.Plant
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A plant that moves all the time, steered by a neural network, at every instant

A machine does not move by steps: it follows a differential equation, and the controller sees it
only now and then. This module proves where the state is **at every real time**, between two samples
too, without replacing the equation by a step of a solver.

**The loop.** `x'(t) = f(x(t), u + v) + w(t)`. At the start of each period the network reads the
state with an error `e`, and its command `u = net(x + e)`, applied with an error `v`, is held until
the next sample. The disturbance `w` may change at every instant, with jumps, within its bounds.

**The method.** For one period of length `h`, from a state `x₀ = T z` of a region:

* *No escape.* While `x(t) = T (z + d(t))` with `d` in a box `D` around 0, the speed is within
  bounds that a graph proof gives. If `h` times the speed is in `D`, then `d` cannot reach the
  border of `D` before the end of the period: so it never leaves `D`. No Lipschitz constant and no
  exponential is needed.
* *The next sample.* `f(x(t), u)` differs from `f(x₀, u)` by at most `t − t₀` times the greatest
  rate at which `f` changes along the motion, which is one more graph
  (`Englib.Core.NeuralNet.Tangent`). So `x(h)` is within `h² / 2` times this rate of the Euler
  step `x₀ + h f(x₀, u)`.
* *In between.* The same bound at a time `s` of the period is `x₀ + s f(x₀, u)` and a term in `s²`:
  it is between `x₀`, the Euler step and the bound at the end. So a region that holds these three
  holds the state during the whole period (`Stage.during`).

All three are claims on one graph (`Flow.ops`), whose inputs are `z`, `v`, `e`, `d` and `w`.

## Main definitions

* `NeuralLoop.Flow.Held`: `x` follows the differential equation during a period, with the command of
  its start.
* `NeuralLoop.Flow.Motion`: `x` is a motion of the loop until a time `H`.

## Main statements

* `NeuralLoop.Flow.period_mem`: a passing proof bounds the motion of one period.
* `NeuralLoop.Flow.stays`: **from the first region, the state is in the region `during` of the
  current period at every real time, and in the region `start` of each period at its start**.
* `NeuralLoop.Flow.limits`: every limit holds at every real time.

## Implementation notes

The theorems are about every solution that there is, until any time `H`; they do not say that one
exists. The error `v` is held with the command: one that changes during the period goes into `w`.

## Tags

neural network controller, sampled-data control, zero-order hold, differential equation,
validated integration, Taylor remainder, invariant set, reachability

## Summary

- Contents: a nonlinear differential equation steered by a neural network that samples the state and
  holds its command, with disturbances that change at every instant
- Results: **the state is in proved regions at every real time**, not only at the samples, with the
  error of the discrete step counted

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace Control

namespace NeuralLoop

open Finset NeuralNet Filter Topology
open Set (Icc Ico Ici Ioc Ioi)
open NeuralNet.GraphProof (node_push foldl_node at0_out)
open Plant (linear linear_eval)

/-! ### Motions with a bounded speed -/

/-- A function whose slope is at most `c + d (t − a)` grows by at most `c (t − a) + d (t − a)² / 2`.
Only the slope to the right matters: the slope may jump. -/
lemma fence {f f' : ℝ → ℝ} {a b c d : ℝ} (hc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (h : ∀ t ∈ Ico a b, f' t ≤ c + d * (t - a)) {t : ℝ} (ht : t ∈ Icc a b) :
    f t ≤ f a + c * (t - a) + d * (t - a) ^ 2 / 2 := by
  have hB : ∀ t, HasDerivAt (fun t => f a + c * (t - a) + d * (t - a) ^ 2 / 2)
      (c + d * (t - a)) t := fun t => by
    have h1 := (hasDerivAt_id t).sub_const a
    have h2 := ((h1.const_mul c).const_add (f a)).add (((h1.pow 2).const_mul d).div_const 2)
    refine h2.congr_deriv ?_
    simp; ring
  exact image_le_of_deriv_right_le_deriv_boundary hc hf (by simp)
    (fun t _ => (hB t).continuousAt.continuousWithinAt) (fun t _ => (hB t).hasDerivWithinAt) h ht

/-- `fence` from below. -/
lemma fence_below {f f' : ℝ → ℝ} {a b c d : ℝ} (hc : ContinuousOn f (Icc a b))
    (hf : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (h : ∀ t ∈ Ico a b, c + d * (t - a) ≤ f' t) {t : ℝ} (ht : t ∈ Icc a b) :
    f a + c * (t - a) + d * (t - a) ^ 2 / 2 ≤ f t := by
  have := fence (f := fun t => -f t) (f' := fun t => -f' t) (c := -c) (d := -d) hc.neg
    (fun t ht => (hf t ht).neg) (fun t ht => by linarith [h t ht]) ht
  linarith

/-- **An Euler step with its error**: `d` starts at 0 with a speed `g + o`, where the slope of `g`
is between `dn` and `up` and `|o| ≤ p`. So `d` is `(t − a) g(a)` but for `(t − a) p` and a term of
second order. -/
lemma second_order {d g o g' : ℝ → ℝ} {a b p up dn : ℝ} (hd : ContinuousOn d (Icc a b))
    (hd' : ∀ t ∈ Ico a b, HasDerivWithinAt d (g t + o t) (Ici t) t) (h0 : d a = 0)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ t ∈ Ico a b, HasDerivWithinAt g (g' t) (Ici t) t)
    (hb : ∀ t ∈ Ico a b, dn ≤ g' t ∧ g' t ≤ up) (ho : ∀ t ∈ Ico a b, |o t| ≤ p) {t : ℝ}
    (ht : t ∈ Icc a b) : d t ≤ (g a + p) * (t - a) + up * (t - a) ^ 2 / 2 ∧
      (g a - p) * (t - a) + dn * (t - a) ^ 2 / 2 ≤ d t := by
  have g1 : ∀ t ∈ Icc a b, g t ≤ g a + up * (t - a) := fun t ht => by
    simpa using fence (c := up) (d := 0) hg hg' (fun r hr => by simpa using (hb r hr).2) ht
  have g2 : ∀ t ∈ Icc a b, g a + dn * (t - a) ≤ g t := fun t ht => by
    simpa using fence_below (c := dn) (d := 0) hg hg' (fun r hr => by simpa using (hb r hr).1) ht
  have hsub : ∀ r ∈ Ico a b, r ∈ Icc a b := fun r hr => ⟨hr.1, hr.2.le⟩
  have f1 := fence (c := g a + p) (d := up) hd hd'
    (fun r hr => by linarith [g1 r (hsub r hr), (abs_le.1 (ho r hr)).2]) ht
  have f2 := fence_below (c := g a - p) (d := dn) hd hd'
    (fun r hr => by linarith [g2 r (hsub r hr), (abs_le.1 (ho r hr)).1]) ht
  rw [h0, zero_add] at f1 f2
  exact ⟨f1, f2⟩

/-- **No escape**: a point starts at 0, inside a box. If, wherever it is in the box, `h` times its
speed is in the box, it stays in the box for a time `h`. -/
theorem no_escape {n : ℕ} {d d' : ℝ → ℕ → ℝ} {lo hi : ℕ → ℝ} {a b h : ℝ} (hh : 0 < h)
    (hb : b ≤ a + h) (hc : ∀ i < n, ContinuousOn (fun t => d t i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∀ i < n, HasDerivWithinAt (fun s => d s i) (d' t i) (Ici t) t)
    (h0 : ∀ i < n, d a i = 0) (hlo : ∀ i < n, lo i < 0) (hhi : ∀ i < n, 0 < hi i)
    (key : ∀ t ∈ Ico a b, (∀ i < n, lo i ≤ d t i ∧ d t i ≤ hi i) →
      ∀ i < n, lo i ≤ h * d' t i ∧ h * d' t i ≤ hi i) :
    ∀ t ∈ Icc a b, ∀ i < n, lo i ≤ d t i ∧ d t i ≤ hi i := by
  -- the box grows with time
  set s : Set ℝ := {t | ∀ i < n, lo i * (t - a) ≤ h * d t i ∧ h * d t i ≤ hi i * (t - a)} with hs
  have hclosed : IsClosed (s ∩ Icc a b) := by
    have e : s ∩ Icc a b = Icc a b ∩ ⋂ i, ⋂ (_ : i < n),
        ({t ∈ Icc a b | lo i * (t - a) ≤ h * d t i} ∩
          {t ∈ Icc a b | h * d t i ≤ hi i * (t - a)}) := by
      ext t
      simp only [hs, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun i hi => ⟨⟨h2, (h1 i hi).1⟩, h2, (h1 i hi).2⟩⟩,
        fun ⟨h2, h1⟩ => ⟨fun i hi => ⟨(h1 i hi).1.2, (h1 i hi).2.2⟩, h2⟩⟩
    rw [e]
    refine isClosed_Icc.inter (isClosed_iInter fun i => isClosed_iInter fun hi' => ?_)
    have c1 : ContinuousOn (fun t => h * d t i) (Icc a b) := continuousOn_const.mul (hc i hi')
    have c2 : ∀ c : ℝ, ContinuousOn (fun t => c * (t - a)) (Icc a b) := fun c =>
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    exact (isClosed_Icc.isClosed_le (c2 _) c1).inter (isClosed_Icc.isClosed_le c1 (c2 _))
  have hsub : Icc a b ⊆ s := by
    refine hclosed.Icc_subset_of_forall_mem_nhdsWithin (fun i hi' => by simp [h0 i hi'])
      fun t ⟨hts, hta, htb⟩ => ?_
    -- strictly inside at `t`, so inside a little later
    have hin : ∀ i < n, lo i < d t i ∧ d t i < hi i := fun i hi' => by
      obtain ⟨h1, h2⟩ := hts i hi'
      have h3 : t - a < h := by linarith
      constructor
      · by_contra hcon
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hcon) hh.le,
          mul_pos_of_neg_of_neg (hlo i hi') (sub_neg.2 h3)]
      · by_contra hcon
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hcon) hh.le,
          mul_pos (hhi i hi') (sub_pos.2 h3)]
    have hev : ∀ᶠ u in 𝓝[>] t, ∀ i ∈ range n, lo i < d u i ∧ d u i < hi i := by
      rw [eventually_all_finset]
      intro i hi'
      have hi' := mem_range.1 hi'
      have hct : Tendsto (fun u => d u i) (𝓝[>] t) (𝓝 (d t i)) :=
        ((hc i hi') t ⟨hta, htb.le⟩).mono_left
          (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨hta, htb⟩))
      exact (hct.eventually (lt_mem_nhds (hin i hi').1)).and
        (hct.eventually (gt_mem_nhds (hin i hi').2))
    obtain ⟨c, hc1, hc2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    have hc1 : t < c := hc1
    have hcb : t < min c b := lt_min hc1 htb
    have hbox : ∀ u ∈ Icc t (min c b), ∀ i < n, lo i ≤ d u i ∧ d u i ≤ hi i := by
      intro u hu i hi'
      rcases eq_or_lt_of_le hu.1 with rfl | hu1
      · exact ⟨(hin i hi').1.le, (hin i hi').2.le⟩
      · have := hc2 ⟨hu1, hu.2.trans (min_le_left _ _)⟩ i (mem_range.2 hi')
        exact ⟨this.1.le, this.2.le⟩
    refine mem_of_superset (Ioc_mem_nhdsGT hcb) fun u hu i hi' => ?_
    have hut : u ∈ Icc t (min c b) := ⟨hu.1.le, hu.2⟩
    have sub1 : ∀ r ∈ Ico t (min c b), r ∈ Ico a b := fun r hr =>
      ⟨hta.trans hr.1, hr.2.trans_le (min_le_right _ _)⟩
    have hcont := (hc i hi').mono (Set.Icc_subset_Icc hta (min_le_right c b))
    have hk := fun r (hr : r ∈ Ico t (min c b)) => key r (sub1 r hr)
      (hbox r ⟨hr.1, hr.2.le⟩) i hi'
    have f1 := fence (c := hi i / h) (d := 0) hcont (fun r hr => hd r (sub1 r hr) i hi')
      (fun r hr => by rw [zero_mul, add_zero, le_div_iff₀ hh, mul_comm]; exact (hk r hr).2) hut
    have f2 := fence_below (c := lo i / h) (d := 0) hcont (fun r hr => hd r (sub1 r hr) i hi')
      (fun r hr => by rw [zero_mul, add_zero, div_le_iff₀ hh, mul_comm]; exact (hk r hr).1) hut
    obtain ⟨g1, g2⟩ := hts i hi'
    have e1 : ∀ q : ℝ, h * (q / h * (u - t)) = q * (u - t) := fun q => by field_simp
    have f1' := mul_le_mul_of_nonneg_left f1 hh.le
    have f2' := mul_le_mul_of_nonneg_left f2 hh.le
    simp only [zero_mul, zero_div, add_zero, mul_add, e1] at f1' f2'
    constructor <;> nlinarith
  intro t ht i hi'
  obtain ⟨h1, h2⟩ := hsub ht i hi'
  have h3 : t - a ≤ h := by linarith [ht.2]
  constructor
  · refine le_of_mul_le_mul_left ?_ hh
    nlinarith [hlo i hi']
  · refine le_of_mul_le_mul_left ?_ hh
    nlinarith [hhi i hi']

namespace Flow

/-! ### The meaning -/

/-- **`x` follows the differential equation from time `a` to time `b`**, with the command of the
state at time `a`: for some error `v` of the command and some error `e` of the measure, the same all
along, and some disturbance `w t` at each instant, within their bounds,
`x'(t) = f(x(t), net(x(a) + e) + v) + w(t)`. The path has no jumps, and its slope is the one to the
right, so that `w` may jump. -/
def Held (L : Flow) (x : ℝ → Array ℝ) (a b : ℝ) : Prop :=
  ∃ v e : ℕ → ℝ, (∀ j < L.m, |v j| ≤ at0 L.V j) ∧ (∀ i < L.n, |e i| ≤ at0 L.E i) ∧
    ∃ w : ℝ → ℕ → ℝ, (∀ t ∈ Ico a b, ∀ i < L.n, |w t i| ≤ at0 L.W i) ∧
      (∀ t ∈ Icc a b, (x t).size = L.n) ∧
      (∀ i < L.n, ContinuousOn (fun t => at0 (x t) i) (Icc a b)) ∧
      ∀ t ∈ Ico a b, ∀ i < L.n, HasDerivWithinAt (fun s => at0 (x s) i)
        (at0 (L.out (at0 (x t)) (at0 (x a)) v e) i + w t i) (Ici t) t

/-- **`x` is a motion of the loop until time `H`**: during each period `[k h, (k + 1) h]` that
starts before `H`, it follows the differential equation with the command of the start of the period
(until `H` for the last one). -/
def Motion (L : Flow) (x : ℝ → Array ℝ) (H : ℝ) : Prop :=
  ∀ k : ℕ, k * (L.period : ℝ) ≤ H →
    L.Held x (k * (L.period : ℝ)) (min ((k + 1) * (L.period : ℝ)) H)

/-! ### The period as a graph -/

variable {L : Flow}

/-- What the nodes hold during the period. -/
lemma middle_spec {I : Array ℝ} {z v e d : ℕ → ℝ} (hz : ∀ j < L.n, at0 I j = z j)
    (hv : ∀ j < L.m, at0 I (L.n + j) = v j) (he : ∀ j < L.n, at0 I (L.n + L.m + j) = e j)
    (hd : ∀ j < L.n, at0 I (L.n + L.m + L.n + j) = d j) :
    let M := L.middle.foldl pushOp #[I]
    M.size = L.laterAt + L.f.size + 1 ∧ node M 0 = I ∧
      node M L.outputAt = L.out (ofZ L.toFrame z) (ofZ L.toFrame z) v e ∧
      ∀ i ≤ L.f.size, node M (L.laterAt + i) = node (gRun L.f.toList
        (L.joint (fun i => ofZ L.toFrame z i + ofZ L.toFrame d i)
          fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j)) i := by
  obtain ⟨r1, r2, r3, r4⟩ := Plant.front_spec hz hv he
  set R := L.front.foldl pushOp #[I] with hR
  have hin : L.outputAt = L.inputAt + L.f.size := rfl
  have hne : L.net.size + 3 < L.outputAt := by rw [hin, Plant.inputAt]; omega
  set c₁ := L.joint (fun i => ofZ L.toFrame z i + ofZ L.toFrame d i) v with hc₁
  have k1 : (linear 0 (L.rows
      (fun i => rowOf 0 L.n (ent L.T i) ++ rowOf (L.n + L.m + L.n) L.n (ent L.T i))
      fun j => [(L.n + j, 1)])).evalR R = c₁ := by
    refine L.linear_rows 0 _ _ R _ (fun i hi => ?_) fun j hj => ?_
    · rw [r2, List.map_append, List.sum_append, sum_rowOf, sum_rowOf, ite_eq_left hi]
      congr 1
      · exact sum_congr rfl fun j hj => by rw [Nat.zero_add, hz j (mem_range.1 hj)]
      · exact sum_congr rfl fun j hj => by rw [hd j (mem_range.1 hj)]
    · rw [r2, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      simp [hv j hj]
  set c₃ := L.joint (fun i => ofZ L.toFrame z i + ofZ L.toFrame d i)
    fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j with hc₃
  have k3 : (GOp.add (L.outputAt + 1) (L.net.size + 3)).evalR (R.push c₁) = c₃ := by
    have n1 : node (R.push c₁) (L.outputAt + 1) = c₁ := by
      rw [node_push, ite_eq_left r1.symm]
    have n2 : node (R.push c₁) (L.net.size + 3) =
        L.joint (fun _ => 0) (at0 (L.command (ofZ L.toFrame z) e)) := by
      rw [node_push, ite_eq_right (by omega), r3]
    rw [GOp.evalR, n1, n2, hc₁, hc₃, Plant.joint, Plant.joint, Plant.joint, Plant.zip_vec]
    refine vec_congr fun j _ => ?_
    split_ifs <;> ring
  set C := (R.push c₁).push c₃ with hC
  have hCs : C.size = L.laterAt + 1 := by simp [hC, r1, laterAt]
  have hCi : node C L.laterAt = c₃ := by rw [hC, node_push, ite_eq_left (by simp [r1, laterAt])]
  have hM : L.middle.foldl pushOp #[I] =
      (place L.laterAt (L.laterAt + 1) L.f.toList).foldl pushOp C := by
    unfold middle
    simp only [List.foldl_cons, List.foldl_append, List.foldl_nil]
    rw [← hR]
    simp only [pushOp]
    rw [k1, k3]
  obtain ⟨s1, s2⟩ := foldl_node (place L.laterAt (L.laterAt + 1) L.f.toList) C
  simp only [hM]
  refine ⟨?_, ?_, ?_, fun i _ => ?_⟩
  · refine s1.trans ?_
    simp [hCs, place]; omega
  · refine (s2 0 (by omega)).trans ?_
    rw [hC, node_push, ite_eq_right (by simp), node_push, ite_eq_right (by omega), r2]
  · refine (s2 _ (by rw [hCs, laterAt]; omega)).trans ?_
    rw [hC, node_push, ite_eq_right (by simp [r1]; omega), node_push, ite_eq_right (by omega), hin,
      r4 _ le_rfl, Plant.out_node]
  · have := run_place (s := L.laterAt) L.f.toList (vals' := C) (by omega) hCi i
    rw [hCs] at this
    have hp : placed L.laterAt (L.laterAt + 1) i = L.laterAt + i := by
      unfold placed; split_ifs <;> omega
    rwa [hp] at this

lemma middle_length : L.middle.length = L.laterAt + L.f.size := by
  have h1 := (foldl_node L.middle #[#[]]).1
  have h2 : (L.middle.foldl pushOp #[#[]]).size = L.laterAt + L.f.size + 1 := by
    rw [show (L.middle.foldl pushOp #[#[]]).size = _ from h1]
    simp [middle, Plant.front, place, laterAt, Plant.outputAt, Plant.inputAt]; omega
  have h3 : (L.middle.foldl pushOp #[#[]]).size = 1 + L.middle.length := h1
  omega

lemma three_getD (a b c : ℕ → List (ℕ × ℚ)) {i : ℕ} (hi : i < L.n) :
    (L.three a b c).getD i [] = a i ∧ (L.three a b c).getD (L.n + i) [] = b i ∧
      (L.three a b c).getD (2 * L.n + i) [] = c i := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [three, List.getD_eq_getElem?_getD, List.append_assoc]
  · rw [List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp [show 2 * L.n + i - L.n - L.n = i by omega, hi]

/-- **The slopes are in the graph of a period**: after its middle part, the speed of the input and
the slopes, node `slopes.2.1` holds the slopes of what the plant gives along the motion `X`. -/
lemma slopes_spec (hf : Tangent.smooth L.f = true) {I : Array ℝ} {z v e d w : ℕ → ℝ}
    (hz : ∀ j < L.n, at0 I j = z j) (hv : ∀ j < L.m, at0 I (L.n + j) = v j)
    (he : ∀ j < L.n, at0 I (L.n + L.m + j) = e j)
    (hd : ∀ j < L.n, at0 I (L.n + L.m + L.n + j) = d j)
    (hw : ∀ j < L.n, at0 I (L.n + L.m + L.n + L.n + j) = w j)
    {X : ℝ → ℕ → ℝ} {S : Set ℝ} {t : ℝ}
    (hX : ∀ i < L.n, X t i = ofZ L.toFrame z i + ofZ L.toFrame d i)
    (hX' : ∀ i < L.n, HasDerivWithinAt (fun s => X s i)
      (at0 (L.out (X t) (ofZ L.toFrame z) v e) i + w i) S t)
    (hrec : ∀ i < L.f.size, ∀ s, L.f.getD i default = .recip s →
      ∀ c < (node (gRun L.f.toList (L.joint (X t)
        fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j)) s).size,
        at0 (node (gRun L.f.toList (L.joint (X t)
          fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j)) s) c ≠ 0) :
    let U := L.slopes.1.foldl pushOp (L.speed.foldl pushOp (L.middle.foldl pushOp #[I]))
    U.size = L.slopes.2.2 ∧ L.slopes.2.1 < U.size ∧ L.laterAt + L.f.size < U.size ∧
      node U 0 = I ∧ node U L.outputAt = L.out (ofZ L.toFrame z) (ofZ L.toFrame z) v e ∧
      node U (L.laterAt + L.f.size) = L.out (X t) (ofZ L.toFrame z) v e ∧
      ∀ c, HasDerivWithinAt (fun s => at0 (L.out (X s) (ofZ L.toFrame z) v e) c)
        (at0 (node U L.slopes.2.1) c) S t := by
  obtain ⟨m1, m2, m3, m4⟩ := middle_spec hz hv he hd
  set M := L.middle.foldl pushOp #[I] with hM
  set uv : ℕ → ℝ := fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j with huv
  have hjt : L.joint (fun i => ofZ L.toFrame z i + ofZ L.toFrame d i) uv = L.joint (X t) uv :=
    vec_congr fun j _ => by
      split_ifs with hj
      · exact (hX j hj).symm
      · rfl
  rw [hjt] at m4
  set F := L.out (X t) (ofZ L.toFrame z) v e with hF
  have hFn : node M (L.laterAt + L.f.size) = F := by rw [m4 _ le_rfl, hF, Plant.out_node]
  -- the speed of the input
  set k := L.laterAt + L.f.size with hk
  set p₁ := L.joint (at0 F) (fun _ => 0) with hp₁
  set p₂ := L.joint w (fun _ => 0) with hp₂
  set p₃ := L.joint (fun i => at0 F i + w i) (fun _ => 0) with hp₃
  have q1 : (linear k (L.rows (fun i => [(i, 1)]) fun _ => [])).evalR M = p₁ := by
    refine L.linear_rows _ _ _ _ _ (fun i hi => ?_) fun j hj => ?_
    · rw [hFn, ite_eq_left hi]; simp
    · rw [ite_eq_right (by omega)]; simp
  have q2 : (linear 0 (L.rows (fun i => [(L.n + L.m + L.n + L.n + i, 1)]) fun _ => [])).evalR
      (M.push p₁) = p₂ := by
    have hn : node (M.push p₁) 0 = I := by rw [node_push, ite_eq_right (by omega), m2]
    refine L.linear_rows _ _ _ _ _ (fun i hi => ?_) fun j hj => ?_
    · rw [hn, ite_eq_left hi]; simp [hw i hi]
    · rw [ite_eq_right (by omega)]; simp
  have q3 : (GOp.add (k + 1) (k + 2)).evalR ((M.push p₁).push p₂) = p₃ := by
    have n1 : node ((M.push p₁).push p₂) (k + 1) = p₁ := by
      rw [node_push, ite_eq_right (by simp [m1]), node_push, ite_eq_left m1.symm]
    have n2 : node ((M.push p₁).push p₂) (k + 2) = p₂ := by
      rw [node_push, ite_eq_left (by simp [m1])]
    rw [GOp.evalR, n1, n2, hp₁, hp₂, hp₃, Plant.joint, Plant.joint, Plant.joint, Plant.zip_vec]
    refine vec_congr fun j _ => ?_
    split_ifs <;> ring
  set W := ((M.push p₁).push p₂).push p₃ with hW
  have hWs : W.size = k + 3 + 1 := by simp [hW, m1]
  have hWM : ∀ j ≤ k, node W j = node M j := fun j hj => by
    rw [hW, node_push, ite_eq_right (by simp [m1]; omega), node_push,
      ite_eq_right (by simp [m1]; omega), node_push, ite_eq_right (by omega)]
  have hWk : node W (k + 3) = p₃ := by rw [hW, node_push, ite_eq_left (by simp [m1])]
  -- the slopes
  have hszJ : ∀ (x u : ℕ → ℝ), (L.joint x u).size = L.n + L.m := fun x u => vec_size _ _
  have hn0 : ∀ s, node (Tangent.nodes L.f (fun s => L.joint (X s) uv) s) 0 = L.joint (X s) uv :=
    fun s => ((foldl_node L.f.toList #[L.joint (X s) uv]).2 0 (by simp)).trans (by simp [node])
  have hgo := Tangent.go_spec (S := S) (t := t) (X := fun s => L.joint (X s) uv) hf hrec
    (v := L.laterAt) L.f.toList 0 #[k + 3] #[L.n + L.m] W rfl (Nat.zero_le _) (by omega)
    (fun j hj => by rw [hWM _ (by omega)]; exact m4 j hj) rfl rfl
    (fun j hj => by obtain rfl := Nat.le_zero.1 hj; simp [hWs])
    (fun j hj s => by
      obtain rfl := Nat.le_zero.1 hj
      rw [hn0, hszJ]; simp)
    (fun j hj => by
      obtain rfl := Nat.le_zero.1 hj
      simp only [hn0]
      rw [show (#[k + 3] : Array ℕ).getD 0 0 = k + 3 by simp, hWk]
      refine ⟨by rw [hszJ, hszJ], fun c => ?_⟩
      simp only [Plant.joint, at0_vec, hp₃]
      split_ifs with h1 h2
      · exact hX' c h2
      · exact hasDerivWithinAt_const ..
      · exact hasDerivWithinAt_const ..)
  obtain ⟨g1, g2, g3⟩ : (L.slopes.1.foldl pushOp W).size = L.slopes.2.2 ∧
      L.slopes.2.1 < L.slopes.2.2 ∧ Tangent.Slope S t
        (fun s => node (Tangent.nodes L.f (fun s => L.joint (X s) uv) s) L.f.size)
        (node (L.slopes.1.foldl pushOp W) L.slopes.2.1) := by
    rw [hWs] at hgo
    exact hgo
  have hsp : L.speed.foldl pushOp M = W := by
    simp only [speed, List.foldl_cons, List.foldl_nil, pushOp]
    rw [← hk, q1, q2, q3]
  rw [hsp]
  obtain ⟨u1, u2⟩ := foldl_node L.slopes.1 W
  set U := L.slopes.1.foldl pushOp W with hU
  have hUs : W.size ≤ U.size := by rw [show U.size = _ from u1]; omega
  have hU0 : node U 0 = I := (u2 0 (by omega)).trans ((hWM 0 (Nat.zero_le _)).trans m2)
  have hUo : node U L.outputAt = L.out (ofZ L.toFrame z) (ofZ L.toFrame z) v e :=
    (u2 _ (by rw [hWs, hk, laterAt]; omega)).trans ((hWM _ (by rw [hk, laterAt]; omega)).trans m3)
  have hUk : node U k = F := (u2 k (by omega)).trans ((hWM k le_rfl).trans hFn)
  refine ⟨g1, g1 ▸ g2, by omega, hU0, hUo, hUk, fun c => ?_⟩
  have := g3.2 c
  simp only [Plant.out_node]
  exact this

/-- The last operations of the graph of a period: the sum of four affine maps. -/
lemma last_spec (U : Array (Array ℝ)) (a₁ a₂ a₃ a₄ : GOp) :
    let y₁ := a₁.evalR U
    let y₂ := a₂.evalR (U.push y₁)
    let y₃ := a₃.evalR ((U.push y₁).push y₂)
    let y₄ := a₄.evalR (((U.push y₁).push y₂).push y₃)
    let R := [a₁, a₂, a₃, a₄, .add U.size (U.size + 1), .add (U.size + 2) (U.size + 3),
      .add (U.size + 4) (U.size + 5)].foldl pushOp U
    R.size = U.size + 7 ∧ node R (U.size + 6) = Array.zipWith (· + ·)
      (Array.zipWith (· + ·) y₁ y₂) (Array.zipWith (· + ·) y₃ y₄) := by
  intro y₁ y₂ y₃ y₄ R
  set V := (((U.push y₁).push y₂).push y₃).push y₄ with hV
  have hVs : V.size = U.size + 4 := by simp [hV]
  have v0 : node V U.size = y₁ := by
    simp only [hV, node_push, Array.size_push]
    split_ifs <;> first | rfl | omega
  have v1 : node V (U.size + 1) = y₂ := by
    simp only [hV, node_push, Array.size_push]
    split_ifs <;> first | rfl | omega
  have v2 : node V (U.size + 2) = y₃ := by
    simp only [hV, node_push, Array.size_push]
    split_ifs <;> first | rfl | omega
  have v3 : node V (U.size + 3) = y₄ := by rw [hV, node_push, ite_eq_left (by simp)]
  set s₁ := Array.zipWith (· + ·) y₁ y₂ with hs₁
  set s₂ := Array.zipWith (· + ·) y₃ y₄ with hs₂
  have e1 : (GOp.add U.size (U.size + 1)).evalR V = s₁ := by rw [GOp.evalR, v0, v1]
  have e2 : (GOp.add (U.size + 2) (U.size + 3)).evalR (V.push s₁) = s₂ := by
    rw [GOp.evalR, node_push V, ite_eq_right (by omega), node_push V, ite_eq_right (by omega), v2,
      v3]
  have e3 : (GOp.add (U.size + 4) (U.size + 5)).evalR ((V.push s₁).push s₂) =
      Array.zipWith (· + ·) s₁ s₂ := by
    have n1 : node ((V.push s₁).push s₂) (U.size + 4) = s₁ := by
      rw [node_push, ite_eq_right (by simp [hVs]), node_push, ite_eq_left hVs.symm]
    have n2 : node ((V.push s₁).push s₂) (U.size + 5) = s₂ := by
      rw [node_push, ite_eq_left (by simp [hVs])]
    rw [GOp.evalR, n1, n2]
  have hR : R = ((V.push s₁).push s₂).push (Array.zipWith (· + ·) s₁ s₂) := by
    rw [← e3, ← e2, ← e1]; rfl
  rw [hR]
  exact ⟨by simp [hVs], by rw [node_push, ite_eq_left (by simp [hVs])]⟩

/-- **What the graph of a period gives**: the speed, the Euler step, and the Euler step with the
term of second order. `D` holds the slopes of what the plant gives along the motion `X`. -/
theorem ops_spec (hf : Tangent.smooth L.f = true) {I : Array ℝ} {z v e d w : ℕ → ℝ}
    (hz : ∀ j < L.n, at0 I j = z j) (hv : ∀ j < L.m, at0 I (L.n + j) = v j)
    (he : ∀ j < L.n, at0 I (L.n + L.m + j) = e j)
    (hd : ∀ j < L.n, at0 I (L.n + L.m + L.n + j) = d j)
    (hw : ∀ j < L.n, at0 I (L.n + L.m + L.n + L.n + j) = w j)
    {X : ℝ → ℕ → ℝ} {S : Set ℝ} {t : ℝ}
    (hX : ∀ i < L.n, X t i = ofZ L.toFrame z i + ofZ L.toFrame d i)
    (hX' : ∀ i < L.n, HasDerivWithinAt (fun s => X s i)
      (at0 (L.out (X t) (ofZ L.toFrame z) v e) i + w i) S t)
    (hrec : ∀ i < L.f.size, ∀ s, L.f.getD i default = .recip s →
      ∀ c < (node (gRun L.f.toList (L.joint (X t)
        fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j)) s).size,
        at0 (node (gRun L.f.toList (L.joint (X t)
          fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j)) s) c ≠ 0) :
    ∃ D : Array ℝ, (∀ c, HasDerivWithinAt
        (fun s => at0 (L.out (X s) (ofZ L.toFrame z) v e) c) (at0 D c) S t) ∧
      ∀ i < L.n,
        at0 (gEval L.ops I) i = L.period * ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) *
          at0 (L.out (X t) (ofZ L.toFrame z) v e) k ∧
        at0 (gEval L.ops I) (L.n + i) = z i + L.period * ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) *
          at0 (L.out (ofZ L.toFrame z) (ofZ L.toFrame z) v e) k ∧
        at0 (gEval L.ops I) (2 * L.n + i) = z i + L.period * ∑ k ∈ range L.n,
          (ent L.Ti i k : ℝ) * at0 (L.out (ofZ L.toFrame z) (ofZ L.toFrame z) v e) k +
          (L.period : ℝ) * L.period / 2 * ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 D k := by
  obtain ⟨g1, g2, g3, hU0, hUo, hUk, hD⟩ := slopes_spec hf hz hv he hd hw hX hX' hrec
  set U := L.slopes.1.foldl pushOp (L.speed.foldl pushOp (L.middle.foldl pushOp #[I])) with hU
  set F := L.out (X t) (ofZ L.toFrame z) v e with hF
  set k := L.laterAt + L.f.size with hk
  set q := L.slopes.2.1 with hq
  have hko : L.outputAt < k := by rw [hk, laterAt]; omega
  refine ⟨node U q, hD, fun i hi => ?_⟩
  -- the output
  set none : ℕ → List (ℕ × ℚ) := fun _ => [] with hnone
  set times : ℚ → ℕ → List (ℕ × ℚ) := fun a i => rowOf 0 L.n fun k => a * ent L.Ti i k with htimes
  set a₁ := linear 0 (L.three none (fun i => [(i, 1)]) fun i => [(i, 1)]) with ha₁
  set a₂ := linear L.outputAt (L.three none (times L.period) (times L.period)) with ha₂
  set a₃ := linear k (L.three (times L.period) none none) with ha₃
  set a₄ := linear q (L.three none none (times (L.period * L.period / 2))) with ha₄
  have hlen3 : ∀ a b c, (L.three a b c).length = 3 * L.n := fun a b c => by simp [three]; omega
  obtain ⟨z1, z2⟩ := last_spec U a₁ a₂ a₃ a₄
  have hrun : L.ops.foldl pushOp #[I] = [a₁, a₂, a₃, a₄, .add U.size (U.size + 1),
      .add (U.size + 2) (U.size + 3), .add (U.size + 4) (U.size + 5)].foldl pushOp U := by
    unfold ops
    simp only [List.foldl_append]
    rw [← hU, g1]
  have hlast : L.ops.length = U.size + 6 := by
    have h1 := (foldl_node L.ops #[I]).1
    have h2 : (L.ops.foldl pushOp #[I]).size = U.size + 7 := by rw [hrun]; exact z1
    have h3 : (L.ops.foldl pushOp #[I]).size = 1 + L.ops.length := h1
    omega
  -- the four terms
  set y₁ := a₁.evalR U with hy₁
  set y₂ := a₂.evalR (U.push y₁) with hy₂
  set y₃ := a₃.evalR ((U.push y₁).push y₂) with hy₃
  set y₄ := a₄.evalR (((U.push y₁).push y₂).push y₃) with hy₄
  have s₁ : y₁.size = 3 * L.n := (linear_eval _ _ _).1.trans (hlen3 _ _ _)
  have s₂ : y₂.size = 3 * L.n := (linear_eval _ _ _).1.trans (hlen3 _ _ _)
  have s₃ : y₃.size = 3 * L.n := (linear_eval _ _ _).1.trans (hlen3 _ _ _)
  have s₄ : y₄.size = 3 * L.n := (linear_eval _ _ _).1.trans (hlen3 _ _ _)
  have hout : gEval L.ops I = Array.zipWith (· + ·) (Array.zipWith (· + ·) y₁ y₂)
      (Array.zipWith (· + ·) y₃ y₄) := by
    change node (L.ops.foldl pushOp #[I]) _ = _
    rw [hrun, hlast]
    exact z2
  have nU2 : node (U.push y₁) L.outputAt = L.out (ofZ L.toFrame z) (ofZ L.toFrame z) v e := by
    rw [node_push, ite_eq_right (by omega), hUo]
  have nU3 : node ((U.push y₁).push y₂) k = F := by
    rw [node_push, ite_eq_right (by simp; omega), node_push, ite_eq_right (by omega), hUk]
  have nU4 : node (((U.push y₁).push y₂).push y₃) q = node U q := by
    rw [node_push, ite_eq_right (by simp; omega), node_push, ite_eq_right (by simp; omega),
      node_push, ite_eq_right (by omega)]
  have ht : ∀ (a : ℚ) (x : Array ℝ), ((times a i).map fun p => (p.2 : ℝ) * at0 x p.1).sum =
      a * ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 x k := fun a x => by
    rw [htimes]
    simp only
    rw [sum_rowOf, mul_sum]
    exact sum_congr rfl fun j _ => by rw [Nat.zero_add]; push_cast; ring
  have at0_four : ∀ j < 3 * L.n, at0 (gEval L.ops I) j =
      at0 y₁ j + at0 y₂ j + (at0 y₃ j + at0 y₄ j) := fun j hj => by
    rw [hout, at0_zipWith', ite_eq_left (by simp [s₁, s₂, s₃, s₄, hj]), at0_zipWith',
      ite_eq_left (by simp [s₁, s₂, hj]), at0_zipWith', ite_eq_left (by simp [s₃, s₄, hj])]
  refine ⟨?_, ?_, ?_⟩
  · rw [at0_four _ (by omega), hy₁, hy₂, hy₃, hy₄, (linear_eval _ _ _).2, (linear_eval _ _ _).2,
      (linear_eval _ _ _).2, (linear_eval _ _ _).2, (three_getD _ _ _ hi).1,
      (three_getD _ _ _ hi).1, (three_getD _ _ _ hi).1, (three_getD _ _ _ hi).1, nU3, ht]
    simp [hnone]
  · rw [at0_four _ (by omega), hy₁, hy₂, hy₃, hy₄, (linear_eval _ _ _).2, (linear_eval _ _ _).2,
      (linear_eval _ _ _).2, (linear_eval _ _ _).2, (three_getD _ _ _ hi).2.1,
      (three_getD _ _ _ hi).2.1, (three_getD _ _ _ hi).2.1, (three_getD _ _ _ hi).2.1, nU2, ht,
      hU0]
    simp [hnone, hz i hi]
  · rw [at0_four _ (by omega), hy₁, hy₂, hy₃, hy₄, (linear_eval _ _ _).2, (linear_eval _ _ _).2,
      (linear_eval _ _ _).2, (linear_eval _ _ _).2, (three_getD _ _ _ hi).2.2,
      (three_getD _ _ _ hi).2.2, (three_getD _ _ _ hi).2.2, (three_getD _ _ _ hi).2.2, nU2, nU4,
      ht, ht, hU0]
    simp [hnone, hz i hi]

/-! ### One period -/

/-- The inputs of the graph of a period. -/
noncomputable def input (L : Flow) (z v e d w : ℕ → ℝ) : Array ℝ :=
  L.toPlant.input z v e ++ vec L.n d ++ vec L.n w

section entries

variable (L) (z v e d w : ℕ → ℝ)

lemma input_front {j : ℕ} (h : j < L.n + L.m + L.n) :
    at0 (L.input z v e d w) j = at0 (L.toPlant.input z v e) j := by
  simp only [input, at0_append, Array.size_append, vec_size, Plant.input_size]
  rw [ite_eq_left (by omega), ite_eq_left h]

lemma input_d {j : ℕ} (h : j < L.n) :
    at0 (L.input z v e d w) (L.n + L.m + L.n + j) = d j := by
  simp only [input, at0_append, Array.size_append, vec_size, Plant.input_size]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), at0_vec, Nat.add_sub_cancel_left,
    ite_eq_left h]

lemma input_w {j : ℕ} (h : j < L.n) :
    at0 (L.input z v e d w) (L.n + L.m + L.n + L.n + j) = w j := by
  simp only [input, at0_append, Array.size_append, vec_size, Plant.input_size]
  rw [ite_eq_right (by omega), at0_vec, Nat.add_sub_cancel_left, ite_eq_left h]

end entries

lemma ofZ_add (F : Frame) (z d : ℕ → ℝ) (i : ℕ) :
    ofZ F (fun j => z j + d j) i = ofZ F z i + ofZ F d i := by
  simp only [ofZ, mul_add, sum_add_distrib]

/-- During the period, the plant takes no reciprocal of 0. -/
lemma recip_spec (hf : Tangent.smooth L.f = true) {S : Stage} (hr : L.recipOk S = true)
    {I : Array ℝ} (hI : BoxA (L.box S).1 (L.box S).2 I) {z v e d : ℕ → ℝ}
    (hz : ∀ j < L.n, at0 I j = z j) (hv : ∀ j < L.m, at0 I (L.n + j) = v j)
    (he : ∀ j < L.n, at0 I (L.n + L.m + j) = e j)
    (hd : ∀ j < L.n, at0 I (L.n + L.m + L.n + j) = d j) {X : ℕ → ℝ}
    (hX : ∀ i < L.n, X i = ofZ L.toFrame z i + ofZ L.toFrame d i) :
    ∀ i < L.f.size, ∀ s, L.f.getD i default = .recip s →
      ∀ c < (node (gRun L.f.toList (L.joint X
        fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j)) s).size,
        at0 (node (gRun L.f.toList (L.joint X
          fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j)) s) c ≠ 0 := by
  set uv : ℕ → ℝ := fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j with huv
  intro i hi s hs
  have hget : L.f[i]? = some (.recip s) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at hs
    rw [Array.getElem?_eq_getElem hi, hs]
  simp only [recipOk, Bool.or_eq_true, Bool.and_eq_true] at hr
  rcases hr with hr | ⟨hr1, hr2⟩
  · rw [Array.all_eq_true] at hr
    have := hr i hi
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hget
    simp [hget] at this
  · obtain ⟨-, -, -, m4⟩ := middle_spec hz hv he hd
    have hlen : (L.middle.take L.laterAt).length = L.laterAt := by
      rw [List.length_take, middle_length]; omega
    have hmem := gEval_mem_gBounds (L.middle.take L.laterAt) hI hr1
    simp only [gBounds, hlen] at hmem
    have hnode : gEval (L.middle.take L.laterAt) I = L.joint X uv := by
      rw [gEval, hlen]
      have h1 := foldl_node (L.middle.take L.laterAt) #[I]
      have h2 := (foldl_node (L.middle.drop L.laterAt)
        ((L.middle.take L.laterAt).foldl pushOp #[I])).2 L.laterAt
        (by rw [show ((L.middle.take L.laterAt).foldl pushOp #[I]).size = _ from h1.1, hlen]
            simp)
      have h3 : (L.middle.drop L.laterAt).foldl pushOp
          ((L.middle.take L.laterAt).foldl pushOp #[I]) = L.middle.foldl pushOp #[I] := by
        rw [← List.foldl_append, List.take_append_drop]
      change node ((L.middle.take L.laterAt).foldl pushOp #[I]) _ = _
      refine (h2.symm.trans ?_)
      change node ((L.middle.drop L.laterAt).foldl pushOp
        ((L.middle.take L.laterAt).foldl pushOp #[I])) _ = _
      rw [h3]
      have h4 := m4 0 (Nat.zero_le _)
      rw [Nat.add_zero] at h4
      rw [h4]
      refine ((foldl_node L.f.toList #[_]).2 0 (by simp)).trans ?_
      simp only [node, Array.getD_eq_getD_getElem?, List.size_toArray, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.lt_one_iff, getElem?_pos, List.getElem_toArray,
        List.getElem_cons_zero, Option.getD_some]
      exact vec_congr fun j _ => by
        split_ifs with hj
        · exact (hX j hj).symm
        · rfl
    rw [hnode] at hmem
    refine recip_ne hmem hr2 (i := i) (by simpa using hget) ?_
    have := Tangent.smooth_wf hf
    simp only [GraphProof.wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
    exact this i hi s (by rw [hs]; simp [reads])

/-- A bound of second order in the part `r` of the period that has gone, from its values at the
start and at the end, and from the Euler step `z + g`. -/
lemma blend_le {r z g p E q d : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hz : z ≤ E) (hg : z + g ≤ E - p)
    (hq : q ≤ E) (hd : d ≤ r * (g + p) + r ^ 2 * (q - p - z - g)) : z + d ≤ E := by
  have a1 : 0 ≤ (1 - r) * (E - z) := mul_nonneg (by linarith) (by linarith)
  have a2 : 0 ≤ r * (1 - r) * (E - p - z - g) :=
    mul_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
  have a3 : 0 ≤ r ^ 2 * (E - q) := mul_nonneg (sq_nonneg r) (by linarith)
  nlinarith

/-- `blend_le` from below. -/
lemma blend_ge {r z g p E q d : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hz : E ≤ z) (hg : E + p ≤ z + g)
    (hq : E ≤ q) (hd : r * (g - p) + r ^ 2 * (q + p - z - g) ≤ d) : E ≤ z + d := by
  have := blend_le (r := r) (z := -z) (g := -g) (p := p) (E := -E) (q := -q) (d := -d) h0 h1
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

/-- **One period**: from a state of the region `start`, a motion with the command held is in the
region `during` at every time of the period, and in the next region at its end. -/
theorem period_mem (hT : inverseOk L.toFrame = true) (hh : 0 < L.period)
    (hf : Tangent.smooth L.f = true) (hW : ∀ i < L.n, 0 ≤ at0 L.W i) {S : Stage} {S' : Region}
    {tr : GraphProof.Tree} (h : GraphFast.check (L.query S S') tr = true)
    (hr : L.recipOk S = true) (hS : L.stageOk S S' = true) {x : ℝ → Array ℝ} {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ a + L.period) (hx : In L.toFrame S.start (x a)) (hH : L.Held x a b) :
    (∀ t ∈ Icc a b, In L.toFrame S.during (x t)) ∧
      (b = a + L.period → In L.toFrame S' (x b)) := by
  obtain ⟨-, z, hz, hxz⟩ := hx
  obtain ⟨v, e, hv, he, w, hw, hsz, hcont, hder⟩ := hH
  have hh' : (0 : ℝ) < L.period := by exact_mod_cast hh
  have hxz' : ∀ i < L.n, at0 (x a) i = ofZ L.toFrame z i := hxz
  simp only [stageOk, inside, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hS
  obtain ⟨⟨hD0, hS1⟩, hS2⟩ := hS
  -- the change of the coordinates since the start
  set d : ℝ → ℕ → ℝ := fun t i =>
    ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * (at0 (x t) k - at0 (x a) k) with hd
  have hxd : ∀ t, ∀ i < L.n, at0 (x t) i = ofZ L.toFrame z i + ofZ L.toFrame (d t) i :=
    fun t i hi => by
      rw [hd, ofZ_inverse hT (fun k => at0 (x t) k - at0 (x a) k) hi, hxz' i hi]; ring
  -- what the plant gives, and its coordinates
  set F : ℝ → Array ℝ := fun t => L.out (at0 (x t)) (ofZ L.toFrame z) v e with hF
  have hFa : ∀ t, L.out (at0 (x t)) (at0 (x a)) v e = F t := fun t =>
    Plant.out_congr (fun _ _ => rfl) hxz' v e
  simp only [hFa] at hder
  set G : ℝ → ℕ → ℝ := fun t i => ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 (F t) k with hG
  set o : ℝ → ℕ → ℝ := fun t i => ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * w t k with ho
  have hd' : ∀ t ∈ Ico a b, ∀ i < L.n,
      HasDerivWithinAt (fun s => d s i) (G t i + o t i) (Ici t) t := fun t ht i _ => by
    have : HasDerivWithinAt (fun s => d s i) (∑ k ∈ range L.n, (ent L.Ti i k : ℝ) *
        (at0 (F t) k + w t k)) (Ici t) t := by
      simp only [hd]
      exact HasDerivWithinAt.fun_sum fun k hk =>
        ((hder t ht k (mem_range.1 hk)).sub_const _).const_mul _
    refine this.congr_deriv ?_
    simp only [hG, ho, mul_add, sum_add_distrib]
  have hdc : ∀ i < L.n, ContinuousOn (fun s => d s i) (Icc a b) := fun i _ => by
    simp only [hd]
    exact continuousOn_finsetSum _ fun k hk =>
      continuousOn_const.mul ((hcont k (mem_range.1 hk)).sub continuousOn_const)
  have hda : ∀ i, d a i = 0 := fun i => by simp [hd]
  have hop : ∀ t ∈ Ico a b, ∀ i, |o t i| ≤ L.push i := fun t ht i => Plant.abs_push (hw t ht) i
  -- the inputs of the graph
  have hbox : ∀ t (w' : ℕ → ℝ), (∀ i < L.n, |w' i| ≤ at0 L.W i) →
      (∀ i < L.n, ((at0 S.drift.1 i : ℚ) : ℝ) ≤ d t i ∧ d t i ≤ (at0 S.drift.2 i : ℚ)) →
      BoxA (L.box S).1 (L.box S).2 (L.input z v e (d t) w') := fun t w' hw' hdt => by
    refine boxA_append (boxA_append (Plant.input_box hz hv he) (boxA_vec hdt)) ?_
    exact boxA_vec fun j hj => by have := abs_le.1 (hw' j hj); push_cast; exact this
  have iz : ∀ t w', ∀ j < L.n, at0 (L.input z v e (d t) w') j = z j := fun t w' j hj => by
    rw [L.input_front _ _ _ _ _ (by omega), L.toPlant.input_z _ _ _ hj]
  have iv : ∀ t w', ∀ j < L.m, at0 (L.input z v e (d t) w') (L.n + j) = v j := fun t w' j hj => by
    rw [L.input_front _ _ _ _ _ (by omega), L.toPlant.input_v _ _ _ hj]
  have ie : ∀ t w', ∀ j < L.n, at0 (L.input z v e (d t) w') (L.n + L.m + j) = e j :=
    fun t w' j hj => by
      rw [L.input_front _ _ _ _ _ (by omega), L.toPlant.input_e _ _ _ hj]
  -- no reciprocal of 0
  set uv : ℕ → ℝ := fun j => at0 (L.command (ofZ L.toFrame z) e) j + v j
  have hrec : ∀ t,
      (∀ i < L.n, ((at0 S.drift.1 i : ℚ) : ℝ) ≤ d t i ∧ d t i ≤ (at0 S.drift.2 i : ℚ)) →
      ∀ i < L.f.size, ∀ s, L.f.getD i default = .recip s →
        ∀ c < (node (gRun L.f.toList (L.joint (at0 (x t)) uv)) s).size,
          at0 (node (gRun L.f.toList (L.joint (at0 (x t)) uv)) s) c ≠ 0 := fun t hdt =>
    recip_spec hf hr (hbox t (fun _ => 0) (fun i hi => by simpa using hW i hi) hdt) (iz t _)
      (iv t _) (ie t _) (fun j hj => L.input_d z v e (d t) (fun _ => 0) hj) (hxd t)
  -- what the claims say at a time where the change is in its box
  have claims : ∀ t ∈ Ico a b,
      (∀ i < L.n, ((at0 S.drift.1 i : ℚ) : ℝ) ≤ d t i ∧ d t i ≤ (at0 S.drift.2 i : ℚ)) →
      ∃ D : Array ℝ, (∀ c, HasDerivWithinAt (fun s => at0 (F s) c) (at0 D c) (Ici t) t) ∧
        ∀ i < L.n,
          ((at0 S.drift.1 i : ℚ) : ℝ) + L.period * L.push i ≤ L.period * G t i ∧
          L.period * G t i ≤ (at0 S.drift.2 i : ℚ) - L.period * L.push i ∧
          ((at0 S.during.1 i : ℚ) : ℝ) + L.period * L.push i ≤ z i + L.period * G a i ∧
          z i + L.period * G a i ≤ (at0 S.during.2 i : ℚ) - L.period * L.push i ∧
          ((at0 S'.1 i : ℚ) : ℝ) + L.period * L.push i ≤ z i + L.period * G a i +
            (L.period : ℝ) * L.period / 2 * ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 D k ∧
          z i + L.period * G a i + (L.period : ℝ) * L.period / 2 *
            ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 D k ≤
              (at0 S'.2 i : ℚ) - L.period * L.push i := by
    intro t ht hdt
    obtain ⟨D, hD, hout⟩ := ops_spec hf (iz t (w t)) (iv t (w t)) (ie t (w t))
      (fun j hj => L.input_d z v e (d t) (w t) hj) (fun j hj => L.input_w z v e (d t) (w t) hj)
      (X := fun s => at0 (x s)) (S := Ici t) (t := t) (hxd t) (hder t ht) (hrec t hdt)
    refine ⟨D, hD, fun i hi => ?_⟩
    have hc := GraphFast.sound_all h rfl (hbox t (w t) (hw t ht) hdt)
    have e1 : (L.query S S').ops.toList = L.ops := rfl
    rw [e1] at hc
    obtain ⟨o1, o2, o3⟩ := hout i hi
    have c1 := within_spec hc (i := i) (by omega)
    have c2 := within_spec hc (i := L.n + i) (by omega)
    have c3 := within_spec hc (i := 2 * L.n + i) (by omega)
    have hGa : ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) *
        at0 (L.out (ofZ L.toFrame z) (ofZ L.toFrame z) v e) k = G a i := by
      simp only [hG, hF]
      rw [Plant.out_congr hxz' (fun _ _ => rfl)]
    rw [o1] at c1
    rw [o2, hGa] at c2
    rw [o3, hGa] at c3
    have m1 : i % L.n = i := Nat.mod_eq_of_lt hi
    have m2 : (L.n + i) % L.n = i := by rw [Nat.add_mod_left, m1]
    have m3 : (2 * L.n + i) % L.n = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, m1]
    simp only [m1, hi, ↓reduceIte] at c1
    simp only [m2, show ¬ L.n + i < L.n by omega, show L.n + i < 2 * L.n by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at c2
    simp only [m3, show ¬ 2 * L.n + i < L.n by omega, show ¬ 2 * L.n + i < 2 * L.n by omega,
      ↓reduceIte, Nat.add_sub_cancel_left] at c3
    push_cast at c1 c2 c3
    exact ⟨c1.1, c1.2, c2.1, c2.2, c3.1, c3.2⟩
  -- the change stays in its box
  have hstay : ∀ t ∈ Icc a b, ∀ i < L.n,
      ((at0 S.drift.1 i : ℚ) : ℝ) ≤ d t i ∧ d t i ≤ (at0 S.drift.2 i : ℚ) := by
    refine no_escape (d' := fun t i => G t i + o t i) hh' hb hdc hd' (fun i _ => hda i)
      (fun i hi => by exact_mod_cast (hD0 i hi).1)
      (fun i hi => by exact_mod_cast (hD0 i hi).2)
      fun t ht hdt i hi => ?_
    obtain ⟨D, -, hc⟩ := claims t ht hdt
    obtain ⟨c1, c2, -⟩ := hc i hi
    have := abs_le.1 (hop t ht i)
    constructor <;> nlinarith
  have hsub : ∀ t ∈ Ico a b, t ∈ Icc a b := fun t ht => ⟨ht.1, ht.2.le⟩
  have hin : ∀ (R : Region) (t : ℝ), t ∈ Icc a b →
      (∀ i < L.n, ((at0 R.1 i : ℚ) : ℝ) ≤ z i + d t i ∧ z i + d t i ≤ (at0 R.2 i : ℚ)) →
      In L.toFrame R (x t) := fun R t ht hR =>
    ⟨hsz t ht, fun i => z i + d t i, hR, fun i hi => by
      rw [hxd t i hi, ← ofZ_add]; rfl⟩
  -- the state at each time, from the Euler step and the term of second order
  have hsq : (0 : ℝ) < L.period * L.period / 2 := by positivity
  have main : ∀ i < L.n, ∃ up dn : ℝ,
      up * (L.period : ℝ) ^ 2 / 2 = at0 S'.2 i - L.period * L.push i - z i - L.period * G a i ∧
      dn * (L.period : ℝ) ^ 2 / 2 = at0 S'.1 i + L.period * L.push i - z i - L.period * G a i ∧
      ∀ t ∈ Icc a b,
        d t i ≤ (G a i + L.push i) * (t - a) + up * (t - a) ^ 2 / 2 ∧
        (G a i - L.push i) * (t - a) + dn * (t - a) ^ 2 / 2 ≤ d t i := by
    intro i hi
    choose! D hD hc using fun t (ht : t ∈ Ico a b) => claims t ht (hstay t (hsub t ht))
    have hGder : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => G s i)
        (∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 (D t) k) (Ici t) t := fun t ht => by
      simp only [hG]
      exact HasDerivWithinAt.fun_sum fun k _ => (hD t ht k).const_mul _
    have hGc : ContinuousOn (fun s => G s i) (Icc a b) := fun t ht => by
      have := (Tangent.continuous_node (S := Icc a b) (t := t)
        (X := fun s => L.joint (at0 (x s)) uv) hf (fun s => vec_size _ _) (hrec t (hstay t ht))
        (fun c => by
          simp only [Plant.joint, at0_vec]
          split_ifs with h1 h2
          · exact hcont c h2 t ht
          · exact continuousWithinAt_const
          · exact continuousWithinAt_const) L.f.size le_rfl).2
      simp only [hG]
      refine tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul ?_
      simp only [hF, Plant.out_node]
      exact this k
    set P : ℝ := ((L.push i : ℚ) : ℝ) with hP
    set up : ℝ := (at0 S'.2 i - L.period * P - z i - L.period * G a i) /
      (L.period * L.period / 2) with hup
    set dn : ℝ := (at0 S'.1 i + L.period * P - z i - L.period * G a i) /
      (L.period * L.period / 2) with hdn
    have b1 : ∀ t ∈ Ico a b, ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 (D t) k ≤ up :=
      fun t ht => by
        rw [hup, le_div_iff₀ hsq, mul_comm]
        linarith [(hc t ht i hi).2.2.2.2.2]
    have b2 : ∀ t ∈ Ico a b, dn ≤ ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 (D t) k :=
      fun t ht => by
        rw [hdn, div_le_iff₀ hsq, mul_comm]
        linarith [(hc t ht i hi).2.2.2.2.1]
    refine ⟨up, dn, by rw [hup]; field_simp, by rw [hdn]; field_simp, fun t ht => ?_⟩
    exact second_order (hdc i hi) (fun r hr => hd' r hr i hi) (hda i) hGc hGder
      (fun r hr => ⟨b2 r hr, b1 r hr⟩) (fun r hr => hop r hr i) ht
  refine ⟨fun t ht => hin _ t ht fun i hi => ?_, fun hbe => hin _ b ⟨hab, le_rfl⟩ fun i hi => ?_⟩
  · obtain ⟨up, dn, u1, u2, hm⟩ := main i hi
    obtain ⟨f1, f2⟩ := hm t ht
    rcases eq_or_lt_of_le hab with rfl | hlt
    · obtain rfl : t = a := le_antisymm ht.2 ht.1
      rw [hda, add_zero]
      exact ⟨le_trans (by exact_mod_cast (hS1 i hi).1) (hz i hi).1,
        le_trans (hz i hi).2 (by exact_mod_cast (hS1 i hi).2)⟩
    have haI : a ∈ Ico a b := ⟨le_rfl, hlt⟩
    obtain ⟨D, -, hc⟩ := claims a haI (hstay a (hsub a haI))
    obtain ⟨-, -, c1, c2, -⟩ := hc i hi
    have e1 : ((at0 S.during.1 i : ℚ) : ℝ) ≤ z i :=
      le_trans (by exact_mod_cast (hS1 i hi).1) (hz i hi).1
    have e2 : z i ≤ (at0 S.during.2 i : ℚ) :=
      le_trans (hz i hi).2 (by exact_mod_cast (hS1 i hi).2)
    have e3 : ((at0 S.during.1 i : ℚ) : ℝ) ≤ (at0 S'.1 i : ℚ) := by exact_mod_cast (hS2 i hi).1
    have e4 : ((at0 S'.2 i : ℚ) : ℝ) ≤ (at0 S.during.2 i : ℚ) := by exact_mod_cast (hS2 i hi).2
    -- the part of the period that has gone
    obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ t - a = r * L.period :=
      ⟨(t - a) / L.period, div_nonneg (by linarith [ht.1]) hh'.le,
        (div_le_one hh').2 (by linarith [ht.2]), by field_simp⟩
    rw [hr] at f1 f2
    have k1 : up * (r * (L.period : ℝ)) ^ 2 / 2 = r ^ 2 * (up * (L.period : ℝ) ^ 2 / 2) := by ring
    have k2 : dn * (r * (L.period : ℝ)) ^ 2 / 2 = r ^ 2 * (dn * (L.period : ℝ) ^ 2 / 2) := by ring
    rw [k1, u1] at f1
    rw [k2, u2] at f2
    exact ⟨blend_ge hr0 hr1 e1 c1 e3 (by linarith), blend_le hr0 hr1 e2 c2 e4 (by linarith)⟩
  · obtain ⟨up, dn, u1, u2, hm⟩ := main i hi
    obtain ⟨f1, f2⟩ := hm b ⟨hab, le_rfl⟩
    have hba : b - a = L.period := by linarith
    rw [hba] at f1 f2
    rw [u1] at f1
    rw [u2] at f2
    constructor <;> nlinarith

/-! ### Every instant -/

variable {Ss : List Stage} {ls : List (Array ℚ × ℚ)} {ts : List GraphProof.Tree}

/-- **From the first region, the state is at every real time where the certificate says**: at the
start of period `k`, in the region `start` of the stage number `min k N`, and during the whole
period in its region `during`. `x` is any motion of the loop until any time `H`, whatever the
disturbance at each instant and the errors at each sample, within their bounds. -/
theorem stays (h : L.check Ss ls ts = true) {x : ℝ → Array ℝ} {H : ℝ}
    (h0 : In L.toFrame (region Ss 0).start (x 0)) (hx : L.Motion x H) (k : ℕ)
    (hk : k * (L.period : ℝ) ≤ H) :
    In L.toFrame (region Ss k).start (x (k * (L.period : ℝ))) ∧
      ∀ t, k * (L.period : ℝ) ≤ t → t ≤ (k + 1) * (L.period : ℝ) → t ≤ H →
        In L.toFrame (region Ss k).during (x t) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hT, hh⟩, hf⟩, hW⟩, hne⟩, hlen⟩, hall⟩, hS⟩ := h
  have hh' : (0 : ℝ) < L.period := by exact_mod_cast hh
  have hW' : ∀ i < L.n, 0 ≤ at0 L.W i := by
    simpa only [List.all_eq_true, List.mem_range, decide_eq_true_eq] using hW
  rw [List.all_eq_true] at hS
  have step : ∀ k : ℕ, k * (L.period : ℝ) ≤ H →
      In L.toFrame (region Ss k).start (x (k * (L.period : ℝ))) →
      (∀ t ∈ Icc (k * (L.period : ℝ)) (min ((k + 1) * (L.period : ℝ)) H),
        In L.toFrame (region Ss k).during (x t)) ∧
      (min ((k + 1) * (L.period : ℝ)) H = k * (L.period : ℝ) + L.period →
        In L.toFrame (region Ss (k + 1)).start (x (min ((k + 1) * (L.period : ℝ)) H))) := by
    intro k hk hin
    obtain ⟨tr, this⟩ := chain (ok := fun p t => L.stageOk p.1 p.2.start &&
      GraphFast.check (L.query p.1 p.2.start) t) hne hlen hall k
    simp only [Bool.and_eq_true] at this
    have hSk := hS _ (region_mem hne k)
    simp only [Bool.and_eq_true] at hSk
    exact period_mem hT hh hf hW' this.2 hSk.1 this.1 (le_min (by nlinarith) hk)
      ((min_le_left _ _).trans (by linarith)) hin (hx k hk)
  have start : ∀ k : ℕ, k * (L.period : ℝ) ≤ H →
      In L.toFrame (region Ss k).start (x (k * (L.period : ℝ))) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have hm : min ((k + 1) * (L.period : ℝ)) H = (k + 1) * (L.period : ℝ) := min_eq_left hk
      have := (step k (by nlinarith) (ih (by nlinarith))).2 (by rw [hm]; ring)
      rwa [hm] at this
  exact ⟨start k hk, fun t h1 h2 h3 => (step k hk (start k hk)).1 t ⟨h1, le_min h2 h3⟩⟩

/-- **Every limit holds at every real time** until any time `H`. -/
theorem limits (h : L.check Ss ls ts = true) {x : ℝ → Array ℝ} {H : ℝ}
    (h0 : In L.toFrame (region Ss 0).start (x 0)) (hx : L.Motion x H) {t : ℝ} (ht0 : 0 ≤ t)
    (htH : t ≤ H) : ∀ l ∈ ls, ∑ i ∈ range L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 (x t) i ≤ l.2 := by
  intro l hl
  have h' := h
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at h'
  have hh : (0 : ℝ) < L.period := by exact_mod_cast h'.1.1.1.1.1.1.2
  -- the period of `t`
  have k1 : ⌊t / L.period⌋₊ * (L.period : ℝ) ≤ t := by
    have := Nat.floor_le (div_nonneg ht0 hh.le)
    rwa [le_div_iff₀ hh] at this
  have k2 : t ≤ (⌊t / L.period⌋₊ + 1) * (L.period : ℝ) := by
    have := (Nat.lt_floor_add_one (t / L.period)).le
    rwa [div_le_iff₀ hh] at this
  have hin := (stays h h0 hx _ (k1.trans htH)).2 t k1 k2 htH
  exact limit_mem ((h'.2 _ (region_mem h'.1.1.1.2 _)).2 l hl) hin

end Flow

end NeuralLoop

end Control

end Englib
