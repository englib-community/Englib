/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The divergence theorem on a box in three dimensions

A point is `(x, (y, z)) : ℝ × ℝ × ℝ`. The box is `[a, b] × [c, d] × [e, f]`. For a field
`(F, G, H)` that is differentiable at every point of the closed box, with derivatives continuous
there, the integral of `∂F/∂x + ∂G/∂y + ∂H/∂z` over the box equals the flow of `(F, G, H)` out
through its six faces.

The proof: along `x`, the fundamental theorem of calculus on each line; along `y` and `z`, the
two-dimensional divergence theorem (Mathlib) on each slice `x = constant`; Fubini's theorem joins
the pieces.

## Main statements

* `Div3.integral_divergence_box`: **the divergence theorem on a box**.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Englib

/-! ### A width that shrinks to 0 -/

/-- The width cut off each side, `(b − a) / (2 (n + 2))`: small, and shrinking to 0. -/
noncomputable def cut (a b : ℝ) (n : ℕ) : ℝ := (b - a) / (2 * ((n : ℝ) + 2))

/-- The cut is positive. -/
lemma cut_pos {a b : ℝ} (h : a < b) (n : ℕ) : 0 < cut a b n := by
  unfold cut; apply div_pos (by linarith); positivity

/-- After the cut, the interval is still not empty. -/
lemma cut_lt {a b : ℝ} (h : a < b) (n : ℕ) : a + cut a b n < b - cut a b n := by
  have : cut a b n ≤ (b - a) / 4 := by
    unfold cut
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith

/-- The cut shrinks as `n` grows. -/
lemma cut_anti {a b : ℝ} (h : a < b) : Antitone (cut a b) := by
  intro m n hmn
  unfold cut
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  linarith

/-- The cut tends to 0. -/
lemma cut_tendsto (a b : ℝ) : Tendsto (cut a b) atTop (𝓝 0) := by
  unfold cut
  apply tendsto_const_nhds.div_atTop
  apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop

/-- Every point strictly inside `(a, b)` is eventually inside `[a + cut, b − cut]`. -/
lemma cut_eventually {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ n, a + cut a b n < t ∧ t < b - cut a b n := by
  have e : ∀ᶠ n in atTop, cut a b n < min (t - a) (b - t) :=
    (cut_tendsto a b).eventually (gt_mem_nhds (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
  obtain ⟨n, hn⟩ := e.exists
  exact ⟨n, by linarith [min_le_left (t - a) (b - t)], by linarith [min_le_right (t - a) (b - t)]⟩

namespace Div3

/-- The unit vector along `x`. -/
def ux : ℝ × ℝ × ℝ := (1, 0, 0)

/-- The unit vector along `y`. -/
def uy : ℝ × ℝ × ℝ := (0, 1, 0)

/-- The unit vector along `z`. -/
def uz : ℝ × ℝ × ℝ := (0, 0, 1)

/-- The box `[a, b] × [c, d] × [e, f]`. -/
def box (a b c d e f : ℝ) : Set (ℝ × ℝ × ℝ) := Icc (a, (c, e)) (b, (d, f))

lemma box_eq (a b c d e f : ℝ) : box a b c d e f = Icc a b ×ˢ Icc (c, e) (d, f) := by
  rw [box, Icc_prod_Icc]

/-- Fubini on a rectangle, for a function continuous on it: the integral is the iterated one. -/
lemma rect_iter {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (a, c) (b, d))) :
    ∫ p in Icc (a, c) (b, d), φ p = ∫ x in a..b, ∫ y in c..d, φ (x, y) := by
  have hint : IntegrableOn φ (Icc a b ×ˢ Icc c d) := by
    rw [Icc_prod_Icc]; exact hφ.integrableOn_compact isCompact_Icc
  rw [← Icc_prod_Icc, Measure.volume_eq_prod, setIntegral_prod _ hint,
    intervalIntegral.integral_of_le hab, setIntegral_congr_set (Ioc_ae_eq_Icc).symm]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [intervalIntegral.integral_of_le hcd, setIntegral_congr_set (Ioc_ae_eq_Icc).symm]

/-- The inner integral of a function continuous on a rectangle is integrable in the outer
variable. -/
lemma rect_inner {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (a, c) (b, d))) :
    IntervalIntegrable (fun x => ∫ y in c..d, φ (x, y)) volume a b := by
  have hint : Integrable φ ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Icc_prod_Icc]
    exact hφ.integrableOn_compact isCompact_Icc
  have h := hint.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hcd, setIntegral_congr_set (Ioc_ae_eq_Icc)]

/-- Fubini on a box, with `x` outermost. -/
lemma box_x {a b c d e f : ℝ} {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (box a b c d e f)) :
    ∫ w in box a b c d e f, φ w = ∫ x in Icc a b, ∫ v in Icc (c, e) (d, f), φ (x, v) := by
  have hint : IntegrableOn φ (Icc a b ×ˢ Icc (c, e) (d, f)) := by
    rw [← box_eq]; exact hφ.integrableOn_compact isCompact_Icc
  rw [box_eq, Measure.volume_eq_prod, setIntegral_prod _ hint]

/-- Fubini on a box, with `x` innermost. -/
lemma box_v {a b c d e f : ℝ} {φ : ℝ × ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (box a b c d e f)) :
    ∫ w in box a b c d e f, φ w = ∫ v in Icc (c, e) (d, f), ∫ x in Icc a b, φ (x, v) := by
  have hint : IntegrableOn (fun p : (ℝ × ℝ) × ℝ => φ p.swap) (Icc (c, e) (d, f) ×ˢ Icc a b) := by
    have hc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => φ p.swap) (Icc (c, e) (d, f) ×ˢ Icc a b) := by
      refine hφ.comp continuous_swap.continuousOn fun p hp => ?_
      rw [box_eq]; exact ⟨hp.2, hp.1⟩
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [box_eq, Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hint]
  rfl

lemma mem_box {a b c d e f x : ℝ} {v : ℝ × ℝ} (hx : x ∈ Icc a b) (hv : v ∈ Icc (c, e) (d, f)) :
    (x, v) ∈ box a b c d e f := by
  rw [box_eq]; exact ⟨hx, hv⟩

lemma mem_rect {a b c d : ℝ} {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc c d) :
    (x, y) ∈ Icc (a, c) (b, d) := by
  rw [← Icc_prod_Icc]; exact ⟨hx, hy⟩

variable {a b c d e f : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)

include hab in
/-- The `x` part: `∫ ∂F/∂x` over the box is the flow of `F` through the two faces `x = a, b`. -/
lemma part_x (F : ℝ × ℝ × ℝ → ℝ) (F' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ)
    (hd : ∀ w ∈ box a b c d e f, HasFDerivAt F (F' w) w)
    (hc : ContinuousOn F' (box a b c d e f)) :
    ∫ w in box a b c d e f, F' w ux = ∫ v in Icc (c, e) (d, f), (F (b, v) - F (a, v)) := by
  have hφ : ContinuousOn (fun w => F' w ux) (box a b c d e f) :=
    hc.clm_apply continuousOn_const
  rw [box_v hφ]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => F (x, v))
    (f' := fun x => F' (x, v) ux) (fun x hx => ?_) ?_
  · rw [uIcc_of_le hab] at hx
    exact ((hd (x, v) (mem_box hx hv)).comp x (hasFDerivAt_prodMk_left x v)).hasDerivAt
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hφ.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => mem_box hx hv

lemma ioo_rect {c d e f : ℝ} {v : ℝ × ℝ} (hv : v ∈ Ioo c d ×ˢ Ioo e f) :
    v ∈ Icc (c, e) (d, f) :=
  ⟨Prod.mk_le_mk.2 ⟨hv.1.1.le, hv.2.1.le⟩, Prod.mk_le_mk.2 ⟨hv.1.2.le, hv.2.2.le⟩⟩

include hab hcd hef in
/-- The `y` and `z` parts: `∫ (∂G/∂y + ∂H/∂z)` over the box is the flow of `G` through the faces
`y = c, d` and of `H` through the faces `z = e, f`. -/
lemma part_yz (G H : ℝ × ℝ × ℝ → ℝ) (G' H' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ)
    (hdG : ∀ w ∈ box a b c d e f, HasFDerivAt G (G' w) w)
    (hdH : ∀ w ∈ box a b c d e f, HasFDerivAt H (H' w) w)
    (hcG : ContinuousOn G' (box a b c d e f)) (hcH : ContinuousOn H' (box a b c d e f)) :
    ∫ w in box a b c d e f, (G' w uy + H' w uz) =
      (∫ p in Icc (a, e) (b, f), (G (p.1, (d, p.2)) - G (p.1, (c, p.2)))) +
        ∫ p in Icc (a, c) (b, d), (H (p.1, (p.2, f)) - H (p.1, (p.2, e))) := by
  have cG : ContinuousOn G (box a b c d e f) := fun w hw =>
    (hdG w hw).continuousAt.continuousWithinAt
  have cH : ContinuousOn H (box a b c d e f) := fun w hw =>
    (hdH w hw).continuousAt.continuousWithinAt
  have hφ : ContinuousOn (fun w => G' w uy + H' w uz) (box a b c d e f) :=
    (hcG.clm_apply continuousOn_const).add (hcH.clm_apply continuousOn_const)
  have hle : (c, e) ≤ (d, f) := Prod.mk_le_mk.2 ⟨hcd, hef⟩
  -- On each slice `x = constant`, the two-dimensional divergence theorem.
  have slice : ∀ x ∈ Icc a b, ∫ v in Icc (c, e) (d, f), (G' (x, v) uy + H' (x, v) uz) =
      (((∫ y in c..d, H (x, (y, f))) - ∫ y in c..d, H (x, (y, e))) +
        ∫ z in e..f, G (x, (d, z))) - ∫ z in e..f, G (x, (c, z)) := by
    intro x hx
    have hs : MapsTo (fun v : ℝ × ℝ => (x, v)) (Icc (c, e) (d, f)) (box a b c d e f) :=
      fun v hv => mem_box hx hv
    have cl : Continuous fun v : ℝ × ℝ => (x, v) := continuous_const.prodMk continuous_id
    have hi : IntegrableOn (fun v => ((G' (x, v)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
        (1, 0) + ((H' (x, v)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (0, 1))
        (Icc (c, e) (d, f)) :=
      (hφ.comp cl.continuousOn hs).integrableOn_compact isCompact_Icc
    have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun v => G (x, v))
      (fun v => H (x, v)) (fun v => (G' (x, v)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
      (fun v => (H' (x, v)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (c, e) (d, f) hle
      (cG.comp cl.continuousOn hs) (cH.comp cl.continuousOn hs)
      (fun v hv => (hdG (x, v) (hs (ioo_rect hv))).comp v (hasFDerivAt_prodMk_right x v))
      (fun v hv => (hdH (x, v) (hs (ioo_rect hv))).comp v (hasFDerivAt_prodMk_right x v)) hi
    exact h
  rw [box_x hφ, setIntegral_congr_fun measurableSet_Icc slice,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
  -- The four face terms, each a function continuous on a rectangle.
  have r1 : ContinuousOn (fun p : ℝ × ℝ => H (p.1, (p.2, f))) (Icc (a, c) (b, d)) :=
    cH.comp (by fun_prop) fun p hp => by
      rw [← Icc_prod_Icc] at hp; exact mem_box hp.1 (mem_rect hp.2 ⟨hef, le_rfl⟩)
  have r2 : ContinuousOn (fun p : ℝ × ℝ => H (p.1, (p.2, e))) (Icc (a, c) (b, d)) :=
    cH.comp (by fun_prop) fun p hp => by
      rw [← Icc_prod_Icc] at hp; exact mem_box hp.1 (mem_rect hp.2 ⟨le_rfl, hef⟩)
  have r3 : ContinuousOn (fun p : ℝ × ℝ => G (p.1, (d, p.2))) (Icc (a, e) (b, f)) :=
    cG.comp (by fun_prop) fun p hp => by
      rw [← Icc_prod_Icc] at hp; exact mem_box hp.1 (mem_rect ⟨hcd, le_rfl⟩ hp.2)
  have r4 : ContinuousOn (fun p : ℝ × ℝ => G (p.1, (c, p.2))) (Icc (a, e) (b, f)) :=
    cG.comp (by fun_prop) fun p hp => by
      rw [← Icc_prod_Icc] at hp; exact mem_box hp.1 (mem_rect ⟨le_rfl, hcd⟩ hp.2)
  have i1 := rect_inner hab hcd r1
  have i2 := rect_inner hab hcd r2
  have i3 := rect_inner hab hef r3
  have i4 := rect_inner hab hef r4
  rw [intervalIntegral.integral_sub ((i1.sub i2).add i3) i4,
    intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    integral_sub (r3.integrableOn_compact isCompact_Icc) (r4.integrableOn_compact isCompact_Icc),
    integral_sub (r1.integrableOn_compact isCompact_Icc) (r2.integrableOn_compact isCompact_Icc),
    rect_iter hab hcd r1, rect_iter hab hcd r2, rect_iter hab hef r3, rect_iter hab hef r4]
  ring

include hab hcd hef in
/-- **The divergence theorem on a box.** For `F`, `G`, `H` differentiable at every point of the
closed box `[a, b] × [c, d] × [e, f]`, with derivatives continuous on it, the integral of
`∂F/∂x + ∂G/∂y + ∂H/∂z` over the box equals the flow out through the six faces. -/
theorem integral_divergence_box (F G H : ℝ × ℝ × ℝ → ℝ)
    (F' G' H' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ)
    (hdF : ∀ w ∈ box a b c d e f, HasFDerivAt F (F' w) w)
    (hdG : ∀ w ∈ box a b c d e f, HasFDerivAt G (G' w) w)
    (hdH : ∀ w ∈ box a b c d e f, HasFDerivAt H (H' w) w)
    (hcF : ContinuousOn F' (box a b c d e f)) (hcG : ContinuousOn G' (box a b c d e f))
    (hcH : ContinuousOn H' (box a b c d e f)) :
    ∫ w in box a b c d e f, (F' w ux + G' w uy + H' w uz) =
      (∫ v in Icc (c, e) (d, f), (F (b, v) - F (a, v))) +
      (∫ p in Icc (a, e) (b, f), (G (p.1, (d, p.2)) - G (p.1, (c, p.2)))) +
        ∫ p in Icc (a, c) (b, d), (H (p.1, (p.2, f)) - H (p.1, (p.2, e))) := by
  have h1 : IntegrableOn (fun w => F' w ux) (box a b c d e f) :=
    (hcF.clm_apply continuousOn_const).integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun w => G' w uy + H' w uz) (box a b c d e f) :=
    ((hcG.clm_apply continuousOn_const).add (hcH.clm_apply continuousOn_const))
      |>.integrableOn_compact isCompact_Icc
  simp only [add_assoc]
  rw [integral_add h1 h2, part_x hab F F' hdF hcF, part_yz hab hcd hef G H G' H' hdG hdH hcG hcH]

/-! ### Fields that blow up along the edges of the box -/

/-- The points of `[a, b] × [c, d] × [e, f]` on one of its twelve edges: at least two of the three
coordinates are on the box's sides. -/
def edges (a b c d e f : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {w | ((w.1 = a ∨ w.1 = b) ∧ (w.2.1 = c ∨ w.2.1 = d)) ∨
    ((w.1 = a ∨ w.1 = b) ∧ (w.2.2 = e ∨ w.2.2 = f)) ∨
    ((w.2.1 = c ∨ w.2.1 = d) ∧ (w.2.2 = e ∨ w.2.2 = f))}

/-- The open box, without its faces. -/
def ibox (a b c d e f : ℝ) : Set (ℝ × ℝ × ℝ) := Ioo a b ×ˢ (Ioo c d ×ˢ Ioo e f)

lemma ne_of_mem_Ioo {a b t : ℝ} (h : t ∈ Ioo a b) : t ≠ a ∧ t ≠ b :=
  ⟨h.1.ne', h.2.ne⟩

/-- A point with `y` and `z` strictly inside is on no edge. -/
lemma not_edge_x {a b c d e f : ℝ} {w : ℝ × ℝ × ℝ} (hy : w.2.1 ∈ Ioo c d)
    (hz : w.2.2 ∈ Ioo e f) : w ∉ edges a b c d e f := by
  have := ne_of_mem_Ioo hy
  have := ne_of_mem_Ioo hz
  simp only [edges, mem_ofPred_eq]
  tauto

/-- A point with `x` and `z` strictly inside is on no edge. -/
lemma not_edge_y {a b c d e f : ℝ} {w : ℝ × ℝ × ℝ} (hx : w.1 ∈ Ioo a b)
    (hz : w.2.2 ∈ Ioo e f) : w ∉ edges a b c d e f := by
  have := ne_of_mem_Ioo hx
  have := ne_of_mem_Ioo hz
  simp only [edges, mem_ofPred_eq]
  tauto

/-- A point with `x` and `y` strictly inside is on no edge. -/
lemma not_edge_z {a b c d e f : ℝ} {w : ℝ × ℝ × ℝ} (hx : w.1 ∈ Ioo a b)
    (hy : w.2.1 ∈ Ioo c d) : w ∉ edges a b c d e f := by
  have := ne_of_mem_Ioo hx
  have := ne_of_mem_Ioo hy
  simp only [edges, mem_ofPred_eq]
  tauto

/-- Every point strictly inside `(a, b)` is eventually inside `[a + cut, b − cut]`. -/
lemma eventually_cut {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∀ᶠ n in atTop, a + cut a b n < t ∧ t < b - cut a b n := by
  have e : ∀ᶠ n in atTop, cut a b n < min (t - a) (b - t) :=
    (cut_tendsto a b).eventually (gt_mem_nhds (lt_min (by linarith [ht.1]) (by linarith [ht.2])))
  filter_upwards [e] with n hn
  exact ⟨by linarith [min_le_left (t - a) (b - t)], by linarith [min_le_right (t - a) (b - t)]⟩

/-- The open rectangle is almost all of the closed one. -/
lemma rect_ae (c d e f : ℝ) :
    (Ioo c d ×ˢ Ioo e f : Set (ℝ × ℝ)) =ᵐ[volume] Icc (c, e) (d, f) := by
  rw [← Icc_prod_Icc, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc

/-- The open box is almost all of the closed one. -/
lemma box_ae (a b c d e f : ℝ) : ibox a b c d e f =ᵐ[volume] box a b c d e f := by
  rw [ibox, box_eq, Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc (rect_ae c d e f)

/-- **A face integral, as the box shrinks to its full size.** On the rectangle
`(c, d) × (e, f)`, functions `φ n` below an integrable `g` and tending to `ψ`: their integrals over
the shrunken rectangles tend to the integral of `ψ` over the whole one. -/
lemma face_lim {c d e f : ℝ} (hcd : c < d) (hef : e < f) (φ : ℕ → ℝ × ℝ → ℝ) (ψ g : ℝ × ℝ → ℝ)
    (hg : IntegrableOn g (Icc (c, e) (d, f)))
    (hb : ∀ n, ∀ v ∈ Ioo c d ×ˢ Ioo e f, |φ n v| ≤ g v)
    (hm : ∀ n, ContinuousOn (φ n) (Ioo c d ×ˢ Ioo e f))
    (hl : ∀ v ∈ Ioo c d ×ˢ Ioo e f, Tendsto (fun n => φ n v) atTop (𝓝 (ψ v))) :
    Tendsto (fun n => ∫ v in Icc (c + cut c d n, e + cut e f n) (d - cut c d n, f - cut e f n),
      φ n v) atTop (𝓝 (∫ v in Icc (c, e) (d, f), ψ v)) := by
  have hO : MeasurableSet (Ioo c d ×ˢ Ioo e f) := measurableSet_Ioo.prod measurableSet_Ioo
  have hRO : ∀ n, Icc (c + cut c d n, e + cut e f n) (d - cut c d n, f - cut e f n) ⊆
      Ioo c d ×ˢ Ioo e f := by
    intro n v hv
    have l := Prod.le_def.1 hv.1
    have r := Prod.le_def.1 hv.2
    have h1 := cut_pos hcd n
    have h2 := cut_pos hef n
    exact ⟨⟨by linarith [l.1], by linarith [r.1]⟩, ⟨by linarith [l.2], by linarith [r.2]⟩⟩
  have hOI : Ioo c d ×ˢ Ioo e f ⊆ Icc (c, e) (d, f) := fun v hv =>
    ⟨Prod.le_def.2 ⟨hv.1.1.le, hv.2.1.le⟩, Prod.le_def.2 ⟨hv.1.2.le, hv.2.2.le⟩⟩
  have e1 : ∀ n, ∫ v in Ioo c d ×ˢ Ioo e f,
      (Icc (c + cut c d n, e + cut e f n) (d - cut c d n, f - cut e f n)).indicator (φ n) v =
      ∫ v in Icc (c + cut c d n, e + cut e f n) (d - cut c d n, f - cut e f n), φ n v := by
    intro n
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.2 (hRO n)]
  have e2 : ∫ v in Icc (c, e) (d, f), ψ v = ∫ v in Ioo c d ×ˢ Ioo e f, ψ v :=
    (setIntegral_congr_set (rect_ae c d e f)).symm
  have hg0 : ∀ v ∈ Ioo c d ×ˢ Ioo e f, 0 ≤ g v := fun v hv => (abs_nonneg _).trans (hb 0 v hv)
  have h : Tendsto (fun n => ∫ v in Ioo c d ×ˢ Ioo e f,
      (Icc (c + cut c d n, e + cut e f n) (d - cut c d n, f - cut e f n)).indicator (φ n) v)
      atTop (𝓝 (∫ v in Ioo c d ×ˢ Ioo e f, ψ v)) := by
    refine tendsto_integral_of_dominated_convergence g (fun n => ?_) (hg.mono_set hOI)
      (fun n => ?_) ?_
    · exact ((hm n).aestronglyMeasurable hO).indicator measurableSet_Icc
    · refine (ae_restrict_iff' hO).2 (Eventually.of_forall fun v hv => ?_)
      by_cases hv' : v ∈ Icc (c + cut c d n, e + cut e f n) (d - cut c d n, f - cut e f n)
      · rw [indicator_of_mem hv', Real.norm_eq_abs]; exact hb n v hv
      · rw [indicator_of_notMem hv', norm_zero]; exact hg0 v hv
    · refine (ae_restrict_iff' hO).2 (Eventually.of_forall fun v hv => ?_)
      refine (hl v hv).congr' ?_
      filter_upwards [eventually_cut hv.1, eventually_cut hv.2] with n h1 h2
      have hm' : v ∈ Icc (c + cut c d n, e + cut e f n) (d - cut c d n, f - cut e f n) :=
        ⟨Prod.le_def.2 ⟨h1.1.le, h2.1.le⟩, Prod.le_def.2 ⟨h1.2.le, h2.2.le⟩⟩
      rw [indicator_of_mem hm']
  rw [e2]
  exact h.congr e1

/-- A point on a shrunken face, strictly inside the other two directions, is in the box and on
no edge. -/
lemma mem_x {a b c d e f x : ℝ} {v : ℝ × ℝ} (hx : x ∈ Icc a b) (hv : v ∈ Ioo c d ×ˢ Ioo e f) :
    (x, v) ∈ box a b c d e f \ edges a b c d e f :=
  ⟨mem_box hx (ioo_rect hv), not_edge_x hv.1 hv.2⟩

/-- The same for a point on a face `y = constant`. -/
lemma mem_y {a b c d e f y : ℝ} {p : ℝ × ℝ} (hy : y ∈ Icc c d) (hp : p ∈ Ioo a b ×ˢ Ioo e f) :
    (p.1, (y, p.2)) ∈ box a b c d e f \ edges a b c d e f :=
  ⟨mem_box (Ioo_subset_Icc_self hp.1) (mem_rect hy (Ioo_subset_Icc_self hp.2)),
    not_edge_y hp.1 hp.2⟩

/-- The same for a point on a face `z = constant`. -/
lemma mem_z {a b c d e f z : ℝ} {p : ℝ × ℝ} (hz : z ∈ Icc e f) (hp : p ∈ Ioo a b ×ˢ Ioo c d) :
    (p.1, (p.2, z)) ∈ box a b c d e f \ edges a b c d e f :=
  ⟨mem_box (Ioo_subset_Icc_self hp.1) (mem_rect (Ioo_subset_Icc_self hp.2) hz),
    not_edge_z hp.1 hp.2⟩

/-- `a + cut` and `b − cut` lie strictly between `a` and `b`. -/
lemma cut_mem {a b : ℝ} (h : a < b) (n : ℕ) :
    a + cut a b n ∈ Ioo a b ∧ b - cut a b n ∈ Ioo a b := by
  have h1 := cut_pos h n
  have h2 := cut_lt h n
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `a + cut` tends to `a`, and `b − cut` to `b`. -/
lemma cut_lim (a b : ℝ) : Tendsto (fun n => a + cut a b n) atTop (𝓝 a) ∧
    Tendsto (fun n => b - cut a b n) atTop (𝓝 b) :=
  ⟨by simpa using (tendsto_const_nhds (x := a)).add (cut_tendsto a b),
    by simpa using (tendsto_const_nhds (x := b)).sub (cut_tendsto a b)⟩

/-- **The divergence theorem on a box, for fields that may blow up along its edges.** On
`[a, b] × [c, d] × [e, f]`, let `F`, `G`, `H` be continuous except on the twelve edges, with
continuous derivatives inside, and an integrable divergence. Near the edges they may grow
without limit, but each stays below an integrable function on the faces it crosses:
`|F (x, v)| ≤ gF v`, `|G (x, (y, z))| ≤ gG (x, z)`, `|H (x, (y, z))| ≤ gH (x, y)`. Then the integral
of the divergence is the flow out through the six faces.

A solution whose slope grows like `ρ^(−β)` near an edge (`ρ` the distance to it), `β < 1`, has
such bounds: this covers the edges of an L-shaped beam and the like. -/
theorem integral_divergence_box_edges {a b c d e f : ℝ} (hab : a < b) (hcd : c < d)
    (hef : e < f) (F G H : ℝ × ℝ × ℝ → ℝ) (F' G' H' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ)
    (hF : ContinuousOn F (box a b c d e f \ edges a b c d e f))
    (hG : ContinuousOn G (box a b c d e f \ edges a b c d e f))
    (hH : ContinuousOn H (box a b c d e f \ edges a b c d e f))
    (hdF : ∀ w ∈ ibox a b c d e f, HasFDerivAt F (F' w) w)
    (hdG : ∀ w ∈ ibox a b c d e f, HasFDerivAt G (G' w) w)
    (hdH : ∀ w ∈ ibox a b c d e f, HasFDerivAt H (H' w) w)
    (hcF : ContinuousOn F' (ibox a b c d e f)) (hcG : ContinuousOn G' (ibox a b c d e f))
    (hcH : ContinuousOn H' (ibox a b c d e f))
    (hi : IntegrableOn (fun w => F' w ux + G' w uy + H' w uz) (box a b c d e f))
    (gF : ℝ × ℝ → ℝ) (hgF : IntegrableOn gF (Icc (c, e) (d, f)))
    (hbF : ∀ x ∈ Icc a b, ∀ v ∈ Ioo c d ×ˢ Ioo e f, |F (x, v)| ≤ gF v)
    (gG : ℝ × ℝ → ℝ) (hgG : IntegrableOn gG (Icc (a, e) (b, f)))
    (hbG : ∀ y ∈ Icc c d, ∀ p ∈ Ioo a b ×ˢ Ioo e f, |G (p.1, (y, p.2))| ≤ gG p)
    (gH : ℝ × ℝ → ℝ) (hgH : IntegrableOn gH (Icc (a, c) (b, d)))
    (hbH : ∀ z ∈ Icc e f, ∀ p ∈ Ioo a b ×ˢ Ioo c d, |H (p.1, (p.2, z))| ≤ gH p) :
    ∫ w in box a b c d e f, (F' w ux + G' w uy + H' w uz) =
      (∫ v in Icc (c, e) (d, f), (F (b, v) - F (a, v))) +
      (∫ p in Icc (a, e) (b, f), (G (p.1, (d, p.2)) - G (p.1, (c, p.2)))) +
        ∫ p in Icc (a, c) (b, d), (H (p.1, (p.2, f)) - H (p.1, (p.2, e))) := by
  -- The box shrunken by `cut` on every side lies inside the open box.
  have sub : ∀ n, box (a + cut a b n) (b - cut a b n) (c + cut c d n) (d - cut c d n)
      (e + cut e f n) (f - cut e f n) ⊆ ibox a b c d e f := by
    intro n w hw
    rw [box_eq] at hw
    have l := Prod.le_def.1 hw.2.1
    have r := Prod.le_def.1 hw.2.2
    have h1 := cut_pos hab n
    have h2 := cut_pos hcd n
    have h3 := cut_pos hef n
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, ⟨by linarith [l.1], by linarith [r.1]⟩,
      ⟨by linarith [l.2], by linarith [r.2]⟩⟩
  have step := fun n => integral_divergence_box (cut_lt hab n).le (cut_lt hcd n).le
    (cut_lt hef n).le F G H F' G' H' (fun w hw => hdF w (sub n hw))
    (fun w hw => hdG w (sub n hw)) (fun w hw => hdH w (sub n hw))
    (hcF.mono (sub n)) (hcG.mono (sub n)) (hcH.mono (sub n))
  -- The integral over the shrunken boxes tends to the integral over the box.
  have hU : (⋃ n, box (a + cut a b n) (b - cut a b n) (c + cut c d n) (d - cut c d n)
      (e + cut e f n) (f - cut e f n)) = ibox a b c d e f := by
    refine Subset.antisymm (iUnion_subset sub) fun w hw => ?_
    obtain ⟨n, h1, h2, h3⟩ :=
      ((eventually_cut hw.1).and ((eventually_cut hw.2.1).and (eventually_cut hw.2.2))).exists
    exact mem_iUnion.2 ⟨n, mem_box ⟨h1.1.le, h1.2.le⟩
      ⟨Prod.le_def.2 ⟨h2.1.le, h3.1.le⟩, Prod.le_def.2 ⟨h2.2.le, h3.2.le⟩⟩⟩
  have hmono : Monotone fun n => box (a + cut a b n) (b - cut a b n) (c + cut c d n)
      (d - cut c d n) (e + cut e f n) (f - cut e f n) := by
    intro m n hmn
    have h1 := cut_anti hab hmn
    have h2 := cut_anti hcd hmn
    have h3 := cut_anti hef hmn
    refine Icc_subset_Icc (Prod.le_def.2 ⟨?_, Prod.le_def.2 ⟨?_, ?_⟩⟩)
      (Prod.le_def.2 ⟨?_, Prod.le_def.2 ⟨?_, ?_⟩⟩) <;> simp only <;> linarith
  have hiU : IntegrableOn (fun w => F' w ux + G' w uy + H' w uz) (⋃ n, box (a + cut a b n)
      (b - cut a b n) (c + cut c d n) (d - cut c d n) (e + cut e f n) (f - cut e f n)) := by
    rw [hU]
    exact hi.mono_set fun w hw => mem_box (Ioo_subset_Icc_self hw.1) (ioo_rect hw.2)
  have lim0 : Tendsto (fun n => ∫ w in box (a + cut a b n) (b - cut a b n) (c + cut c d n)
      (d - cut c d n) (e + cut e f n) (f - cut e f n), (F' w ux + G' w uy + H' w uz)) atTop
      (𝓝 (∫ w in box a b c d e f, (F' w ux + G' w uy + H' w uz))) := by
    have h := tendsto_setIntegral_of_monotone (μ := volume) (s := fun n => box (a + cut a b n)
      (b - cut a b n) (c + cut c d n) (d - cut c d n) (e + cut e f n) (f - cut e f n))
      (fun n => measurableSet_Icc) hmono hiU
    rwa [hU, setIntegral_congr_set (box_ae a b c d e f)] at h
  -- The three pairs of faces.
  have lx := face_lim hcd hef (fun n v => F (b - cut a b n, v) - F (a + cut a b n, v))
    (fun v => F (b, v) - F (a, v)) (fun v => gF v + gF v) (hgF.add hgF)
    (fun n v hv => (abs_sub _ _).trans (add_le_add
      (hbF _ (Ioo_subset_Icc_self (cut_mem hab n).2) v hv)
      (hbF _ (Ioo_subset_Icc_self (cut_mem hab n).1) v hv)))
    (fun n => (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv =>
        mem_x (Ioo_subset_Icc_self (cut_mem hab n).2) hv).sub
      (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv =>
        mem_x (Ioo_subset_Icc_self (cut_mem hab n).1) hv))
    (fun v hv => ((hF (b, v) (mem_x ⟨hab.le, le_rfl⟩ hv)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨((cut_lim a b).2.prodMk_nhds tendsto_const_nhds),
          Eventually.of_forall fun n => mem_x (Ioo_subset_Icc_self (cut_mem hab n).2) hv⟩)).sub
      ((hF (a, v) (mem_x ⟨le_rfl, hab.le⟩ hv)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨((cut_lim a b).1.prodMk_nhds tendsto_const_nhds),
          Eventually.of_forall fun n => mem_x (Ioo_subset_Icc_self (cut_mem hab n).1) hv⟩)))
  have ly := face_lim hab hef
    (fun n p => G (p.1, (d - cut c d n, p.2)) - G (p.1, (c + cut c d n, p.2)))
    (fun p => G (p.1, (d, p.2)) - G (p.1, (c, p.2))) (fun p => gG p + gG p) (hgG.add hgG)
    (fun n p hp => (abs_sub _ _).trans (add_le_add
      (hbG _ (Ioo_subset_Icc_self (cut_mem hcd n).2) p hp)
      (hbG _ (Ioo_subset_Icc_self (cut_mem hcd n).1) p hp)))
    (fun n => (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1, (d - cut c d n, p.2))).continuousOn fun p hp =>
          mem_y (Ioo_subset_Icc_self (cut_mem hcd n).2) hp).sub
      (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1, (c + cut c d n, p.2))).continuousOn fun p hp =>
          mem_y (Ioo_subset_Icc_self (cut_mem hcd n).1) hp))
    (fun p hp => ((hG _ (mem_y ⟨hcd.le, le_rfl⟩ hp)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
          ((cut_lim c d).2.prodMk_nhds tendsto_const_nhds),
          Eventually.of_forall fun n => mem_y (Ioo_subset_Icc_self (cut_mem hcd n).2) hp⟩)).sub
      ((hG _ (mem_y ⟨le_rfl, hcd.le⟩ hp)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
          ((cut_lim c d).1.prodMk_nhds tendsto_const_nhds),
          Eventually.of_forall fun n => mem_y (Ioo_subset_Icc_self (cut_mem hcd n).1) hp⟩)))
  have lz := face_lim hab hcd
    (fun n p => H (p.1, (p.2, f - cut e f n)) - H (p.1, (p.2, e + cut e f n)))
    (fun p => H (p.1, (p.2, f)) - H (p.1, (p.2, e))) (fun p => gH p + gH p) (hgH.add hgH)
    (fun n p hp => (abs_sub _ _).trans (add_le_add
      (hbH _ (Ioo_subset_Icc_self (cut_mem hef n).2) p hp)
      (hbH _ (Ioo_subset_Icc_self (cut_mem hef n).1) p hp)))
    (fun n => (hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1, (p.2, f - cut e f n))).continuousOn fun p hp =>
          mem_z (Ioo_subset_Icc_self (cut_mem hef n).2) hp).sub
      (hH.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1, (p.2, e + cut e f n))).continuousOn fun p hp =>
          mem_z (Ioo_subset_Icc_self (cut_mem hef n).1) hp))
    (fun p hp => ((hH _ (mem_z ⟨hef.le, le_rfl⟩ hp)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds (cut_lim e f).2),
          Eventually.of_forall fun n => mem_z (Ioo_subset_Icc_self (cut_mem hef n).2) hp⟩)).sub
      ((hH _ (mem_z ⟨le_rfl, hef.le⟩ hp)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds (cut_lim e f).1),
          Eventually.of_forall fun n => mem_z (Ioo_subset_Icc_self (cut_mem hef n).1) hp⟩)))
  exact tendsto_nhds_unique lim0 (((lx.add ly).add lz).congr fun n => (step n).symm)

end Div3

end Englib
