/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Poly2
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Error bounds for finite elements on a rectangular plate (Prager–Synge in 2D)

The model: `−a (∂²u/∂x² + ∂²u/∂y²) + c u = f(x, y)` on a rectangle. Uses:
* `c = 0`: steady heat in a plate with a heat source, a stretched membrane under pressure, or
  the stress function of a bar in torsion;
* `c > 0`: one-group neutron diffusion with a source, a cooling fin, or a membrane on springs.

Here `a > 0` and `c ≥ 0` are numbers and `f` is a polynomial. All three can change from cell to
cell, so a plate can be made of several materials (fuel and reflector, steel and copper).

The plate is a set of cells of a rectangular grid: the whole rectangle, an L shape, or a plate
with holes or notches (`Plate.inside`). Each side of a cell on the boundary of the plate is
either **held** (`u = g`, a given polynomial) or **insulated** (nothing flows across it:
`∂u/∂n = 0`, also used for a line of symmetry), on its own (`Plate.insX`, `Plate.insY`). So one
edge can be held on one part and insulated on another.

The rectangle is cut into a grid of cells `[xᵢ, xᵢ₊₁] × [yⱼ, yⱼ₊₁]`. A finite element program gives
its solution `u_h` as one polynomial per cell (bilinear, biquadratic, …). The producer also gives
a **balanced flux** `σ = (σx, σy)`, one pair of polynomials per cell. The checker tests, with
exact fractions:

1. `u_h` is continuous across every inner edge and equals `g` on the held outer edges.
2. `σ` balances the load exactly in every cell: `∂σx/∂x + ∂σy/∂y = c u_h − f`.
3. The flow of `σ` across each inner edge is the same on both sides (`σx` across vertical
   edges, `σy` across horizontal ones), and is 0 across the insulated outer edges.

Then for **every** exact solution `u`, the energy of the error is at most
`η² = Σ ∫ |σ − a ∇u_h|² / a` over the cells (Prager and Synge, 1947):
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ η²`.

The proof uses the divergence theorem on each cell (Mathlib). The terms on the edges cancel
between neighbours. On an outer edge they are 0: on a held edge the error is 0, and on an
insulated edge both the true flow and the flow of `σ` are 0.

## Main definitions

* `Hypercircle2.Plate`: the model, the grid, `u_h` and `σ`; `Plate.ok`: the checks above.
* `Plate.eta2`: the bound `η²`, computed with fractions.
* `Plate.Sol`: `u` is an exact solution, given cell by cell.

## Main statements

* `integral_divergence_corners`: the divergence theorem on a box for fields that may blow up
  at the corners.
* `Plate.Sol.energy_le`: **the energy of the error is at most `η²`**.

## Implementation notes

The exact solution is given cell by cell. Inside each cell it has second derivatives and meets
the equation. It is continuous up to the cell's sides, and so is its slope, except at the four
corners: there the slope may grow without limit, as long as it grows no faster than `C r^(−β)`
for some `β < 1`, `r` being the distance to the corner (`Sol.near`). On each shared side, the
two neighbours have the same value and the same flow `a ∂u/∂n`. Where the material changes,
the slope of the true solution jumps, and this form allows that.

This covers what real solutions do at corners, as long as each such point is a node of the
grid: the corners of a plate under a uniform load with held edges, the inner corner of an L
shape or a hole (slope like `r^(−1/3)` when both sides are held), a point where an edge changes
from held to insulated (`r^(−1/2)`), and the tip of a cut (`r^(−1/2)`, or `r^(−3/4)` when one side
of the cut is insulated). For this equation the slope near a corner of angle `ω` grows like
`r^(π/ω − 1)`, or `r^(π/(2ω) − 1)` when one side is held and the other insulated; both powers
are above `−1`. The divergence theorem is applied on the cell with thin strips cut off its
left and right sides, and the strips are then shrunk to nothing
(`integral_divergence_corners`).

What is not covered:
* A point where the slope blows up that is not a node of the grid (put a node there).
* A point load or a line load inside a cell: the slope blows up along a curve or at an inner
  point, and the solution has infinite energy for a point load.
* A bound at each point: in two dimensions an energy bound does not give one.
-/

open Set MeasureTheory Filter Topology

namespace Englib

namespace Hypercircle2

open Poly2

/-! ### The divergence theorem on a box, with corners allowed to blow up -/

/-- The four corners of the box `[a, b] × [c, d]`. -/
def corners (a b c d : ℝ) : Set (ℝ × ℝ) := {(a, c), (a, d), (b, c), (b, d)}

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

/-- A point strictly between the left and right sides is not a corner. -/
lemma not_corner {a b c d : ℝ} {z : ℝ × ℝ} (h : z.1 ∈ Ioo a b) : z ∉ corners a b c d := by
  rintro (h' | h' | h' | h') <;> simp_all [Prod.ext_iff]

/-- A point strictly between the bottom and top sides is not a corner. -/
lemma not_corner' {a b c d : ℝ} {z : ℝ × ℝ} (h : z.2 ∈ Ioo c d) : z ∉ corners a b c d := by
  rintro (h' | h' | h' | h') <;> simp_all [Prod.ext_iff]

/-- The sides of the box move in: the limit of `∫ over [a + cut, b − cut] × [c, d]`. -/
lemma tendsto_box {a b c d : ℝ} (hab : a < b) {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (Icc (a, c) (b, d))) :
    Tendsto (fun n => ∫ z in Icc (a + cut a b n, c) (b - cut a b n, d), f z) atTop
      (𝓝 (∫ z in Icc (a, c) (b, d), f z)) := by
  have hU : (⋃ n, Icc (a + cut a b n, c) (b - cut a b n, d)) = Ioo a b ×ˢ Icc c d := by
    ext z
    simp only [mem_iUnion, mem_Icc, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨n, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith [cut_pos hab n], by linarith [cut_pos hab n]⟩, h2, h4⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n, hn1, hn2⟩ := cut_eventually h1
      exact ⟨n, ⟨hn1.le, h2⟩, hn2.le, h3⟩
  have hmono : Monotone fun n => Icc (a + cut a b n, c) (b - cut a b n, d) := by
    intro m n hmn
    apply Icc_subset_Icc
    · exact Prod.mk_le_mk.2 ⟨by linarith [cut_anti hab hmn], le_rfl⟩
    · exact Prod.mk_le_mk.2 ⟨by linarith [cut_anti hab hmn], le_rfl⟩
  have hsub : Ioo a b ×ˢ Icc c d ⊆ Icc (a, c) (b, d) := by
    rw [← Icc_prod_Icc]
    exact prod_mono Ioo_subset_Icc_self le_rfl
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := f)
    (fun n => measurableSet_Icc) hmono (by rw [hU]; exact hf.mono_set hsub)
  rw [hU] at h
  convert h using 2
  have e : (Ioo a b ×ˢ Icc c d : Set (ℝ × ℝ)) =ᵐ[volume.prod volume] Icc a b ×ˢ Icc c d :=
    Measure.set_prod_ae_eq (Ioo_ae_eq_Icc (a := a) (b := b)) (by rfl)
  rw [← Icc_prod_Icc, Measure.volume_eq_prod]
  exact setIntegral_congr_set e.symm

/-- The sides of an interval move in: the limit of `∫ over [a + cut, b − cut]`. -/
lemma tendsto_side {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b)) :
    Tendsto (fun n => ∫ t in (a + cut a b n)..(b - cut a b n), f t) atTop
      (𝓝 (∫ t in a..b, f t)) := by
  have hU : (⋃ n, Ioc (a + cut a b n) (b - cut a b n)) = Ioo a b := by
    ext t
    simp only [mem_iUnion, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨by linarith [cut_pos hab n], by linarith [cut_pos hab n]⟩
    · rintro h
      obtain ⟨n, hn1, hn2⟩ := cut_eventually h
      exact ⟨n, hn1, hn2.le⟩
  have hmono : Monotone fun n => Ioc (a + cut a b n) (b - cut a b n) := by
    intro m n hmn
    apply Ioc_subset_Ioc <;> linarith [cut_anti hab hmn]
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := f)
    (fun n => measurableSet_Ioc) hmono (by rw [hU]; exact hf)
  rw [hU] at h
  rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine h.congr fun n => ?_
  rw [intervalIntegral.integral_of_le (cut_lt hab n).le]

/-- **The divergence theorem on a box, for fields that may blow up at the corners.** On
`[a, b] × [c, d]`, let `F` and `G` be continuous except at the four corners, differentiable inside,
with an integrable divergence. Near the corners they may grow without limit, but no faster than
an integrable bound: `|F (x, y)| ≤ gF y` and `|G (x, y)| ≤ gG x`. Then the integral of the
divergence is the flow of `(F, G)` out through the four sides.

This is what a solution with a corner singularity needs: near a corner its slope grows like
`r^(−β)` with `β < 1` (`r` the distance to the corner), which is integrable along each side. -/
theorem integral_divergence_corners {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (F G : ℝ × ℝ → ℝ) (F' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (hF : ContinuousOn F (Icc (a, c) (b, d) \ corners a b c d))
    (hG : ContinuousOn G (Icc (a, c) (b, d) \ corners a b c d))
    (hdF : ∀ z ∈ Ioo a b ×ˢ Ioo c d, HasFDerivAt F (F' z) z)
    (hdG : ∀ z ∈ Ioo a b ×ˢ Ioo c d, HasFDerivAt G (G' z) z)
    (hi : IntegrableOn (fun z => F' z (1, 0) + G' z (0, 1)) (Icc (a, c) (b, d)))
    (gF : ℝ → ℝ) (hgF : IntegrableOn gF (Icc c d))
    (hbF : ∀ z ∈ Icc (a, c) (b, d), z.2 ∈ Ioo c d → |F z| ≤ gF z.2)
    (gG : ℝ → ℝ) (hgG : IntegrableOn gG (Icc a b))
    (hbG : ∀ z ∈ Icc (a, c) (b, d), z.1 ∈ Ioo a b → |G z| ≤ gG z.1) :
    ∫ z in Icc (a, c) (b, d), F' z (1, 0) + G' z (0, 1) =
      ((∫ t in a..b, G (t, d)) - ∫ t in a..b, G (t, c)) +
        ((∫ t in c..d, F (b, t)) - ∫ t in c..d, F (a, t)) := by
  set A := fun n => a + cut a b n
  set B := fun n => b - cut a b n
  -- The box with thin strips cut off its left and right sides avoids the corners.
  have inner : ∀ n, Icc (A n, c) (B n, d) ⊆ Icc (a, c) (b, d) \ corners a b c d := by
    intro n z hz
    have h1 := hz.1
    have h2 := hz.2
    rw [Prod.le_def] at h1 h2
    refine ⟨⟨Prod.mk_le_mk.2 ⟨by linarith [cut_pos hab n], h1.2⟩,
      Prod.mk_le_mk.2 ⟨by linarith [cut_pos hab n], h2.2⟩⟩, not_corner ?_⟩
    exact ⟨by linarith [cut_pos hab n], by linarith [cut_pos hab n]⟩
  have step : ∀ n, ∫ z in Icc (A n, c) (B n, d), F' z (1, 0) + G' z (0, 1) =
      ((∫ t in (A n)..(B n), G (t, d)) - ∫ t in (A n)..(B n), G (t, c)) +
        ((∫ t in c..d, F (B n, t)) - ∫ t in c..d, F (A n, t)) := by
    intro n
    have hle : (A n, c) ≤ (B n, d) := Prod.mk_le_mk.2 ⟨(cut_lt hab n).le, hcd.le⟩
    have hin : ∀ z ∈ Ioo (A n, c).1 (B n, d).1 ×ˢ Ioo (A n, c).2 (B n, d).2,
        z ∈ Ioo a b ×ˢ Ioo c d := by
      intro z hz
      have h1 := hz.1.1
      have h2 := hz.1.2
      have hp := cut_pos hab n
      exact ⟨⟨by simp only [A] at h1; linarith, by simp only [B] at h2; linarith⟩, hz.2⟩
    have := integral_divergence_prod_Icc_of_hasFDerivAt_of_le F G F' G' (A n, c) (B n, d) hle
      ((hF.mono (inner n))) ((hG.mono (inner n)))
      (fun z hz => hdF z (hin z hz)) (fun z hz => hdG z (hin z hz))
      (hi.mono_set fun z hz => (inner n hz).1)
    rw [this]
    ring
  -- The limits of the four parts as the strips shrink.
  have lim1 := tendsto_box (c := c) (d := d) hab hi
  have sideG : ∀ y ∈ Icc c d, IntegrableOn (fun t => G (t, y)) (Ioo a b) := by
    intro y hy
    refine Integrable.mono' (hgG.mono_set Ioo_subset_Icc_self) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine hG.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => ?_
      exact ⟨⟨Prod.mk_le_mk.2 ⟨ht.1.le, hy.1⟩, Prod.mk_le_mk.2 ⟨ht.2.le, hy.2⟩⟩, not_corner ht⟩
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
      rw [Real.norm_eq_abs]
      exact hbG (t, y) ⟨Prod.mk_le_mk.2 ⟨ht.1.le, hy.1⟩, Prod.mk_le_mk.2 ⟨ht.2.le, hy.2⟩⟩ ht
  have lim2 := tendsto_side hab (sideG d ⟨hcd.le, le_rfl⟩)
  have lim3 := tendsto_side hab (sideG c ⟨le_rfl, hcd.le⟩)
  have sideF : ∀ (X : ℕ → ℝ) (x : ℝ), Tendsto X atTop (𝓝 x) → x ∈ Icc a b →
      (∀ n, X n ∈ Ioo a b) →
      Tendsto (fun n => ∫ t in c..d, F (X n, t)) atTop (𝓝 (∫ t in c..d, F (x, t))) := by
    intro X x hX hx hXn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence gF ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      rw [uIoc_of_le hcd.le]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine hF.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ?_
      exact ⟨⟨Prod.mk_le_mk.2 ⟨(hXn n).1.le, ht.1.le⟩, Prod.mk_le_mk.2 ⟨(hXn n).2.le, ht.2⟩⟩,
        not_corner (hXn n)⟩
    · refine Eventually.of_forall fun n => ?_
      have hd : ∀ᵐ t ∂volume, t ≠ d := by
        rw [ae_iff]; simp
      filter_upwards [hd] with t htd ht
      rw [uIoc_of_le hcd.le] at ht
      rw [Real.norm_eq_abs]
      exact hbF (X n, t) ⟨Prod.mk_le_mk.2 ⟨(hXn n).1.le, ht.1.le⟩,
        Prod.mk_le_mk.2 ⟨(hXn n).2.le, ht.2⟩⟩ ⟨ht.1, lt_of_le_of_ne ht.2 htd⟩
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le).2 hgF
    · have hd : ∀ᵐ t ∂volume, t ≠ d := by
        rw [ae_iff]; simp
      filter_upwards [hd] with t htd ht
      rw [uIoc_of_le hcd.le] at ht
      have ht' : t ∈ Ioo c d := ⟨ht.1, lt_of_le_of_ne ht.2 htd⟩
      have hc : ContinuousWithinAt F (Icc (a, c) (b, d) \ corners a b c d) (x, t) :=
        hF (x, t) ⟨⟨Prod.mk_le_mk.2 ⟨hx.1, ht.1.le⟩, Prod.mk_le_mk.2 ⟨hx.2, ht.2⟩⟩,
          not_corner' ht'⟩
      refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · exact hX.prodMk_nhds tendsto_const_nhds
      · exact ⟨⟨Prod.mk_le_mk.2 ⟨(hXn n).1.le, ht.1.le⟩, Prod.mk_le_mk.2 ⟨(hXn n).2.le, ht.2⟩⟩,
          not_corner (hXn n)⟩
  have inA : ∀ n, A n ∈ Ioo a b := fun n =>
    ⟨by linarith [cut_pos hab n], by linarith [cut_lt hab n, cut_pos hab n]⟩
  have inB : ∀ n, B n ∈ Ioo a b := fun n =>
    ⟨by linarith [cut_lt hab n, cut_pos hab n], by linarith [cut_pos hab n]⟩
  have tA : Tendsto A atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (cut_tendsto a b)
  have tB : Tendsto B atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).sub (cut_tendsto a b)
  have lim4 := sideF B b tB ⟨hab.le, le_rfl⟩ inB
  have lim5 := sideF A a tA ⟨le_rfl, hab.le⟩ inA
  have hR := ((lim2.sub lim3).add (lim4.sub lim5))
  exact tendsto_nhds_unique (lim1.congr fun n => step n) hR

/-- The corner bound `(t − c)^(−β) + (d − t)^(−β)` has a finite integral over `[c, d]` when
`β < 1`. -/
lemma integrableOn_corner {c d β : ℝ} (h : c < d) (hβ : β < 1) :
    IntegrableOn (fun t => (t - c) ^ (-β) + (d - t) ^ (-β)) (Icc c d) := by
  have r : IntervalIntegrable (fun x : ℝ => x ^ (-β)) volume 0 (d - c) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun x : ℝ => (x - c) ^ (-β)) volume c d := by
    simpa using r.comp_sub_right c
  have h2 : IntervalIntegrable (fun x : ℝ => (d - x) ^ (-β)) volume c d := by
    simpa using (r.comp_sub_left d).symm
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).1 (h1.add h2)

/-- A function continuous except on a null set `t`, and bounded by `K w + K'` with `w`
integrable, is integrable on a set of finite measure. -/
lemma integrableOn_of_bound {s t : Set (ℝ × ℝ)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (ht0 : volume t = 0) (hfin : volume s < ⊤) {g w : ℝ × ℝ → ℝ} (hw : IntegrableOn w s)
    (hg : ContinuousOn g (s \ t)) (K K' : ℝ) (hb : ∀ z ∈ s \ t, |g z| ≤ K * w z + K') :
    IntegrableOn g s := by
  have e : s \ t =ᵐ[volume] s := sdiff_null_ae_eq_self ht0
  rw [← integrableOn_congr_set_ae e]
  have hK' : IntegrableOn (fun _ => K') (s \ t) :=
    integrableOn_const ((measure_mono sdiff_subset).trans_lt hfin).ne
  refine Integrable.mono' (((hw.mono_set sdiff_subset).const_mul K).add hK') ?_ ?_
  · exact hg.aestronglyMeasurable (hs.diff ht)
  · refine (ae_restrict_iff' (hs.diff ht)).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs]
    exact hb z hz

/-- A bounded function times `a p − r`, where `r` is bounded and `p` grows near the ends of
`(c, d)` no faster than the corner bound, is bounded by an integrable function of one
coordinate `π z` (`x` or `y`). -/
lemma dominate {s : Set (ℝ × ℝ)} (π : ℝ × ℝ → ℝ) {c d β C W R a : ℝ} (h : c < d)
    (hβ : β < 1) {w p r : ℝ × ℝ → ℝ} (hw : ∀ z ∈ s, |w z| ≤ W) (hr : ∀ z ∈ s, |r z| ≤ R)
    (hp : ∀ z ∈ s, π z ∈ Ioo c d → |p z| ≤ C * ((π z - c) ^ (-β) + (d - π z) ^ (-β))) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Icc c d) ∧
      ∀ z ∈ s, π z ∈ Ioo c d → |w z * (a * p z - r z)| ≤ g (π z) := by
  refine ⟨fun t => W * (|a| * (C * ((t - c) ^ (-β) + (d - t) ^ (-β))) + R), ?_, ?_⟩
  · exact (((integrableOn_corner h hβ).const_mul C).const_mul |a| |>.add
      (integrableOn_const (by simp))).const_mul W
  · intro z hz ht
    have h1 := hw z hz
    have h2 := hr z hz
    have h3 := hp z hz ht
    have hW : 0 ≤ W := (abs_nonneg _).trans h1
    rw [abs_mul]
    refine mul_le_mul h1 ?_ (abs_nonneg _) hW
    calc |a * p z - r z| ≤ |a| * |p z| + |r z| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ |a| * (C * ((π z - c) ^ (-β) + (d - π z) ^ (-β))) + R := by
          gcongr

/-! ### The plate -/

/-- The model `−a Δu + c u = f`, the edge conditions, the grid, the finite element solution `uh`
and the balanced flux `(sx, sy)`, one polynomial (in `x` and `y`) per cell `(i, j)`. The
constants `a`, `c` and the load `f` are given per cell, so a plate can be made of several
materials. -/
structure Plate where
  /-- Coefficient of `−Δu` on cell `(i, j)` (conductivity, diffusion coefficient, tension). -/
  a : ℕ → ℕ → ℚ
  /-- The load on cell `(i, j)`, as a polynomial in `x` and `y`. -/
  f : ℕ → ℕ → List (List ℚ)
  /-- Number of cells along `x`. -/
  N : ℕ
  /-- Number of cells along `y`. -/
  M : ℕ
  /-- Grid lines along `x`: `x 0 < x 1 < … < x N`. -/
  x : ℕ → ℚ
  /-- Grid lines along `y`. -/
  y : ℕ → ℚ
  /-- The finite element solution on cell `(i, j)`. -/
  uh : ℕ → ℕ → List (List ℚ)
  /-- First part of the balanced flux on cell `(i, j)`. -/
  sx : ℕ → ℕ → List (List ℚ)
  /-- Second part of the balanced flux on cell `(i, j)`. -/
  sy : ℕ → ℕ → List (List ℚ)
  /-- The value of `u` on the held edges, a polynomial in `x` and `y`. -/
  g : List (List ℚ)
  /-- Cell `(i, j)` is part of the plate. Cells left out make holes, notches or an L shape. -/
  inside : ℕ → ℕ → Bool
  /-- The side on the line `x = x i` in row `j` is insulated (otherwise held). It matters only
  where that side is on the boundary of the plate. -/
  insX : ℕ → ℕ → Bool
  /-- The side on the line `y = y j` in column `i` is insulated (otherwise held). It matters only
  where that side is on the boundary of the plate. -/
  insY : ℕ → ℕ → Bool
  /-- Coefficient of `u` on cell `(i, j)` (absorption, heat loss through the faces, elastic
  support); `c ≥ 0`. -/
  c : ℕ → ℕ → ℚ

/-- Every coefficient of a polynomial in one variable is 0. -/
def zero1 (q : List ℚ) : Bool := q.all (· == 0)

/-- Two polynomials in one variable are the same. -/
def same1 (q r : List ℚ) : Bool := zero1 (Poly.add q (Poly.smul (-1) r))

lemma ev_zero1 {q : List ℚ} (h : zero1 q = true) (t : ℝ) : Poly.ev q t = 0 :=
  ev_eq_zero_of_isZero1 q h t

lemma ev_same1 {q r : List ℚ} (h : same1 q r = true) (t : ℝ) : Poly.ev q t = Poly.ev r t :=
  eq_of_isZero1 h t

namespace Plate

variable (P : Plate)

/-- Cell `(i, j)` has a neighbour in the plate across its right side. -/
def openR (i j : ℕ) : Bool := decide (i + 1 < P.N) && P.inside (i + 1) j

/-- Cell `(i, j)` has a neighbour in the plate across its left side. -/
def openL (i j : ℕ) : Bool := decide (0 < i) && P.inside (i - 1) j

/-- Cell `(i, j)` has a neighbour in the plate across its top side. -/
def openT (i j : ℕ) : Bool := decide (j + 1 < P.M) && P.inside i (j + 1)

/-- Cell `(i, j)` has a neighbour in the plate across its bottom side. -/
def openB (i j : ℕ) : Bool := decide (0 < j) && P.inside i (j - 1)

/-- A side `y = c` on the boundary of the plate: no flow across it if insulated, `u_h = g` on
it if held. -/
def bndY (ins : Bool) (uh sy : List (List ℚ)) (c : ℚ) : Bool :=
  (!ins || zero1 (atY sy c)) && (ins || same1 (atY uh c) (atY P.g c))

/-- A side `x = c` on the boundary of the plate: no flow across it if insulated, `u_h = g` on
it if held. -/
def bndX (ins : Bool) (uh sx : List (List ℚ)) (c : ℚ) : Bool :=
  (!ins || zero1 (atX sx c)) && (ins || same1 (atX uh c) (atX P.g c))

/-- The checks on cell `(i, j)`, if it is part of the plate: `a > 0`, `c ≥ 0`, balance,
continuity with the neighbours in the plate, and the sides on the boundary (`u_h = g` on held
ones, no flow across insulated ones). -/
def cellOk (i j : ℕ) : Bool :=
  !P.inside i j || (decide (0 < P.a i j) && decide (0 ≤ P.c i j) &&
  isZero (add (add (add (dx (P.sx i j)) (dy (P.sy i j))) (P.f i j)) (smul (-P.c i j) (P.uh i j))) &&
  (!P.openT i j ||
    same1 (atY (P.uh i j) (P.y (j + 1))) (atY (P.uh i (j + 1)) (P.y (j + 1))) &&
    same1 (atY (P.sy i j) (P.y (j + 1))) (atY (P.sy i (j + 1)) (P.y (j + 1)))) &&
  (P.openT i j || P.bndY (P.insY i (j + 1)) (P.uh i j) (P.sy i j) (P.y (j + 1))) &&
  (!P.openR i j ||
    same1 (atX (P.uh i j) (P.x (i + 1))) (atX (P.uh (i + 1) j) (P.x (i + 1))) &&
    same1 (atX (P.sx i j) (P.x (i + 1))) (atX (P.sx (i + 1) j) (P.x (i + 1)))) &&
  (P.openR i j || P.bndX (P.insX (i + 1) j) (P.uh i j) (P.sx i j) (P.x (i + 1))) &&
  (P.openB i j || P.bndY (P.insY i j) (P.uh i j) (P.sy i j) (P.y j)) &&
  (P.openL i j || P.bndX (P.insX i j) (P.uh i j) (P.sx i j) (P.x i)))

/-- All the checks: increasing grid lines, and every cell of the plate. -/
def ok : Bool :=
  (List.range P.N).all (fun i => decide (P.x i < P.x (i + 1))) &&
  (List.range P.M).all (fun j => decide (P.y j < P.y (j + 1))) &&
  (List.range P.N).all fun i => (List.range P.M).all fun j => P.cellOk i j

/-- The mismatch `σ − a ∇u_h` on cell `(i, j)`, first part. -/
def tx (i j : ℕ) : List (List ℚ) := add (P.sx i j) (smul (-P.a i j) (dx (P.uh i j)))

/-- The mismatch `σ − a ∇u_h` on cell `(i, j)`, second part. -/
def ty (i j : ℕ) : List (List ℚ) := add (P.sy i j) (smul (-P.a i j) (dy (P.uh i j)))

/-- `|σ − a ∇u_h|² / a` on cell `(i, j)`. -/
def q (i j : ℕ) : List (List ℚ) :=
  smul (1 / P.a i j) (add (mul (P.tx i j) (P.tx i j)) (mul (P.ty i j) (P.ty i j)))

/-- The bound `η² = Σ ∫ |σ − a ∇u_h|² / a` over the cells of the plate. -/
def eta2 : ℚ :=
  ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
    if P.inside i j then intRect (P.q i j) (P.x i) (P.x (i + 1)) (P.y j) (P.y (j + 1)) else 0

/-- What `ok` says, for real numbers. -/
structure Facts : Prop where
  a_pos : ∀ i < P.N, ∀ j < P.M, P.inside i j → 0 < P.a i j
  c_nonneg : ∀ i < P.N, ∀ j < P.M, P.inside i j → 0 ≤ P.c i j
  x_lt : ∀ i < P.N, P.x i < P.x (i + 1)
  y_lt : ∀ j < P.M, P.y j < P.y (j + 1)
  bal : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z,
    ev (dx (P.sx i j)) z + ev (dy (P.sy i j)) z + ev (P.f i j) z - P.c i j * ev (P.uh i j) z = 0
  uhY : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j → ∀ t : ℝ,
    ev (P.uh i j) (t, P.y (j + 1)) = ev (P.uh i (j + 1)) (t, P.y (j + 1))
  syY : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j → ∀ t : ℝ,
    ev (P.sy i j) (t, P.y (j + 1)) = ev (P.sy i (j + 1)) (t, P.y (j + 1))
  uhX : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j → ∀ t : ℝ,
    ev (P.uh i j) (P.x (i + 1), t) = ev (P.uh (i + 1) j) (P.x (i + 1), t)
  sxX : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j → ∀ t : ℝ,
    ev (P.sx i j) (P.x (i + 1), t) = ev (P.sx (i + 1) j) (P.x (i + 1), t)
  topI : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j = false → P.insY i (j + 1) = true →
    ∀ t : ℝ, ev (P.sy i j) (t, P.y (j + 1)) = 0
  topD : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j = false → P.insY i (j + 1) = false →
    ∀ t : ℝ, ev (P.uh i j) (t, P.y (j + 1)) = ev P.g (t, P.y (j + 1))
  botI : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openB i j = false → P.insY i j = true →
    ∀ t : ℝ, ev (P.sy i j) (t, P.y j) = 0
  botD : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openB i j = false → P.insY i j = false →
    ∀ t : ℝ, ev (P.uh i j) (t, P.y j) = ev P.g (t, P.y j)
  rightI : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j = false → P.insX (i + 1) j = true →
    ∀ t : ℝ, ev (P.sx i j) (P.x (i + 1), t) = 0
  rightD : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j = false → P.insX (i + 1) j = false →
    ∀ t : ℝ, ev (P.uh i j) (P.x (i + 1), t) = ev P.g (P.x (i + 1), t)
  leftI : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openL i j = false → P.insX i j = true →
    ∀ t : ℝ, ev (P.sx i j) (P.x i, t) = 0
  leftD : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openL i j = false → P.insX i j = false →
    ∀ t : ℝ, ev (P.uh i j) (P.x i, t) = ev P.g (P.x i, t)

variable {P}

/-- The checks of one cell of the plate, as separate statements. -/
lemma cellOk_parts {i j : ℕ} (h : P.cellOk i j = true) (hp : P.inside i j = true) :
    0 < P.a i j ∧ 0 ≤ P.c i j ∧
    isZero (add (add (add (dx (P.sx i j)) (dy (P.sy i j))) (P.f i j))
      (smul (-P.c i j) (P.uh i j))) = true ∧
    (P.openT i j = true →
      same1 (atY (P.uh i j) (P.y (j + 1))) (atY (P.uh i (j + 1)) (P.y (j + 1))) = true ∧
      same1 (atY (P.sy i j) (P.y (j + 1))) (atY (P.sy i (j + 1)) (P.y (j + 1))) = true) ∧
    (P.openT i j = false → P.bndY (P.insY i (j + 1)) (P.uh i j) (P.sy i j) (P.y (j + 1))) ∧
    (P.openR i j = true →
      same1 (atX (P.uh i j) (P.x (i + 1))) (atX (P.uh (i + 1) j) (P.x (i + 1))) = true ∧
      same1 (atX (P.sx i j) (P.x (i + 1))) (atX (P.sx (i + 1) j) (P.x (i + 1))) = true) ∧
    (P.openR i j = false → P.bndX (P.insX (i + 1) j) (P.uh i j) (P.sx i j) (P.x (i + 1))) ∧
    (P.openB i j = false → P.bndY (P.insY i j) (P.uh i j) (P.sy i j) (P.y j)) ∧
    (P.openL i j = false → P.bndX (P.insX i j) (P.uh i j) (P.sx i j) (P.x i)) := by
  simp only [cellOk, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hc⟩, hb⟩, hT⟩, hT'⟩, hR⟩, hR'⟩, hB⟩, hL⟩ := h
  refine ⟨ha, hc, hb, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    fun e => ?_⟩
  · exact hT.resolve_left (by simp [e])
  · exact hT'.resolve_left (by simp [e])
  · exact hR.resolve_left (by simp [e])
  · exact hR'.resolve_left (by simp [e])
  · exact hB.resolve_left (by simp [e])
  · exact hL.resolve_left (by simp [e])

lemma bndY_parts {ins : Bool} {uh sy : List (List ℚ)} {c : ℚ} (h : P.bndY ins uh sy c = true) :
    (ins = true → ∀ t : ℝ, ev sy (t, c) = 0) ∧
      (ins = false → ∀ t : ℝ, ev uh (t, c) = ev P.g (t, c)) := by
  simp only [bndY, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun e t => ?_, fun e t => ?_⟩
  · rw [← ev_atY]; exact ev_zero1 (h.1.resolve_left (by simp [e])) t
  · rw [← ev_atY, ← ev_atY]; exact ev_same1 (h.2.resolve_left (by simp [e])) t

lemma bndX_parts {ins : Bool} {uh sx : List (List ℚ)} {c : ℚ} (h : P.bndX ins uh sx c = true) :
    (ins = true → ∀ t : ℝ, ev sx (c, t) = 0) ∧
      (ins = false → ∀ t : ℝ, ev uh (c, t) = ev P.g (c, t)) := by
  simp only [bndX, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun e t => ?_, fun e t => ?_⟩
  · rw [← ev_atX]; exact ev_zero1 (h.1.resolve_left (by simp [e])) t
  · rw [← ev_atX, ← ev_atX]; exact ev_same1 (h.2.resolve_left (by simp [e])) t

lemma facts (h : P.ok = true) : P.Facts := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hx, hy⟩, hc⟩ := h
  have c := fun i (hi : i < P.N) j (hj : j < P.M) (hp : P.inside i j = true) =>
    cellOk_parts (hc i hi j hj) hp
  refine ⟨fun i hi j hj hp => (c i hi j hj hp).1, fun i hi j hj hp => (c i hi j hj hp).2.1,
    hx, hy, fun i hi j hj hp z => ?_,
    fun i hi j hj hp e t => ?_, fun i hi j hj hp e t => ?_,
    fun i hi j hj hp e t => ?_, fun i hi j hj hp e t => ?_,
    fun i hi j hj hp e k t => ((bndY_parts ((c i hi j hj hp).2.2.2.2.1 e)).1 k t),
    fun i hi j hj hp e k t => ((bndY_parts ((c i hi j hj hp).2.2.2.2.1 e)).2 k t),
    fun i hi j hj hp e k t => ((bndY_parts ((c i hi j hj hp).2.2.2.2.2.2.2.1 e)).1 k t),
    fun i hi j hj hp e k t => ((bndY_parts ((c i hi j hj hp).2.2.2.2.2.2.2.1 e)).2 k t),
    fun i hi j hj hp e k t => ((bndX_parts ((c i hi j hj hp).2.2.2.2.2.2.1 e)).1 k t),
    fun i hi j hj hp e k t => ((bndX_parts ((c i hi j hj hp).2.2.2.2.2.2.1 e)).2 k t),
    fun i hi j hj hp e k t => ((bndX_parts ((c i hi j hj hp).2.2.2.2.2.2.2.2 e)).1 k t),
    fun i hi j hj hp e k t => ((bndX_parts ((c i hi j hj hp).2.2.2.2.2.2.2.2 e)).2 k t)⟩
  · have := ev_eq_zero_of_isZero _ (c i hi j hj hp).2.2.1 z
    simp only [ev_add, ev_smul, Rat.cast_neg] at this
    linarith
  · rw [← ev_atY, ← ev_atY]; exact ev_same1 ((c i hi j hj hp).2.2.2.1 e).1 t
  · rw [← ev_atY, ← ev_atY]; exact ev_same1 ((c i hi j hj hp).2.2.2.1 e).2 t
  · rw [← ev_atX, ← ev_atX]; exact ev_same1 ((c i hi j hj hp).2.2.2.2.2.1 e).1 t
  · rw [← ev_atX, ← ev_atX]; exact ev_same1 ((c i hi j hj hp).2.2.2.2.2.1 e).2 t

lemma mono {g : ℕ → ℚ} {K : ℕ} (hg : ∀ i < K, g i < g (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ K) : g i ≤ g j := by
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hg j (by omega)).le
    · rw [le_antisymm hij h]

variable (P)

/-- Cell `(i, j)`. -/
def cell (i j : ℕ) : Set (ℝ × ℝ) :=
  Icc ((P.x i : ℝ), (P.y j : ℝ)) ((P.x (i + 1) : ℝ), (P.y (j + 1) : ℝ))

/-- The inside of cell `(i, j)`, without its sides. -/
def inner (i j : ℕ) : Set (ℝ × ℝ) :=
  Ioo (P.x i : ℝ) (P.x (i + 1)) ×ˢ Ioo (P.y j : ℝ) (P.y (j + 1))

/-- The four corners of cell `(i, j)`. -/
def crn (i j : ℕ) : Set (ℝ × ℝ) :=
  corners (P.x i : ℝ) (P.x (i + 1)) (P.y j : ℝ) (P.y (j + 1))

/-- An exact solution, given cell by cell. On cell `(i, j)` it is a function `u i j`, with first
derivatives `ux i j`, `uy i j` and second derivatives inside the cell, satisfying the equation of
that cell there. `u` is continuous on the closed cell; its slope is continuous on the closed cell
except at the four corners. Its energy is finite (`∫ (ux² + uy²)` exists). Near the corners the
slope may grow without limit, but no faster than `C r^(−β)` with `β < 1` (`r` the distance to the
corner); `near` states this along each direction. Neighbouring cells agree on their shared side
in value and in flow across it (`a ∂u/∂n`). On the sides on the boundary, `u = g` where held and
no flow where insulated.

Such corner growth is what real solutions do: at the inner corner of an L shape (`β = 1/3` when
both sides are held), where an edge changes from held to insulated (`β = 1/2`), and at the corners
of a rectangle under a uniform load. A solution that is smooth on the whole plate gives such data
with `β = 0`. Where the material changes, the slope of the true solution jumps; giving the
solution cell by cell allows that. -/
structure Sol where
  /-- The solution on cell `(i, j)`. -/
  u : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂u/∂x` on cell `(i, j)`. -/
  ux : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂u/∂y` on cell `(i, j)`. -/
  uy : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂²u/∂x²` on cell `(i, j)`. -/
  uxx : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂²u/∂x∂y` on cell `(i, j)`. -/
  uxy : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂²u/∂y∂x` on cell `(i, j)`. -/
  uyx : ℕ → ℕ → ℝ × ℝ → ℝ
  /-- `∂²u/∂y²` on cell `(i, j)`. -/
  uyy : ℕ → ℕ → ℝ × ℝ → ℝ
  du : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.inner i j, HasFDerivAt (u i j)
    (ux i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + uy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  dux : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.inner i j, HasFDerivAt (ux i j)
    (uxx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + uxy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  duy : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.inner i j, HasFDerivAt (uy i j)
    (uyx i j z • ContinuousLinearMap.fst ℝ ℝ ℝ + uyy i j z • ContinuousLinearMap.snd ℝ ℝ ℝ) z
  cu : ∀ i < P.N, ∀ j < P.M, P.inside i j → ContinuousOn (u i j) (P.cell i j)
  cux : ∀ i < P.N, ∀ j < P.M, P.inside i j → ContinuousOn (ux i j) (P.cell i j \ P.crn i j)
  cuy : ∀ i < P.N, ∀ j < P.M, P.inside i j → ContinuousOn (uy i j) (P.cell i j \ P.crn i j)
  /-- Finite energy. -/
  fin : ∀ i < P.N, ∀ j < P.M, P.inside i j →
    IntegrableOn (fun z => ux i j z ^ 2 + uy i j z ^ 2) (P.cell i j)
  /-- Near the corners, the slope grows no faster than `C r^(−β)`, `β < 1`. -/
  near : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∃ C β : ℝ, β < 1 ∧
    (∀ z ∈ P.cell i j, z.2 ∈ Ioo (P.y j : ℝ) (P.y (j + 1)) →
      |ux i j z| ≤ C * ((z.2 - P.y j) ^ (-β) + (P.y (j + 1) - z.2) ^ (-β))) ∧
    (∀ z ∈ P.cell i j, z.1 ∈ Ioo (P.x i : ℝ) (P.x (i + 1)) →
      |uy i j z| ≤ C * ((z.1 - P.x i) ^ (-β) + (P.x (i + 1) - z.1) ^ (-β)))
  eq : ∀ i < P.N, ∀ j < P.M, P.inside i j → ∀ z ∈ P.inner i j,
    -(P.a i j : ℝ) * (uxx i j z + uyy i j z) + P.c i j * u i j z = ev (P.f i j) z
  /-- Across the top side, to a neighbour in the plate: the same value and the same flow
  `a ∂u/∂y`. -/
  matchY : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j →
    ∀ t ∈ Ioo (P.x i : ℝ) (P.x (i + 1)),
    u i j (t, P.y (j + 1)) = u i (j + 1) (t, P.y (j + 1)) ∧
      P.a i j * uy i j (t, P.y (j + 1)) = P.a i (j + 1) * uy i (j + 1) (t, P.y (j + 1))
  /-- Across the right side, to a neighbour in the plate: the same value and the same flow
  `a ∂u/∂x`. -/
  matchX : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j →
    ∀ t ∈ Ioo (P.y j : ℝ) (P.y (j + 1)),
    u i j (P.x (i + 1), t) = u (i + 1) j (P.x (i + 1), t) ∧
      P.a i j * ux i j (P.x (i + 1), t) = P.a (i + 1) j * ux (i + 1) j (P.x (i + 1), t)
  /-- A top side on the boundary: held (`u = g`) or insulated (`∂u/∂y = 0`). -/
  edgeT : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openT i j = false →
    ∀ t ∈ Ioo (P.x i : ℝ) (P.x (i + 1)),
    (P.insY i (j + 1) = false → u i j (t, P.y (j + 1)) = ev P.g (t, P.y (j + 1))) ∧
      (P.insY i (j + 1) = true → uy i j (t, P.y (j + 1)) = 0)
  /-- A bottom side on the boundary. -/
  edgeB : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openB i j = false →
    ∀ t ∈ Ioo (P.x i : ℝ) (P.x (i + 1)),
    (P.insY i j = false → u i j (t, P.y j) = ev P.g (t, P.y j)) ∧
      (P.insY i j = true → uy i j (t, P.y j) = 0)
  /-- A right side on the boundary. -/
  edgeR : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openR i j = false →
    ∀ t ∈ Ioo (P.y j : ℝ) (P.y (j + 1)),
    (P.insX (i + 1) j = false → u i j (P.x (i + 1), t) = ev P.g (P.x (i + 1), t)) ∧
      (P.insX (i + 1) j = true → ux i j (P.x (i + 1), t) = 0)
  /-- A left side on the boundary. -/
  edgeL : ∀ i < P.N, ∀ j < P.M, P.inside i j → P.openL i j = false →
    ∀ t ∈ Ioo (P.y j : ℝ) (P.y (j + 1)),
    (P.insX i j = false → u i j (P.x i, t) = ev P.g (P.x i, t)) ∧
      (P.insX i j = true → ux i j (P.x i, t) = 0)

/-! ### Facts about one cell -/

lemma cell_finite (i j : ℕ) : volume (P.cell i j) < ⊤ := isCompact_Icc.measure_lt_top

/-- A cell has finitely many corners. -/
lemma crn_finite (i j : ℕ) : (P.crn i j).Finite := by simp [crn, corners]

/-- The corners form a measurable set. -/
lemma crn_meas (i j : ℕ) : MeasurableSet (P.crn i j) := (P.crn_finite i j).measurableSet

/-- The corners have zero area. -/
lemma crn_null (i j : ℕ) : volume (P.crn i j) = 0 := by
  rw [Measure.volume_eq_prod]; exact (P.crn_finite i j).measure_zero _

/-- Almost every point of the cell is inside it. -/
lemma inner_ae (i j : ℕ) : P.inner i j =ᵐ[volume] P.cell i j := by
  have e : (P.inner i j : Set (ℝ × ℝ)) =ᵐ[volume.prod volume]
      Icc (P.x i : ℝ) (P.x (i + 1)) ×ˢ Icc (P.y j : ℝ) (P.y (j + 1)) :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [cell, ← Icc_prod_Icc, Measure.volume_eq_prod]
  exact e

/-- A statement that holds inside the cell holds at almost every point of the cell. -/
lemma ae_cell {p : ℝ × ℝ → Prop} {i j : ℕ} (h : ∀ z ∈ P.inner i j, p z) :
    ∀ᵐ z ∂(volume.restrict (P.cell i j)), p z := by
  rw [← Measure.restrict_congr_set (P.inner_ae i j)]
  exact (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
    (Eventually.of_forall h)

/-- `|x y| ≤ x² + y²`. -/
lemma abs_mul_le' (x y : ℝ) : |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]

/-- The product of two slopes with finite energy is integrable on the cell: `|f g| ≤ f² + g²`.
The slopes need only be continuous away from the corners. -/
lemma int_mul_slopes {i j : ℕ} {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (P.cell i j \ P.crn i j))
    (hg : ContinuousOn g (P.cell i j \ P.crn i j))
    (if2 : IntegrableOn (fun z => f z ^ 2) (P.cell i j))
    (ig2 : IntegrableOn (fun z => g z ^ 2) (P.cell i j)) :
    IntegrableOn (fun z => f z * g z) (P.cell i j) :=
  integrableOn_of_bound measurableSet_Icc (P.crn_meas i j) (P.crn_null i j) (P.cell_finite i j)
    (if2.add ig2) (hf.mul hg) 1 0 fun z _ => by
      simpa using abs_mul_le' (f z) (g z)

variable {P} (S : P.Sol)

namespace Sol

/-- The energy of the error on cell `(i, j)`: `∫ (a |∇u − ∇u_h|² + c (u − u_h)²)`. -/
noncomputable def energy (i j : ℕ) : ℝ :=
  ∫ z in P.cell i j, ((P.a i j : ℝ) * ((S.ux i j z - ev (dx (P.uh i j)) z) ^ 2 +
    (S.uy i j z - ev (dy (P.uh i j)) z) ^ 2) + P.c i j * (S.u i j z - ev (P.uh i j) z) ^ 2)

/-- The error `u − u_h` on cell `(i, j)`. -/
noncomputable def e (i j : ℕ) (z : ℝ × ℝ) : ℝ := S.u i j z - ev (P.uh i j) z

/-- `a ∂u/∂x − σx` on cell `(i, j)`. -/
noncomputable def hx (i j : ℕ) (z : ℝ × ℝ) : ℝ := P.a i j * S.ux i j z - ev (P.sx i j) z

/-- `a ∂u/∂y − σy` on cell `(i, j)`. -/
noncomputable def hy (i j : ℕ) (z : ℝ × ℝ) : ℝ := P.a i j * S.uy i j z - ev (P.sy i j) z

/-- The derivative of `e`. -/
noncomputable def eD (i j : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (S.ux i j z - ev (dx (P.uh i j)) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (S.uy i j z - ev (dy (P.uh i j)) z) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of `hx`. -/
noncomputable def hxD (i j : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (P.a i j * S.uxx i j z - ev (dx (P.sx i j)) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (P.a i j * S.uxy i j z - ev (dy (P.sx i j)) z) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The derivative of `hy`. -/
noncomputable def hyD (i j : ℕ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (P.a i j * S.uyx i j z - ev (dx (P.sy i j)) z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (P.a i j * S.uyy i j z - ev (dy (P.sy i j)) z) • ContinuousLinearMap.snd ℝ ℝ ℝ

variable {i j : ℕ}

/-- The derivative of the error `e` inside the cell. -/
lemma hasFDerivAt_e (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) {z : ℝ × ℝ}
    (hz : z ∈ P.inner i j) : HasFDerivAt (S.e i j) (S.eD i j z) z := by
  have := (S.du i hi j hj hp z hz).sub (hasFDerivAt_ev (P.uh i j) z)
  refine this.congr_fderiv ?_
  ext <;> simp [eD]

/-- The derivative of `hx` inside the cell. -/
lemma hasFDerivAt_hx (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) {z : ℝ × ℝ}
    (hz : z ∈ P.inner i j) : HasFDerivAt (S.hx i j) (S.hxD i j z) z := by
  have := ((S.dux i hi j hj hp z hz).const_mul (P.a i j : ℝ)).sub (hasFDerivAt_ev (P.sx i j) z)
  refine this.congr_fderiv ?_
  ext <;> simp [hxD]

/-- The derivative of `hy` inside the cell. -/
lemma hasFDerivAt_hy (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) {z : ℝ × ℝ}
    (hz : z ∈ P.inner i j) : HasFDerivAt (S.hy i j) (S.hyD i j z) z := by
  have := ((S.duy i hi j hj hp z hz).const_mul (P.a i j : ℝ)).sub (hasFDerivAt_ev (P.sy i j) z)
  refine this.congr_fderiv ?_
  ext <;> simp [hyD]

/-- The integrand `∇e · (a ∇u − σ) + c e²`. -/
noncomputable def A (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  (S.ux i j z - ev (dx (P.uh i j)) z) * S.hx i j z +
    (S.uy i j z - ev (dy (P.uh i j)) z) * S.hy i j z + P.c i j * (S.u i j z - ev (P.uh i j) z) ^ 2

attribute [local fun_prop] continuous_ev

/-- A bound for a polynomial on a cell. -/
lemma poly_bound (p : List (List ℚ)) (i j : ℕ) : ∃ K : ℝ, ∀ z ∈ P.cell i j, |ev p z| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_ev p).continuousOn (s := P.cell i j))
  exact ⟨K, fun z hz => by simpa [Real.norm_eq_abs] using hK z hz⟩

/-- A bound for the error `u − u_h` on a cell. -/
lemma e_bound (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    ∃ K : ℝ, ∀ z ∈ P.cell i j, |S.e i j z| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((S.cu i hi j hj hp).sub ((continuous_ev (P.uh i j)).continuousOn))
  exact ⟨K, fun z hz => by simpa [Real.norm_eq_abs, e] using hK z hz⟩

/-- `|x y| ≤ x² + y²`. -/
lemma abs_mul_le (x y : ℝ) : |x * y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]

/-- A function continuous except at the corners and bounded by `K (ux² + uy²) + K'` is
integrable on the cell (the energy is finite). -/
lemma int_of (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (P.cell i j \ P.crn i j)) (K K' : ℝ)
    (hb : ∀ z ∈ P.cell i j \ P.crn i j, |g z| ≤ K * (S.ux i j z ^ 2 + S.uy i j z ^ 2) + K') :
    IntegrableOn g (P.cell i j) :=
  integrableOn_of_bound measurableSet_Icc (P.crn_meas i j) (P.crn_null i j) (P.cell_finite i j)
    (S.fin i hi j hj hp) hg K K' hb

/-- A function continuous on the closed cell is integrable there. -/
lemma int_cont {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (P.cell i j)) :
    IntegrableOn g (P.cell i j) :=
  hg.integrableOn_compact isCompact_Icc

/-- `∂u/∂x` times a function continuous on the cell is integrable. -/
lemma int_ux (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (P.cell i j)) : IntegrableOn (fun z => S.ux i j z * r z) (P.cell i j) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  refine S.int_of hi hj hp ((S.cux i hi j hj hp).mul (hr.mono sdiff_subset)) 1 (R ^ 2)
    fun z hz => (abs_mul_le _ _).trans ?_
  have h := hR z hz.1
  rw [Real.norm_eq_abs] at h
  have : r z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (S.uy i j z)]

/-- `∂u/∂y` times a function continuous on the cell is integrable. -/
lemma int_uy (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (P.cell i j)) : IntegrableOn (fun z => S.uy i j z * r z) (P.cell i j) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  refine S.int_of hi hj hp ((S.cuy i hi j hj hp).mul (hr.mono sdiff_subset)) 1 (R ^ 2)
    fun z hz => (abs_mul_le _ _).trans ?_
  have h := hR z hz.1
  rw [Real.norm_eq_abs] at h
  have : r z ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (S.ux i j z)]

/-- `(∂u/∂x)²` is integrable. -/
lemma int_ux2 (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    IntegrableOn (fun z => S.ux i j z ^ 2) (P.cell i j) :=
  S.int_of hi hj hp ((S.cux i hi j hj hp).pow 2) 1 0 fun z _ => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (S.uy i j z)]

/-- `(∂u/∂y)²` is integrable. -/
lemma int_uy2 (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    IntegrableOn (fun z => S.uy i j z ^ 2) (P.cell i j) :=
  S.int_of hi hj hp ((S.cuy i hi j hj hp).pow 2) 1 0 fun z _ => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (S.ux i j z)]

/-- The error `e` is continuous on the closed cell. -/
lemma contE (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    ContinuousOn (S.e i j) (P.cell i j) :=
  (S.cu i hi j hj hp).sub (continuous_ev _).continuousOn

/-- A function `const * ux * r` with `r` continuous, plus another continuous function. -/
lemma int_x (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (k : ℝ) {r q : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (P.cell i j)) (hq : ContinuousOn q (P.cell i j)) :
    IntegrableOn (fun z => k * S.ux i j z ^ 2 + S.ux i j z * r z + q z) (P.cell i j) :=
  (((S.int_ux2 hi hj hp).const_mul k).add (S.int_ux hi hj hp hr)).add (int_cont hq)

/-- The same with `uy`. -/
lemma int_y (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (k : ℝ) {r q : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (P.cell i j)) (hq : ContinuousOn q (P.cell i j)) :
    IntegrableOn (fun z => k * S.uy i j z ^ 2 + S.uy i j z * r z + q z) (P.cell i j) :=
  (((S.int_uy2 hi hj hp).const_mul k).add (S.int_uy hi hj hp hr)).add (int_cont hq)

/-- The integrand `A` is integrable on the cell. -/
lemma intA (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    IntegrableOn (S.A i j) (P.cell i j) := by
  have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.cell i j)
  have cE := S.contE hi hj hp
  set a : ℝ := ((P.a i j : ℚ) : ℝ) with ha
  have hX := S.int_x hi hj hp a (r := fun z => -(ev (P.sx i j) z + a * ev (dx (P.uh i j)) z))
    (q := fun z => ev (dx (P.uh i j)) z * ev (P.sx i j) z) (by fun_prop) (by fun_prop)
  have hY := S.int_y hi hj hp a (r := fun z => -(ev (P.sy i j) z + a * ev (dy (P.uh i j)) z))
    (q := fun z => ev (dy (P.uh i j)) z * ev (P.sy i j) z) (by fun_prop) (by fun_prop)
  have hE : IntegrableOn (fun z => (P.c i j : ℝ) * S.e i j z ^ 2) (P.cell i j) :=
    int_cont (by fun_prop)
  refine ((hX.add hY).add hE).congr_fun (fun z _ => ?_) measurableSet_Icc
  simp only [A, hx, hy, e, ha, Pi.add_apply]
  ring

/-- The energy density is integrable on the cell. -/
lemma intE (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    IntegrableOn (fun z => (P.a i j : ℝ) * ((S.ux i j z - ev (dx (P.uh i j)) z) ^ 2 +
      (S.uy i j z - ev (dy (P.uh i j)) z) ^ 2) + P.c i j * (S.u i j z - ev (P.uh i j) z) ^ 2)
      (P.cell i j) := by
  have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.cell i j)
  have cE := S.contE hi hj hp
  set a : ℝ := ((P.a i j : ℚ) : ℝ) with ha
  have hX := S.int_x hi hj hp a (r := fun z => -(2 * a * ev (dx (P.uh i j)) z))
    (q := fun z => a * ev (dx (P.uh i j)) z ^ 2) (by fun_prop) (by fun_prop)
  have hY := S.int_y hi hj hp a (r := fun z => -(2 * a * ev (dy (P.uh i j)) z))
    (q := fun z => a * ev (dy (P.uh i j)) z ^ 2) (by fun_prop) (by fun_prop)
  have hE : IntegrableOn (fun z => (P.c i j : ℝ) * S.e i j z ^ 2) (P.cell i j) :=
    int_cont (by fun_prop)
  refine ((hX.add hY).add hE).congr_fun (fun z _ => ?_) measurableSet_Icc
  simp only [e, ha, Pi.add_apply]
  ring

/-- Flux of `e (a ∇u − σ)` through the top edge of cell `(i, j)` (outward). -/
noncomputable def top (i j : ℕ) : ℝ :=
  ∫ t in (P.x i : ℝ)..P.x (i + 1), S.e i j (t, P.y (j + 1)) * S.hy i j (t, P.y (j + 1))

/-- Flux through the bottom edge of cell `(i, j)` (inward). -/
noncomputable def bot (i j : ℕ) : ℝ :=
  ∫ t in (P.x i : ℝ)..P.x (i + 1), S.e i j (t, P.y j) * S.hy i j (t, P.y j)

/-- Flux through the right edge of cell `(i, j)` (outward). -/
noncomputable def rgt (i j : ℕ) : ℝ :=
  ∫ t in (P.y j : ℝ)..P.y (j + 1), S.e i j (P.x (i + 1), t) * S.hx i j (P.x (i + 1), t)

/-- Flux through the left edge of cell `(i, j)` (inward). -/
noncomputable def lft (i j : ℕ) : ℝ :=
  ∫ t in (P.y j : ℝ)..P.y (j + 1), S.e i j (P.x i, t) * S.hx i j (P.x i, t)

/-- **Divergence theorem on a cell**: `∫ (∇e · (a ∇u − σ) + c e²)` is the flux of `e (a ∇u − σ)`
through the four edges. It holds although the slope of `u` may blow up at the corners
(`integral_divergence_corners`). -/
lemma integral_A (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    ∫ z in P.cell i j, S.A i j z = (S.top i j - S.bot i j) + (S.rgt i j - S.lft i j) := by
  have hx0 : (P.x i : ℝ) < P.x (i + 1) := by exact_mod_cast hf.x_lt i hi
  have hy0 : (P.y j : ℝ) < P.y (j + 1) := by exact_mod_cast hf.y_lt j hj
  have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.cell i j \ P.crn i j)
  have ce := (S.contE hi hj hp).mono (sdiff_subset (t := P.crn i j))
  have chx : ContinuousOn (S.hx i j) (P.cell i j \ P.crn i j) :=
    ((continuous_const.continuousOn).mul (S.cux i hi j hj hp)).sub (c _)
  have chy : ContinuousOn (S.hy i j) (P.cell i j \ P.crn i j) :=
    ((continuous_const.continuousOn).mul (S.cuy i hi j hj hp)).sub (c _)
  -- Inside the cell, the divergence of `e (a ∇u − σ)` is `A`, because
  -- `a Δu = c u − f` and `div σ = c u_h − f`.
  have key : ∀ z ∈ P.inner i j,
      (S.e i j z • S.hxD i j z + S.hx i j z • S.eD i j z) (1, 0) +
        (S.e i j z • S.hyD i j z + S.hy i j z • S.eD i j z) (0, 1) = S.A i j z := by
    intro z hz
    have h1 := S.eq i hi j hj hp z hz
    have h2 := hf.bal i hi j hj hp z
    simp only [hxD, smul_add, eD, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', mul_zero, add_zero, hyD, zero_add, A, e]
    linear_combination (-(S.u i j z - ev (P.uh i j) z)) * h1 +
      (-(S.u i j z - ev (P.uh i j) z)) * h2
  have hint : IntegrableOn (fun z => (S.e i j z • S.hxD i j z + S.hx i j z • S.eD i j z) (1, 0) +
      (S.e i j z • S.hyD i j z + S.hy i j z • S.eD i j z) (0, 1)) (P.cell i j) :=
    (S.intA hi hj hp).congr_fun_ae (P.ae_cell fun z hz => (key z hz).symm)
  -- Near the corners, `e` is bounded and `a ∇u − σ` grows no faster than the corner bound.
  obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn (S.contE hi hj hp)
  obtain ⟨R1, hR1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_ev (P.sx i j)).continuousOn (s := P.cell i j))
  obtain ⟨R2, hR2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_ev (P.sy i j)).continuousOn (s := P.cell i j))
  obtain ⟨C, β, hβ, nx, ny⟩ := S.near i hi j hj hp
  have nE : ∀ z ∈ P.cell i j, |S.e i j z| ≤ E := fun z hz => by
    simpa [Real.norm_eq_abs] using hE z hz
  obtain ⟨gF, igF, bF⟩ := dominate (s := P.cell i j) Prod.snd (a := P.a i j) hy0 hβ nE
    (fun z hz => by simpa [Real.norm_eq_abs] using hR1 z hz) nx
  obtain ⟨gG, igG, bG⟩ := dominate (s := P.cell i j) Prod.fst (a := P.a i j) hx0 hβ nE
    (fun z hz => by simpa [Real.norm_eq_abs] using hR2 z hz) ny
  have hd := integral_divergence_corners hx0 hy0
    (fun z => S.e i j z * S.hx i j z) (fun z => S.e i j z * S.hy i j z)
    (fun z => S.e i j z • S.hxD i j z + S.hx i j z • S.eD i j z)
    (fun z => S.e i j z • S.hyD i j z + S.hy i j z • S.eD i j z)
    (ce.mul chx) (ce.mul chy)
    (fun z hz => (S.hasFDerivAt_e hi hj hp hz).mul (S.hasFDerivAt_hx hi hj hp hz))
    (fun z hz => (S.hasFDerivAt_e hi hj hp hz).mul (S.hasFDerivAt_hy hi hj hp hz))
    hint gF igF bF gG igG bG
  have e1 : ∫ z in P.cell i j, S.A i j z = ∫ z in P.cell i j,
      ((S.e i j z • S.hxD i j z + S.hx i j z • S.eD i j z) (1, 0) +
        (S.e i j z • S.hyD i j z + S.hy i j z • S.eD i j z) (0, 1)) :=
    integral_congr_ae (P.ae_cell fun z hz => (key z hz).symm)
  exact e1.trans hd

/-- `a x² ≤ 2 x p + t² / a` when `p + t = a x` (the step `x t ≤ (a x² + t² / a) / 2`). -/
lemma pw {a x p t : ℝ} (ha : 0 < a) (h : p + t = a * x) : a * x ^ 2 ≤ 2 * (x * p) + t ^ 2 / a := by
  have hp : p = a * x - t := by linarith
  subst hp
  have e : t ^ 2 / a = (a * x - t) ^ 2 / a + 2 * x * t - a * x ^ 2 := by
    field_simp
    ring
  have : 0 ≤ (a * x - t) ^ 2 / a := by positivity
  rw [e]
  nlinarith

lemma ev_q (i j : ℕ) (z : ℝ × ℝ) :
    ev (P.q i j) z = ((ev (P.sx i j) z - P.a i j * ev (dx (P.uh i j)) z) ^ 2 +
      (ev (P.sy i j) z - P.a i j * ev (dy (P.uh i j)) z) ^ 2) / P.a i j := by
  simp only [q, tx, ty, ev_smul, ev_add, ev_mul]
  push_cast
  ring

/-- The energy on one cell is at most `2 ∫ A + ∫ |σ − a ∇u_h|² / a`. -/
lemma energy_cell (hf : P.Facts) (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) :
    S.energy i j ≤ 2 * (∫ z in P.cell i j, S.A i j z) +
      ∫ z in P.cell i j, ev (P.q i j) z := by
  have ha : (0 : ℝ) < P.a i j := by exact_mod_cast hf.a_pos i hi j hj hp
  have c := fun p : List (List ℚ) => (continuous_ev p).continuousOn (s := P.cell i j)
  have iA : IntegrableOn (S.A i j) (P.cell i j) := S.intA hi hj hp
  have iQ : IntegrableOn (ev (P.q i j)) (P.cell i j) :=
    (c (P.q i j)).integrableOn_compact isCompact_Icc
  rw [← integral_const_mul, ← integral_add (iA.const_mul 2) iQ]
  refine setIntegral_mono_on (S.intE hi hj hp)
    ((iA.const_mul 2).add iQ) measurableSet_Icc fun z _ => ?_
  rw [ev_q]
  have p1 := pw (x := S.ux i j z - ev (dx (P.uh i j)) z) (p := S.hx i j z)
    (t := ev (P.sx i j) z - P.a i j * ev (dx (P.uh i j)) z) ha (by simp only [hx]; ring)
  have p2 := pw (x := S.uy i j z - ev (dy (P.uh i j)) z) (p := S.hy i j z)
    (t := ev (P.sy i j) z - P.a i j * ev (dy (P.uh i j)) z) ha (by simp only [hy]; ring)
  have hc : (0 : ℝ) ≤ P.c i j := by exact_mod_cast hf.c_nonneg i hi j hj hp
  have p3 := mul_nonneg hc (sq_nonneg (S.u i j z - ev (P.uh i j) z))
  simp only [A, add_div]
  linarith

/-! ### Edge terms cancel -/

/-- A sum of `top j − bottom j` over a column of cells is 0 when each top equals the next bottom
and the outer ones are 0. -/
lemma tele (T B : ℕ → ℝ) (M : ℕ) (h : ∀ j, j + 1 < M → T j = B (j + 1))
    (hT : ∀ j, j + 1 = M → T j = 0) (hB : 0 < M → B 0 = 0) :
    ∑ j ∈ Finset.range M, (T j - B j) = 0 := by
  cases M with
  | zero => simp
  | succ m =>
    rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ', hT m rfl,
      hB (Nat.succ_pos m), Finset.sum_congr rfl fun j hj => h j (by simp at hj; omega)]
    ring

/-- An integral is 0 when its integrand is 0 on the interval. -/
lemma int_zero {a b : ℝ} {F : ℝ → ℝ} (h : ∀ t ∈ uIcc a b, F t = 0) : ∫ t in a..b, F t = 0 :=
  (intervalIntegral.integral_congr (g := fun _ => 0) h).trans intervalIntegral.integral_zero

/-- The same sum, over the cells of the plate only: `outer side − inner side` adds up to 0 when
each side shared by two cells of the plate gives the same term on both sides, and each side on
the boundary of the plate gives 0. -/
lemma tele2 (p : ℕ → Bool) (T B : ℕ → ℝ) (M : ℕ)
    (h : ∀ j, j + 1 < M → p j = true → p (j + 1) = true → T j = B (j + 1))
    (hT : ∀ j < M, p j = true → (decide (j + 1 < M) && p (j + 1)) = false → T j = 0)
    (hB : ∀ j < M, p j = true → (decide (0 < j) && p (j - 1)) = false → B j = 0) :
    ∑ j ∈ Finset.range M, (if p j = true then T j - B j else 0) = 0 := by
  have e : ∀ j ∈ Finset.range M, (if p j = true then T j - B j else 0) =
      (if p j = true then T j else 0) - (if p j = true then B j else 0) := by
    intro j _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e]
  refine tele _ _ M (fun j hj => ?_) (fun j hj => ?_) (fun hM => ?_)
  · cases hpj : p j <;> cases hpk : p (j + 1)
    · simp
    · rw [hB (j + 1) hj hpk (by simp [hpj])]
      simp
    · rw [hT j (by omega) hpj (by simp [hpk])]
      simp
    · simp only [↓reduceIte]
      exact h j hj hpj hpk
  · cases hpj : p j
    · simp
    · rw [hT j (by omega) hpj (by simp [hj])]
      simp
  · cases hpj : p 0
    · simp
    · rw [hB 0 hM hpj (by simp)]
      simp

/-- Two integrals over `[a, b]` are equal when the integrands agree strictly inside. -/
lemma int_congr_Ioo {a b : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ} (h : ∀ t ∈ Ioo a b, F t = G t) :
    ∫ t in a..b, F t = ∫ t in a..b, G t := by
  refine intervalIntegral.integral_congr_ae ?_
  have hb : ∀ᵐ t ∂volume, t ≠ b := by rw [ae_iff]; simp
  filter_upwards [hb] with t htb ht
  rw [uIoc_of_le hab] at ht
  exact h t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

/-- An integral over `[a, b]` is 0 when its integrand is 0 strictly inside. -/
lemma int_zero_Ioo {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ} (h : ∀ t ∈ Ioo a b, F t = 0) :
    ∫ t in a..b, F t = 0 :=
  (int_congr_Ioo hab (G := fun _ => 0) h).trans intervalIntegral.integral_zero

variable (hf : P.Facts)
include hf

lemma top_eq (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (ho : P.openT i j = true) :
    S.top i j = S.bot i (j + 1) := by
  refine int_congr_Ioo (by exact_mod_cast (hf.x_lt i hi).le) fun t ht => ?_
  obtain ⟨m1, m2⟩ := S.matchY i hi j hj hp ho t ht
  simp only [e, hy, m1, hf.uhY i hi j hj hp ho t, hf.syY i hi j hj hp ho t, m2]

lemma rgt_eq (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (ho : P.openR i j = true) :
    S.rgt i j = S.lft (i + 1) j := by
  refine int_congr_Ioo (by exact_mod_cast (hf.y_lt j hj).le) fun t ht => ?_
  obtain ⟨m1, m2⟩ := S.matchX i hi j hj hp ho t ht
  simp only [e, hx, m1, hf.uhX i hi j hj hp ho t, hf.sxX i hi j hj hp ho t, m2]

lemma top_zero (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (ho : P.openT i j = false) :
    S.top i j = 0 := by
  refine int_zero_Ioo (by exact_mod_cast (hf.x_lt i hi).le) fun t ht => ?_
  have hb := S.edgeT i hi j hj hp ho t ht
  cases hc : P.insY i (j + 1)
  · simp [e, hb.1 hc, hf.topD i hi j hj hp ho hc t]
  · simp [hy, hb.2 hc, hf.topI i hi j hj hp ho hc t]

lemma bot_zero (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (ho : P.openB i j = false) :
    S.bot i j = 0 := by
  refine int_zero_Ioo (by exact_mod_cast (hf.x_lt i hi).le) fun t ht => ?_
  have hb := S.edgeB i hi j hj hp ho t ht
  cases hc : P.insY i j
  · simp [e, hb.1 hc, hf.botD i hi j hj hp ho hc t]
  · simp [hy, hb.2 hc, hf.botI i hi j hj hp ho hc t]

lemma rgt_zero (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (ho : P.openR i j = false) :
    S.rgt i j = 0 := by
  refine int_zero_Ioo (by exact_mod_cast (hf.y_lt j hj).le) fun t ht => ?_
  have hb := S.edgeR i hi j hj hp ho t ht
  cases hc : P.insX (i + 1) j
  · simp [e, hb.1 hc, hf.rightD i hi j hj hp ho hc t]
  · simp [hx, hb.2 hc, hf.rightI i hi j hj hp ho hc t]

lemma lft_zero (hi : i < P.N) (hj : j < P.M) (hp : P.inside i j) (ho : P.openL i j = false) :
    S.lft i j = 0 := by
  refine int_zero_Ioo (by exact_mod_cast (hf.y_lt j hj).le) fun t ht => ?_
  have hb := S.edgeL i hi j hj hp ho t ht
  cases hc : P.insX i j
  · simp [e, hb.1 hc, hf.leftD i hi j hj hp ho hc t]
  · simp [hx, hb.2 hc, hf.leftI i hi j hj hp ho hc t]

/-- The terms on the sides of the cells add up to 0 over the plate. -/
lemma sum_A :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, S.A i j z else 0) = 0 := by
  have e : ∀ i ∈ Finset.range P.N, ∀ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, S.A i j z else 0) =
        (if P.inside i j then S.top i j - S.bot i j else 0) +
          (if P.inside i j then S.rgt i j - S.lft i j else 0) := by
    intro i hi j hj
    split_ifs with hp
    · exact S.integral_A hf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hp
    · simp
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e i hi j hj]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if P.inside i j then S.rgt i j - S.lft i j else 0)]
  rw [Finset.sum_eq_zero fun i hi => ?_, Finset.sum_eq_zero fun j hj => ?_, add_zero]
  · -- Along a row of cells.
    have hj := Finset.mem_range.1 hj
    refine tele2 (fun i => P.inside i j) _ _ P.N (fun i h hp hq => ?_)
      (fun i hi hp ho => ?_) (fun i hi hp ho => ?_)
    · exact S.rgt_eq hf (by omega) hj hp (by simp [openR, h, hq])
    · exact S.rgt_zero hf hi hj hp ho
    · exact S.lft_zero hf hi hj hp ho
  · -- Along a column of cells.
    have hi := Finset.mem_range.1 hi
    refine tele2 (fun j => P.inside i j) _ _ P.M (fun j h hp hq => ?_)
      (fun j hj hp ho => ?_) (fun j hj hp ho => ?_)
    · exact S.top_eq hf hi (by omega) hp (by simp [openT, h, hq])
    · exact S.top_zero hf hi hj hp ho
    · exact S.bot_zero hf hi hj hp ho

/-! ### The bound -/

lemma sum_q :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
      (if P.inside i j then ∫ z in P.cell i j, ev (P.q i j) z else 0) = (P.eta2 : ℝ) := by
  simp only [eta2, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  cases P.inside i j
  · simp
  · simp only [↓reduceIte]
    exact integral_rect _ (hf.x_lt i (Finset.mem_range.1 hi)).le
      (hf.y_lt j (Finset.mem_range.1 hj)).le

/-- **The energy of the error is at most `η²`**: for every exact solution `u`,
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ η²` over the cells of the plate. -/
theorem energy_le :
    ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
      (if P.inside i j then S.energy i j else 0) ≤ P.eta2 := by
  calc ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
        (if P.inside i j then S.energy i j else 0)
      ≤ ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
          (2 * (if P.inside i j then ∫ z in P.cell i j, S.A i j z else 0) +
            (if P.inside i j then ∫ z in P.cell i j, ev (P.q i j) z else 0)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
          split_ifs with hp
          · exact S.energy_cell hf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hp
          · simp
    _ = 2 * (∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
            (if P.inside i j then ∫ z in P.cell i j, S.A i j z else 0)) +
          ∑ i ∈ Finset.range P.N, ∑ j ∈ Finset.range P.M,
            (if P.inside i j then ∫ z in P.cell i j, ev (P.q i j) z else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = P.eta2 := by rw [S.sum_A hf, sum_q hf]; ring

end Sol

end Plate

end Hypercircle2

end Englib
