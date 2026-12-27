/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ
public import Englib.Core.QuadForm
public import Englib.Core.Structure.Shakedown.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Shakedown: ductile structures under loads that vary again and again

A ductile structure may yield a little at the start of its life and then answer elastically: the
first plastic strains leave internal forces that help it. It *shakes down*. If it does not, each
cycle of load adds plastic strain, always the same way (ratcheting) or to and fro (alternating
plasticity, which leads to low-cycle fatigue), although no single load would make it collapse.

The structure is discrete: internal forces `s` (bar forces, moments at the ends of beams, stresses
at points), equilibrium `A s = p` with the nodal loads `p`, elastic strains `F s`, plastic strains
`e` and imposed strains `θ` (from temperature, for example), and a convex set `Y` of internal forces
that the material can carry. Plastic flow obeys the principle of maximum plastic work (the
associated flow rule of perfect plasticity).

## Main definitions

* `Shakedown.Elastic`: the internal forces that the structure would have if it never yielded.
* `Shakedown.History`: a life of the elastic, perfectly plastic structure, in real time: the loads
  follow any path in a polytope, and equilibrium, compatibility, the yield condition and the flow
  rule hold at every moment.

## Main statements

* `Shakedown.History.work_le`: **Melan's static theorem, with a bound**: if one constant field `ρ`
  of self-balanced internal forces, added to the elastic answer, stays inside `Y / α` with `α > 1`
  at every corner of the load polytope, then **the total plastic work of every history, however long
  and in whatever order the loads come, is at most `α / (α − 1)` times the elastic energy of `ρ`**.
  So neither ratcheting nor alternating plasticity goes on for ever.
* `Shakedown.History.abs_dot_plastic_le`: the plastic strain itself is bounded at every time, by the
  plastic work and the strength.
* `Shakedown.not_melan_of_mechanism`: **Koiter's kinematic theorem, as a bound**: plastic strains at
  the corners whose sum fits a displacement of the nodes give a load factor beyond which no such `ρ`
  exists.
* `Shakedown.History.never_settles`: **beyond that factor the structure never shakes down**: in
  every history that keeps coming back to every corner, the plastic strain changes again after any
  time.

## Implementation notes

The histories are those of the model: small displacements, perfect plasticity (no hardening), no
buckling, no fatigue, no effect of the rate of loading, no inertia, elastic constants and strengths
that do not depend on the temperature. The theorems hold for every history that satisfies the
equations; they do not prove that one exists. The plastic strain is continuous and has a rate to the
right at every time, so its rate may jump; the loads may vary in any way inside the polytope, even
jump.

A bound on the total plastic work means that the plastic work done after a time tends to 0, not
that it is 0 from some known time on.

The theorems are standard; see [Rad, *A review of elasto-plastic shakedown analysis*][rad2018review]
for their statements.

## Tags

shakedown, Melan, Koiter, ratcheting, alternating plasticity, residual stress, thermal cycling,
perfect plasticity

## Summary

- Contents: shakedown of discrete ductile structures under loads that vary in a polytope
- Results: **Melan's theorem with a bound of the total plastic work**; **Koiter's bound, and plastic
  flow that never ends beyond it**
-/

@[expose] public section

open Matrix Set Filter Topology

namespace Englib

namespace Shakedown

variable {δ ι : Type*} [Fintype δ] [Fintype ι]

/-- A load of the structure: nodal loads and strains imposed on its parts (by temperature). -/
abbrev Load (δ ι : Type*) := (δ → ℝ) × (ι → ℝ)

/-- **The elastic answer** `s` to the load `(p, θ)`: it balances the nodal loads, and the elastic
strains with the imposed ones fit a displacement `u` of the nodes. -/
def Elastic (A : Matrix δ ι ℝ) (F : Matrix ι ι ℝ) (L : Load δ ι) (s : ι → ℝ) : Prop :=
  A *ᵥ s = L.1 ∧ ∃ u : δ → ℝ, F *ᵥ s + L.2 = u ᵥ* A

/-- **A life of the elastic, perfectly plastic structure** under loads in the set `P`, from time 0
on, that starts with no plastic strain. -/
structure History (A : Matrix δ ι ℝ) (F : Matrix ι ι ℝ) (Y : Set (ι → ℝ)) (P : Set (Load δ ι)) where
  /-- The load at each time. -/
  load : ℝ → Load δ ι
  /-- The internal forces. -/
  s : ℝ → ι → ℝ
  /-- The plastic strains. -/
  e : ℝ → ι → ℝ
  /-- The rate of the plastic strains, to the right of each time. -/
  rate : ℝ → ι → ℝ
  /-- The plastic work done since time 0. -/
  work : ℝ → ℝ
  /-- The loads stay in `P`, in any order and at any speed. -/
  load_mem : ∀ t, 0 ≤ t → load t ∈ P
  /-- Equilibrium at every time. -/
  balance : ∀ t, 0 ≤ t → A *ᵥ s t = (load t).1
  /-- Compatibility at every time: elastic, plastic and imposed strains together fit a
  displacement of the nodes. -/
  fits : ∀ t, 0 ≤ t → ∃ u : δ → ℝ, F *ᵥ s t + e t + (load t).2 = u ᵥ* A
  /-- The internal forces stay within the strength. -/
  yield : ∀ t, 0 ≤ t → s t ∈ Y
  /-- Flow rule (maximum plastic work): no internal forces within the strength would do more work on
  the plastic strain rate than the actual ones. -/
  flow : ∀ t, 0 ≤ t → ∀ τ ∈ Y, τ ⬝ᵥ rate t ≤ s t ⬝ᵥ rate t
  /-- The plastic strains are continuous. -/
  e_cont : ContinuousOn e (Ici 0)
  /-- `rate` is their rate. -/
  e_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt e (rate t) (Ici t) t
  /-- The plastic work is continuous. -/
  work_cont : ContinuousOn work (Ici 0)
  /-- Its rate is `s · ė`. -/
  work_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt work (s t ⬝ᵥ rate t) (Ici t) t
  /-- No plastic strain at time 0. -/
  e_zero : e 0 = 0
  /-- No plastic work at time 0. -/
  work_zero : work 0 = 0

/-- The flexibility `F` is symmetric and stores at least `κ / 2` times the squared internal forces,
for some `κ > 0`. -/
def Stores (F : Matrix ι ι ℝ) (κ : ℝ) : Prop :=
  Fᵀ = F ∧ 0 < κ ∧ ∀ x : ι → ℝ, κ * (x ⬝ᵥ x) ≤ x ⬝ᵥ F *ᵥ x

section Elastic

variable {A : Matrix δ ι ℝ} {F : Matrix ι ι ℝ}

theorem Elastic.smul {L : Load δ ι} {s : ι → ℝ} (h : Elastic A F L s) (c : ℝ) :
    Elastic A F (c • L) (c • s) := by
  obtain ⟨h1, u, hu⟩ := h
  refine ⟨by rw [mulVec_smul, h1]; rfl, c • u, ?_⟩
  rw [mulVec_smul, smul_vecMul, ← hu, smul_add]; rfl

/-- The elastic answer to a load in the polytope with corners `L i` is in the polytope with corners
the elastic answers `s i`. -/
theorem exists_elastic {κ : Type*} {L : κ → Load δ ι} {s : κ → ι → ℝ}
    (h : ∀ i, Elastic A F (L i) (s i)) {l : Load δ ι} (hl : l ∈ convexHull ℝ (range L)) :
    ∃ σ ∈ convexHull ℝ (range s), Elastic A F l σ := by
  have key : convexHull ℝ (range L) ⊆ {l | ∃ σ ∈ convexHull ℝ (range s), Elastic A F l σ} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨s i, subset_convexHull ℝ _ ⟨i, rfl⟩, h i⟩
    · rintro l ⟨σ, hσ, h1, u, hu⟩ l' ⟨σ', hσ', h1', u', hu'⟩ a b ha hb hab
      refine ⟨a • σ + b • σ', convex_convexHull ℝ _ hσ hσ' ha hb hab, ?_, a • u + b • u', ?_⟩
      · rw [mulVec_add, mulVec_smul, mulVec_smul, h1, h1']; rfl
      · rw [mulVec_add, mulVec_smul, mulVec_smul, add_vecMul, smul_vecMul, smul_vecMul, ← hu, ← hu']
        simp only [Prod.snd_add, Prod.smul_snd, smul_add]
        abel
  exact key hl

omit [Fintype δ] in
/-- `x · F y = y · F x` when `F` is symmetric. -/
theorem dot_symm (hF : Fᵀ = F) (x y : ι → ℝ) : x ⬝ᵥ F *ᵥ y = y ⬝ᵥ F *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hF, dotProduct_comm]

/-- Self-balanced internal forces do no work on strains that fit a displacement. -/
theorem dot_fits {x : ι → ℝ} (hx : A *ᵥ x = 0) (u : δ → ℝ) : x ⬝ᵥ (u ᵥ* A) = 0 := by
  rw [dotProduct_comm, ← dotProduct_mulVec, hx, dotProduct_zero]

end Elastic

namespace History

variable {A : Matrix δ ι ℝ} {F : Matrix ι ι ℝ} {Y : Set (ι → ℝ)} {P : Set (Load δ ι)}

/-- The residual internal forces (`s` minus an elastic answer `σ`) are self-balanced. -/
theorem residual_balanced (H : History A F Y P) {t : ℝ} (ht : 0 ≤ t) {σ : ι → ℝ}
    (hσ : Elastic A F (H.load t) σ) : A *ᵥ (H.s t - σ) = 0 := by
  rw [mulVec_sub, H.balance t ht, hσ.1, sub_self]

/-- Self-balanced forces do no work on the residual elastic strains with the plastic ones. -/
theorem residual_work (H : History A F Y P) {t : ℝ} (ht : 0 ≤ t) {σ : ι → ℝ}
    (hσ : Elastic A F (H.load t) σ) {x : ι → ℝ} (hx : A *ᵥ x = 0) :
    x ⬝ᵥ F *ᵥ (H.s t - σ) + x ⬝ᵥ H.e t = 0 := by
  obtain ⟨u, hu⟩ := H.fits t ht
  obtain ⟨-, w, hw⟩ := hσ
  have e : F *ᵥ (H.s t - σ) + H.e t = u ᵥ* A - w ᵥ* A := by
    rw [mulVec_sub, ← hu, ← hw]; abel
  rw [← dotProduct_add, e, dotProduct_sub, dot_fits hx, dot_fits hx, sub_zero]

/-- Between two times, the change of the residual forces is bounded by that of the plastic
strains. -/
theorem residual_change (H : History A F Y P) {κ : ℝ} (hF : Stores F κ) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') {σ σ' : ι → ℝ} (hσ : Elastic A F (H.load t) σ)
    (hσ' : Elastic A F (H.load t') σ') :
    ((H.s t' - σ') - (H.s t - σ)) ⬝ᵥ ((H.s t' - σ') - (H.s t - σ)) ≤
      (1 / κ ^ 2) * ((H.e t' - H.e t) ⬝ᵥ (H.e t' - H.e t)) := by
  obtain ⟨-, hκ, hc⟩ := hF
  set x := (H.s t' - σ') - (H.s t - σ) with hx
  have hx0 : A *ᵥ x = 0 := by
    rw [hx, mulVec_sub, H.residual_balanced ht' hσ', H.residual_balanced ht hσ, sub_zero]
  have h1 := H.residual_work ht hσ hx0
  have h2 := H.residual_work ht' hσ' hx0
  have h3 : x ⬝ᵥ F *ᵥ x + x ⬝ᵥ (H.e t' - H.e t) = 0 := by
    conv_lhs => enter [1, 2]; rw [hx, mulVec_sub]
    rw [dotProduct_sub, dotProduct_sub]; linarith
  have h4 := hc x
  -- Young's inequality, component by component
  have h5 : -(x ⬝ᵥ (H.e t' - H.e t)) ≤
      κ / 2 * (x ⬝ᵥ x) + 1 / (2 * κ) * ((H.e t' - H.e t) ⬝ᵥ (H.e t' - H.e t)) := by
    simp only [dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    set a := x i
    set b := (H.e t' - H.e t) i
    have : κ / 2 * (a * a) + 1 / (2 * κ) * (b * b) + a * b = (κ * a + b) ^ 2 / (2 * κ) := by
      field_simp; ring
    have h : 0 ≤ (κ * a + b) ^ 2 / (2 * κ) := by positivity
    linarith
  have h6 : κ / 2 * (x ⬝ᵥ x) ≤ 1 / (2 * κ) * ((H.e t' - H.e t) ⬝ᵥ (H.e t' - H.e t)) := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 / κ)
  have e1 : 2 / κ * (κ / 2 * (x ⬝ᵥ x)) = x ⬝ᵥ x := by field_simp
  have e2 : 2 / κ * (1 / (2 * κ) * ((H.e t' - H.e t) ⬝ᵥ (H.e t' - H.e t))) =
      1 / κ ^ 2 * ((H.e t' - H.e t) ⬝ᵥ (H.e t' - H.e t)) := by field_simp
  rwa [e1, e2] at h7

/-- The residual forces are continuous in time, although the loads may jump. -/
theorem residual_tendsto (H : History A F Y P) {κ : ℝ} (hF : Stores F κ) {σ : ℝ → ι → ℝ}
    (hσ : ∀ t, 0 ≤ t → Elastic A F (H.load t) (σ t)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun t' => H.s t' - σ t') (𝓝[Ici 0] t) (𝓝 (H.s t - σ t)) := by
  have he : Tendsto (fun t' => H.e t' - H.e t) (𝓝[Ici 0] t) (𝓝 0) := by
    have := (H.e_cont t ht).tendsto.sub_const (H.e t)
    simpa using this
  have hd : Tendsto (fun t' => (1 / κ ^ 2) * ((H.e t' - H.e t) ⬝ᵥ (H.e t' - H.e t)))
      (𝓝[Ici 0] t) (𝓝 0) := by
    have h : Tendsto (fun t' => (H.e t' - H.e t) ⬝ᵥ (H.e t' - H.e t)) (𝓝[Ici 0] t)
        (𝓝 ((0 : ι → ℝ) ⬝ᵥ 0)) := by
      simp only [dotProduct]
      exact tendsto_finsetSum _ fun i _ =>
        ((tendsto_pi_nhds.1 he) i).mul ((tendsto_pi_nhds.1 he) i)
    rw [dotProduct_zero] at h
    have h' := h.const_mul (1 / κ ^ 2)
    rwa [mul_zero] at h'
  rw [tendsto_pi_nhds]
  intro i
  have hs : Tendsto (fun t' => ((H.s t' - σ t') i - (H.s t - σ t) i) ^ 2) (𝓝[Ici 0] t) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hd
    filter_upwards [self_mem_nhdsWithin] with t' ht'
    refine le_trans ?_ (H.residual_change hF ht ht' (hσ t ht) (hσ t' ht'))
    set x := (H.s t' - σ t') - (H.s t - σ t)
    have : ((H.s t' - σ t') i - (H.s t - σ t) i) ^ 2 = x i * x i := by
      simp only [x, Pi.sub_apply]; ring
    rw [this]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have := (tendsto_pow_eq_zero_iff_aux hs)
  simpa using this.add_const ((H.s t - σ t) i)
where
  /-- A quantity whose square tends to 0 tends to 0. -/
  tendsto_pow_eq_zero_iff_aux {f : ℝ → ℝ} {l : Filter ℝ} (h : Tendsto (fun t => f t ^ 2) l (𝓝 0)) :
      Tendsto f l (𝓝 0) := by
    have h' := (Real.continuous_sqrt.tendsto 0).comp h
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h'
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h'

/-- A quantity that starts at `f 0` and never grows (rate to the right at most 0) stays at most
`f 0`. -/
theorem le_start {f f' : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hn : ∀ t, 0 ≤ t → f' t ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) : f t ≤ f 0 :=
  image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t) (B := fun _ => f 0)
    (B' := fun _ => 0) (hc.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1) le_rfl
    continuousOn_const (fun x _ => hasDerivWithinAt_const x _ _) (fun x hx => hn x hx.1)
    ⟨ht, le_rfl⟩

/-- **Melan's static shakedown theorem, with a bound of the plastic work.** Let the loads stay in
the polytope with corners `L i`, with elastic answers `s i`. If a constant field `ρ` of
self-balanced internal forces keeps `α (s i + ρ)` within the strength at every corner, with `α > 1`,
then at every time of every history the plastic work done so far is at most `α / (α − 1) · ½ ρ · F
ρ`. The bound does not depend on the time, on the number of cycles or on the order of the loads. -/
theorem work_le {κ' : Type*} {L : κ' → Load δ ι} (H : History A F Y (convexHull ℝ (range L)))
    {κ : ℝ} (hF : Stores F κ) (hY : Convex ℝ Y) {s : κ' → ι → ℝ}
    (hs : ∀ i, Elastic A F (L i) (s i)) {ρ : ι → ℝ} (hρ : A *ᵥ ρ = 0) {α : ℝ} (hα : 1 < α)
    (safe : ∀ i, α • (s i + ρ) ∈ Y) {t : ℝ} (ht : 0 ≤ t) :
    H.work t ≤ α / (α - 1) * (1 / 2 * (ρ ⬝ᵥ F *ᵥ ρ)) := by
  classical
  have hα0 : 0 < α := by linarith
  -- the elastic answer at each time, and that it is safe
  have hex : ∀ t, ∃ σ, 0 ≤ t → σ ∈ convexHull ℝ (range s) ∧ Elastic A F (H.load t) σ := fun t => by
    by_cases h0 : 0 ≤ t
    · obtain ⟨σ, h1, h2⟩ := exists_elastic hs (H.load_mem t h0)
      exact ⟨σ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h h0⟩
  choose σ hσ using hex
  have hsafe : ∀ t, 0 ≤ t → α • (σ t + ρ) ∈ Y := fun t h0 => by
    have hsub : convexHull ℝ (range s) ⊆ {x | α • (x + ρ) ∈ Y} := by
      refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_
      · rintro _ ⟨i, rfl⟩; exact safe i
      · have := hY hx hy ha hb hab
        simp only [Set.mem_ofPred_eq]
        convert this using 1
        have e : ρ = a • ρ + b • ρ := by rw [← add_smul, hab, one_smul]
        nth_rewrite 1 [e]
        simp only [smul_add, smul_smul, mul_comm α]
        abel
    exact hsub (hσ t h0).1
  have hel : ∀ t, 0 ≤ t → Elastic A F (H.load t) (σ t) := fun t h0 => (hσ t h0).2
  set r : ℝ → ι → ℝ := fun t => H.s t - σ t with hr
  set R : ℝ → ℝ := fun t => 1 / 2 * ((r t - ρ) ⬝ᵥ F *ᵥ (r t - ρ)) with hR
  -- the exact change of the energy between two times
  have hchange : ∀ t t', 0 ≤ t → 0 ≤ t' →
      R t' - R t = -(1 / 2) * (((r t - ρ) + (r t' - ρ)) ⬝ᵥ (H.e t' - H.e t)) := by
    intro t t' h0 h0'
    set x := r t - ρ
    set y := r t' - ρ
    have hxy : A *ᵥ (x + y) = 0 := by
      simp only [x, y, mulVec_add, mulVec_sub, hρ, sub_zero, hr]
      rw [← mulVec_sub, ← mulVec_sub, H.residual_balanced h0 (hel t h0),
        H.residual_balanced h0' (hel t' h0'), add_zero]
    have h1 := H.residual_work h0 (hel t h0) hxy
    have h2 := H.residual_work h0' (hel t' h0') hxy
    have e1 : F *ᵥ (H.s t - σ t) = F *ᵥ x + F *ᵥ ρ := by
      rw [← mulVec_add]; congr 1; simp only [x, hr]; abel
    have e2 : F *ᵥ (H.s t' - σ t') = F *ᵥ y + F *ᵥ ρ := by
      rw [← mulVec_add]; congr 1; simp only [y, hr]; abel
    rw [e1] at h1
    rw [e2] at h2
    have h3 := dot_symm hF.1 x y
    simp only [dotProduct_add, add_dotProduct, dotProduct_sub] at h1 h2 ⊢
    simp only [hR]
    linarith
  have hcr : ∀ t, 0 ≤ t → Tendsto r (𝓝[Ici 0] t) (𝓝 (r t)) := fun t h0 =>
    H.residual_tendsto hF hel h0
  have hdot : ∀ {l : Filter ℝ} {f g : ℝ → ι → ℝ} {a b : ι → ℝ}, Tendsto f l (𝓝 a) →
      Tendsto g l (𝓝 b) → Tendsto (fun t => f t ⬝ᵥ g t) l (𝓝 (a ⬝ᵥ b)) := by
    intro l f g a b hf hg
    simp only [dotProduct]
    exact tendsto_finsetSum _ fun i _ => ((tendsto_pi_nhds.1 hf) i).mul ((tendsto_pi_nhds.1 hg) i)
  have hRc : ContinuousOn R (Ici 0) := fun t h0 => by
    have h1 : Tendsto (fun t' => ((r t - ρ) + (r t' - ρ)) ⬝ᵥ (H.e t' - H.e t)) (𝓝[Ici 0] t)
        (𝓝 (((r t - ρ) + (r t - ρ)) ⬝ᵥ (H.e t - H.e t))) :=
      hdot (((hcr t h0).sub_const ρ).const_add _) ((H.e_cont t h0).tendsto.sub_const _)
    rw [sub_self, dotProduct_zero] at h1
    have h2 := (h1.const_mul (-(1 / 2))).add_const (R t)
    rw [mul_zero, zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t' h0'
    rw [← hchange t t' h0 h0']; ring
  have hRd : ∀ t, 0 ≤ t → HasDerivWithinAt R (-((r t - ρ) ⬝ᵥ H.rate t)) (Ici t) t := fun t h0 => by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have hsub : 𝓝[Ioi t] t ≤ 𝓝[Ici 0] t :=
      nhdsWithin_mono t fun y hy => h0.trans (le_of_lt hy)
    have hes : Tendsto (slope H.e t) (𝓝[Ioi t] t) (𝓝 (H.rate t)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
        (hasDerivWithinAt_Ioi_iff_Ici.2 (H.e_deriv t h0))
    have h1 := (hdot ((((hcr t h0).mono_left hsub).sub_const ρ).const_add (r t - ρ)) hes).const_mul
      (-(1 / 2))
    have e0 : -(1 / 2) * (((r t - ρ) + (r t - ρ)) ⬝ᵥ H.rate t) = -((r t - ρ) ⬝ᵥ H.rate t) := by
      rw [add_dotProduct]; ring
    rw [e0] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t' h1'
    have h0' : 0 ≤ t' := h0.trans (le_of_lt h1')
    rw [slope_def_field, hchange t t' h0 h0', slope, vsub_eq_sub, dotProduct_smul, smul_eq_mul]
    ring
  -- the quantity that never grows
  set β := 1 - 1 / α with hβ
  have hβ0 : 0 < β := by rw [hβ, sub_pos, div_lt_one hα0]; exact hα
  have hG := le_start (f := fun t => β * H.work t + R t)
    (f' := fun t => β * (H.s t ⬝ᵥ H.rate t) + -((r t - ρ) ⬝ᵥ H.rate t))
    ((H.work_cont.const_mul β).add hRc)
    (fun t h0 => ((H.work_deriv t h0).const_mul β).add (hRd t h0)) (fun t h0 => by
      have h1 := H.flow t h0 _ (hsafe t h0)
      rw [smul_dotProduct, smul_eq_mul] at h1
      have h2 : (σ t + ρ) ⬝ᵥ H.rate t ≤ 1 / α * (H.s t ⬝ᵥ H.rate t) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hα0]; linarith
      have h3 : (r t - ρ) ⬝ᵥ H.rate t = H.s t ⬝ᵥ H.rate t - (σ t + ρ) ⬝ᵥ H.rate t := by
        simp only [hr, sub_dotProduct, add_dotProduct]; ring
      rw [h3, hβ]; linarith) ht
  -- the start: no plastic strain, so no residual forces
  have hr0 : r 0 = 0 := by
    have hb := H.residual_balanced le_rfl (hel 0 le_rfl)
    have h1 := H.residual_work le_rfl (hel 0 le_rfl) hb
    rw [H.e_zero, dotProduct_zero, add_zero] at h1
    have h2 := hF.2.2 (H.s 0 - σ 0)
    rw [h1] at h2
    have h3 : (H.s 0 - σ 0) ⬝ᵥ (H.s 0 - σ 0) ≤ 0 := nonpos_of_mul_nonpos_right h2 hF.2.1
    have h4 : 0 ≤ (H.s 0 - σ 0) ⬝ᵥ (H.s 0 - σ 0) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact dotProduct_self_eq_zero.1 (le_antisymm h3 h4)
  have hR0 : R 0 = 1 / 2 * (ρ ⬝ᵥ F *ᵥ ρ) := by
    simp only [hR, hr0, zero_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hRt : 0 ≤ R t := by
    have h1 := hF.2.2 (r t - ρ)
    have h2 : 0 ≤ (r t - ρ) ⬝ᵥ (r t - ρ) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have := mul_nonneg hF.2.1.le h2
    simp only [hR]; linarith
  simp only [H.work_zero, mul_zero, zero_add, hR0] at hG
  have hfin : β * H.work t ≤ 1 / 2 * (ρ ⬝ᵥ F *ᵥ ρ) := by linarith
  have e : α / (α - 1) = 1 / β := by
    have : α - 1 ≠ 0 := by linarith
    rw [hβ]; field_simp
  rw [e, div_mul_eq_mul_div, one_mul, le_div_iff₀ hβ0]
  linarith

/-- **The plastic strain is bounded by the plastic work**: when `τ` and `−τ` are within the
strength, `|τ · e|` is at most the plastic work, at every time. For a bar that yields at `± c`, with
`τ` the force `c` in this bar alone, its plastic stretch is at most the plastic work divided by `c`.
-/
theorem abs_dot_plastic_le (H : History A F Y P) {τ : ι → ℝ} (h1 : τ ∈ Y) (h2 : -τ ∈ Y) {t : ℝ}
    (ht : 0 ≤ t) : |τ ⬝ᵥ H.e t| ≤ H.work t := by
  have key : ∀ τ ∈ Y, τ ⬝ᵥ H.e t ≤ H.work t := fun τ hτ => by
    have hdc : ∀ s : Set ℝ, ∀ t, ContinuousWithinAt H.e s t →
        ContinuousWithinAt (fun t => τ ⬝ᵥ H.e t) s t := fun s t h => by
      simp only [dotProduct]
      exact tendsto_finsetSum _ fun i _ => (continuousWithinAt_pi.1 h i).const_mul _
    have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => τ ⬝ᵥ H.e t) (τ ⬝ᵥ H.rate t) (Ici t) t :=
      fun t h0 => by
        simp only [dotProduct]
        exact HasDerivWithinAt.fun_sum fun i _ =>
          ((hasDerivWithinAt_pi.1 (H.e_deriv t h0)) i).const_mul _
    have := le_start (f := fun t => τ ⬝ᵥ H.e t - H.work t)
      (f' := fun t => τ ⬝ᵥ H.rate t - H.s t ⬝ᵥ H.rate t)
      (ContinuousOn.sub (fun t h => hdc _ t (H.e_cont t h)) H.work_cont)
      (fun t h0 => (hd t h0).sub (H.work_deriv t h0))
      (fun t h0 => by have := H.flow t h0 τ hτ; linarith) ht
    simp only [H.e_zero, H.work_zero, dotProduct_zero, sub_zero] at this
    linarith
  refine abs_le.2 ⟨?_, key τ h1⟩
  have := key _ h2
  rw [neg_dotProduct] at this
  linarith

/-- **Beyond Koiter's bound the structure never shakes down.** Suppose that no constant field of
self-balanced forces keeps the elastic answers `s i` to the loads `L i` within the strength. Then in
every history that comes back to every load `L i` after any time, the plastic strain changes again
after any time: ratcheting or alternating plasticity, without end. -/
theorem never_settles (H : History A F Y P) {κ : ℝ} (hF : Stores F κ) {κ' : Type*}
    {L : κ' → Load δ ι} {s : κ' → ι → ℝ} [Nonempty κ'] (hs : ∀ i, Elastic A F (L i) (s i))
    (none : ¬∃ ρ : ι → ℝ, A *ᵥ ρ = 0 ∧ ∀ i, s i + ρ ∈ Y)
    (again : ∀ T, ∀ i, ∃ t, T ≤ t ∧ H.load t = L i) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t, T ≤ t ∧ H.e t ≠ H.e T := by
  by_contra hcon
  have hcon : ∀ t, T ≤ t → H.e t = H.e T := fun t ht => by
    by_contra h; exact hcon ⟨t, ht, h⟩
  apply none
  obtain ⟨i₀⟩ := ‹Nonempty κ'›
  obtain ⟨t₀, h₀, hl₀⟩ := again T i₀
  have hE : ∀ i t, H.load t = L i → Elastic A F (H.load t) (s i) := fun i t h => h ▸ hs i
  refine ⟨H.s t₀ - s i₀, H.residual_balanced (hT.trans h₀) (hE i₀ t₀ hl₀), fun i => ?_⟩
  obtain ⟨t, h, hl⟩ := again T i
  have h1 := H.residual_change hF (hT.trans h₀) (hT.trans h) (hE i₀ t₀ hl₀) (hE i t hl)
  rw [hcon t h, hcon t₀ h₀, sub_self, dotProduct_zero, mul_zero] at h1
  have h2 : H.s t - s i - (H.s t₀ - s i₀) = 0 :=
    dotProduct_self_eq_zero.1 (le_antisymm h1 (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  have e : s i + (H.s t₀ - s i₀) = H.s t := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← h2]; abel
  rw [e]
  exact H.yield t (hT.trans h)

end History

/-- **Koiter's kinematic bound.** Take plastic strains `e i` at the corners, each with a bound `D i`
of the work that forces within the strength do on it, such that their sum fits a displacement `v` of
the nodes. If the elastic forces of the load factor `γ` do more work on them than `∑ D i`, no
constant field of self-balanced forces keeps `γ s i + ρ` within the strength at every corner. -/
theorem not_melan_of_mechanism {A : Matrix δ ι ℝ} {Y : Set (ι → ℝ)} {κ' : Type*} [Fintype κ']
    {s e : κ' → ι → ℝ} {D : κ' → ℝ} (hD : ∀ i, ∀ τ ∈ Y, τ ⬝ᵥ e i ≤ D i) {v : δ → ℝ}
    (hv : ∑ i, e i = v ᵥ* A) {γ : ℝ} (hγ : ∑ i, D i < γ * ∑ i, s i ⬝ᵥ e i) :
    ¬∃ ρ : ι → ℝ, A *ᵥ ρ = 0 ∧ ∀ i, γ • s i + ρ ∈ Y := by
  rintro ⟨ρ, hρ, hy⟩
  have h1 : ∑ i, (γ • s i + ρ) ⬝ᵥ e i ≤ ∑ i, D i := Finset.sum_le_sum fun i _ => hD i _ (hy i)
  have h2 : ∑ i, ρ ⬝ᵥ e i = 0 := by rw [← dotProduct_sum, hv, dot_fits hρ]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Finset.sum_add_distrib, h2, add_zero,
    ← Finset.mul_sum] at h1
  linarith

end Shakedown

end Englib
