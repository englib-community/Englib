/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetTime.Defs
public import Englib.Core.FiniteElement.Tet
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Heat over time on tetrahedra: a proved bound on the error at every time

A solver computes a temperature that changes with time, for the model

`m ∂u/∂t − div (a ∇u) + c u = f`

on a solid cut into tetrahedra, with the same faces as in `Englib.Core.FiniteElement.Tet` (fixed
values, inflows, insulated faces, exchange with the air). It gives the values at the times
`0 = t₀ < t₁ < … < t_N`; between two of them `u_h` is on a straight line. How far is `u_h` from the
true solution `u`?

The method: in each step, a flux `σ` (also on a straight line in time) balances the load less the
heat stored, `m ∂u_h/∂t`. At each time this is a problem without time, and the theorem of
`Englib.Core.FiniteElement.Tet` applies to it. What is missing in its weak form is the rate of
change of the error, so that

`d/dt Σ ∫ m (u − u_h)² ≤ η²(t)`,

where `η²(t)` is the static bound. It is a polynomial of degree 2 in time during a step, so its
integral is computed exactly. Then at **every** time `t` of step `i`, not only at the listed times,

`Σ ∫ m (u − u_h)² ≤ (the same at time 0) + Σ (integrals of η² over the steps up to i)`.

The true state at time 0 may jump: a part at 20 °C whose face is held at 100 °C from time 0 on. Then
`u_h` differs from it at time 0, and that difference counts in the bound.

What "the true solution" means here (`Evo.Sol`): at each time it is of the kind of
`HyperTet.Pre`; it is continuous in time and space together for `t > 0`; inside each step it has a
rate of change, continuous in time and space; it satisfies the model in the weak sense; and at time
0 it starts from the given state, in the mean square.

What is not checked: that the tetrahedra fill the intended solid once; that the model fits a real
problem. The bound adds up over the steps and never shrinks, so for long times it is wide. This says
nothing about a real device or its safety.

## Main definitions

* `HyperTet.Evo`: the data; `Evo.stepOk`, `Evo.baseOk`: the exact checks.
* `HyperTet.Evo.Sol`: a true solution over time.
* `HyperTet.Evo.Sol.err`: `Σ ∫ m (u − u_h)²` at a time of a step.

## Main statements

* `HyperTet.Evo.Sol.err_le`: **at every time of step `i`, the error is at most the bound of that
  step**.
* `HyperTet.Evo.Sol.quant_within`: a weighted average of `u` stays in a range during a step.

## Summary

- Contents: error bounds for heat over time on meshes of tetrahedra
- Results: **at every time, the error of a computed temperature is at most a number the checker
  computes exactly**, and an average temperature stays in a proved range
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Englib

open DivTet PolyTet

namespace HyperTet

/-! ### Integrals that depend on time -/

section Param

variable {K : Set P3} {F F' : ℝ → P3 → ℝ}

/-- The integral over a compact set of a function continuous in time and space is continuous in
time. -/
lemma param_cont (hK : IsCompact K) {a b : ℝ}
    (hF : ContinuousOn (fun z : ℝ × P3 => F z.1 z.2) (Icc a b ×ˢ K)) :
    ContinuousOn (fun t => ∫ w in K, F t w) (Icc a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF
  have hm := hK.isClosed.measurableSet
  refine continuousOn_of_dominated (bound := fun _ => C) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · have : ContinuousOn (F t) K := hF.comp (f := fun w => (t, w))
      (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨ht, hw⟩
    exact this.aestronglyMeasurable hm
  · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun w hw => hC (t, w) ⟨ht, hw⟩)
  · exact (continuousOn_const (c := C)).integrableOn_compact hK
  · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun w hw =>
      hF.comp (f := fun t => (t, w)) (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, hw⟩)

/-- The derivative in time of an integral over a compact set. -/
lemma param_deriv (hK : IsCompact K) {a b : ℝ}
    (hF : ContinuousOn (fun z : ℝ × P3 => F z.1 z.2) (Ioo a b ×ˢ K))
    (hF' : ContinuousOn (fun z : ℝ × P3 => F' z.1 z.2) (Ioo a b ×ˢ K))
    (hd : ∀ t ∈ Ioo a b, ∀ w ∈ K, HasDerivAt (fun r => F r w) (F' t w) t) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun t => ∫ w in K, F t w) (∫ w in K, F' t w) t := by
  obtain ⟨p, q, hpq, hsub⟩ : ∃ p q, t ∈ Ioo p q ∧ Icc p q ⊆ Ioo a b := by
    refine ⟨(a + t) / 2, (t + b) / 2, ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩ <;>
      first | linarith [ht.1, ht.2] | linarith [ht.1, ht.2, hx.1, hx.2]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hF'.mono (prod_mono hsub subset_rfl))
  have hm := hK.isClosed.measurableSet
  have cF : ∀ r ∈ Ioo a b, ContinuousOn (F r) K := fun r hr => hF.comp (f := fun w => (r, w))
    (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hr, hw⟩
  have cF' : ContinuousOn (F' t) K := hF'.comp (f := fun w => (t, w))
    (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨ht, hw⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (Ioo_mem_nhds hpq.1 hpq.2) ?_ ((cF t ht).integrableOn_compact hK)
    (cF'.aestronglyMeasurable hm) ?_ ?_ ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (cF r hr).aestronglyMeasurable hm
  · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun w hw r hr =>
      hC (r, w) ⟨Ioo_subset_Icc_self hr, hw⟩)
  · exact (continuousOn_const (c := C)).integrableOn_compact hK
  · exact (ae_restrict_iff' hm).2 (Eventually.of_forall fun w hw r hr =>
      hd r (hsub (Ioo_subset_Icc_self hr)) w hw)

/-- A continuous function that is at most 0 at the rational points of an open interval is at most 0
on all of it. -/
lemma le_zero_of_rat {a b : ℝ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo a b))
    (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo a b → G q ≤ 0) : ∀ t ∈ Ioo a b, G t ≤ 0 := by
  intro t ht
  by_contra hn
  have ho := hG.isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))
  obtain ⟨q, hq⟩ := Rat.denseRange_cast (𝕜 := ℝ).exists_mem_open ho ⟨t, ht, not_le.1 hn⟩
  exact absurd (h q hq.1) (not_le.2 hq.2)

end Param

namespace Evo

variable (E : Evo)

lemma ev_lerp (θ : ℚ) (p q : Poly) (w : P3) :
    Poly3.ev (lerp θ p q) w = (1 - θ) * Poly3.ev p w + θ * Poly3.ev q w := by
  unfold lerp
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · simp [Poly3.ev_add, Poly3.ev_smul]

/-! ### A step at a given position is a model without time -/

/-- A solution at one time, seen as a function for the model of a step at position `θ`. -/
def pre (P : Pre E.M) (i : ℕ) (θ : ℚ) : Pre (E.at_ i θ) :=
  { u := P.u, u' := P.u', cont := P.cont, diff := P.diff, int := P.int, sq := P.sq,
    fixed := P.fixed }

lemma ev_der_lerp (θ : ℚ) (p q : Poly) (j : Fin 3) (w : P3) : Poly3.ev (der j (lerp θ p q)) w =
    (1 - θ) * Poly3.ev (der j p) w + θ * Poly3.ev (der j q) w := by
  have h1 : HasFDerivAt (Poly3.ev (lerp θ p q))
      ((1 - θ : ℝ) • dP p w + (θ : ℝ) • dP q w) w := by
    have h := ((Poly3.hasFDerivAt_ev p w).const_mul (1 - θ : ℝ)).add
      ((Poly3.hasFDerivAt_ev q w).const_mul (θ : ℝ))
    have e : Poly3.ev (lerp θ p q) =
        (fun z => (1 - θ : ℝ) * Poly3.ev p z) + fun z => (θ : ℝ) * Poly3.ev q z := by
      funext z; exact ev_lerp θ p q z
    rw [e]; exact h
  have h2 : dP (lerp θ p q) w = _ := (Poly3.hasFDerivAt_ev (lerp θ p q) w).unique h1
  rw [← Mesh.dP_der, h2]
  simp only [add_apply, smul_apply, Mesh.dP_der, smul_eq_mul]

lemma ev_der_sub3 (p q : Poly) (j : Fin 3) (w : P3) : Poly3.ev (der j (Mesh.sub3 p q)) w =
    Poly3.ev (der j p) w - Poly3.ev (der j q) w := by
  have h1 : HasFDerivAt (Poly3.ev (Mesh.sub3 p q)) (dP p w - dP q w) w := by
    have e : Poly3.ev (Mesh.sub3 p q) = Poly3.ev p - Poly3.ev q := by
      funext z; exact Mesh.ev_sub3 p q z
    rw [e]; exact (Poly3.hasFDerivAt_ev p w).sub (Poly3.hasFDerivAt_ev q w)
  have h2 : dP (Mesh.sub3 p q) w = _ := (Poly3.hasFDerivAt_ev (Mesh.sub3 p q) w).unique h1
  rw [← Mesh.dP_der, h2]
  simp only [sub_apply, Mesh.dP_der]

section At

variable (i : ℕ) (θ : ℚ) (k : ℕ)

lemma ev_uh (w : P3) : Poly3.ev ((E.at_ i θ).uh k) w =
    (1 - θ) * Poly3.ev (E.U i k) w + θ * Poly3.ev (E.U (i + 1) k) w := ev_lerp _ _ _ _

lemma uh_lin (w : P3) : Poly3.ev ((E.at_ i θ).uh k) w =
    (1 - θ) * Poly3.ev ((E.at_ i 0).uh k) w + θ * Poly3.ev ((E.at_ i 1).uh k) w := by
  simp only [ev_uh]; push_cast; ring

lemma r_lin (j : Fin 3) (w : P3) : Poly3.ev ((E.at_ i θ).r k j) w =
    (1 - θ) * Poly3.ev ((E.at_ i 0).r k j) w + θ * Poly3.ev ((E.at_ i 1).r k j) w := by
  simp only [Mesh.ev_r, at_, field, ev_lerp]; push_cast; ring

lemma dr_lin (j : Fin 3) (w : P3) : Poly3.ev (der j ((E.at_ i θ).r k j)) w =
    (1 - θ) * Poly3.ev (der j ((E.at_ i 0).r k j)) w +
      θ * Poly3.ev (der j ((E.at_ i 1).r k j)) w := by
  simp only [Mesh.r, ev_der_sub3, at_, field, ev_der_lerp]; push_cast; ring

lemma t_lin (j : Fin 3) (w : P3) : Poly3.ev ((E.at_ i θ).t k j) w =
    (1 - θ) * Poly3.ev ((E.at_ i 0).t k j) w + θ * Poly3.ev ((E.at_ i 1).t k j) w := by
  simp only [Mesh.t, Mesh.ev_sub3, Poly3.ev_smul, at_, field, ev_lerp, ev_der_lerp]; push_cast; ring

lemma f_lin (w : P3) : Poly3.ev ((E.at_ i θ).f k) w =
    (1 - θ) * Poly3.ev ((E.at_ i 0).f k) w + θ * Poly3.ev ((E.at_ i 1).f k) w := by
  simp only [at_, Poly3.ev_add, ev_lerp]; push_cast; ring

lemma fmiss_lin (j : ℕ) (w : P3) : (E.at_ i θ).fmiss k j w =
    (1 - θ) * (E.at_ i 0).fmiss k j w + θ * (E.at_ i 1).fmiss k j w := by
  simp only [Mesh.fmiss, dot, E.r_lin i θ, E.uh_lin i θ]
  simp only [at_, Mesh.fP, Mesh.fQ, Mesh.fR]
  push_cast; ring

variable {i k}

/-- **If the checks hold at both ends of a step, they hold at each position in it.** -/
lemma facts_at (h0 : (E.at_ i 0).Facts) (h1 : (E.at_ i 1).Facts) : (E.at_ i θ).Facts := by
  intro k hk
  have F0 := h0 hk
  have F1 := h1 hk
  refine ⟨F0.J_pos, F0.a_pos, F0.c_nonneg, fun w => ?_, fun j hj => ?_⟩
  · have b0 := F0.bal w
    have b1 := F1.bal w
    simp only [Fin.sum_univ_three] at b0 b1 ⊢
    rw [E.f_lin i θ, E.uh_lin i θ, E.dr_lin i θ, E.dr_lin i θ, E.dr_lin i θ]
    change _ - (E.M.c k : ℝ) * _ = 0 at b0 b1 ⊢
    linear_combination (1 - θ : ℝ) * b0 + (θ : ℝ) * b1
  · have G0 := F0.face j hj
    have G1 := F1.face j hj
    refine ⟨G0.kind_le, G0.nbr_lt, G0.nbr_nbr, G0.nbr_kind, G0.nbr_turned, fun hk v => ?_,
      fun hk v => ?_, fun hk v => ?_, fun hk v => ?_, G0.h_pos⟩
    · have a0 := G0.nbr_uh hk v
      have a1 := G1.nbr_uh hk v
      rw [E.uh_lin i θ, E.uh_lin i θ]
      exact congrArg₂ (fun x y : ℝ => (1 - θ) * x + θ * y) a0 a1
    · have a0 := G0.nbr_flux hk v
      have a1 := G1.nbr_flux hk v
      simp only [dot, Mesh.ev_sub3] at a0 a1 ⊢
      simp only [E.r_lin i θ]
      have := congrArg₂ (fun x y : ℝ => (1 - θ) * x + θ * y) a0 a1
      simp only [mul_zero, add_zero] at this
      rw [← this]
      simp only [at_, Mesh.fP, Mesh.fQ, Mesh.fR, Mesh.on]
      ring
    · have a0 := G0.ins hk v
      have a1 := G1.ins hk v
      simp only [dot] at a0 a1 ⊢
      simp only [E.r_lin i θ]
      have := congrArg₂ (fun x y : ℝ => (1 - θ) * x + θ * y) a0 a1
      simp only [at_, Mesh.fP, Mesh.fQ, Mesh.fR, Mesh.on] at this ⊢
      push_cast at this ⊢
      linear_combination this
    · have a0 := G0.fix hk v
      have a1 := G1.fix hk v
      rw [E.uh_lin i θ]
      have := congrArg₂ (fun x y : ℝ => (1 - θ) * x + θ * y) a0 a1
      refine Eq.trans this ?_
      change (1 - θ : ℝ) * Poly3.ev (E.M.g k j) (E.M.on k j v) +
        θ * Poly3.ev (E.M.g k j) (E.M.on k j v) = Poly3.ev (E.M.g k j) (E.M.on k j v)
      ring

/-- The polynomial of degree 2 with values `A`, `B`, `C` at 0, 1/2 and 1. -/
def quad (A B C x : ℝ) : ℝ :=
  (1 - x) * (1 - 2 * x) * A + 4 * x * (1 - x) * B + x * (2 * x - 1) * C

lemma int_quad {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (x : ℝ) :
    ∫ w, quad (f w) (g w) (h w) x ∂μ = quad (∫ w, f w ∂μ) (∫ w, g w ∂μ) (∫ w, h w ∂μ) x := by
  have i1 := hf.const_mul ((1 - x) * (1 - 2 * x))
  have i2 := hg.const_mul (4 * x * (1 - x))
  have i3 := hh.const_mul (x * (2 * x - 1))
  have i12 := i1.add i2
  simp only [Pi.add_def] at i12
  simp only [quad]
  rw [integral_add i12 i3, integral_add i1 i2]
  simp only [integral_const_mul]

lemma sq_quad (a b x : ℝ) : ((1 - x) * a + x * b) ^ 2 =
    quad (a ^ 2) (((1 - 1 / 2) * a + 1 / 2 * b) ^ 2) (b ^ 2) x := by
  simp only [quad]; ring

/-- **The static bound has degree 2 in the position `θ`**, so its values at the two ends and in the
middle give all of it. -/
lemma eta2_at (h0 : (E.at_ i 0).Facts) (h1 : (E.at_ i 1).Facts) : ((E.at_ i θ).eta2 : ℝ) =
    quad (E.at_ i 0).eta2 (E.at_ i (1 / 2)).eta2 (E.at_ i 1).eta2 θ := by
  have hv : ∀ k < E.M.n, ((E.at_ i θ).volShare k : ℝ) = quad ((E.at_ i 0).volShare k)
      ((E.at_ i (1 / 2)).volShare k) ((E.at_ i 1).volShare k) θ := by
    intro k hk
    rw [Mesh.share_eq _ (E.facts_at θ h0 h1 hk), Mesh.share_eq _ (h0 hk),
      Mesh.share_eq _ (E.facts_at (1 / 2) h0 h1 hk), Mesh.share_eq _ (h1 hk)]
    have ic : ∀ θ : ℚ, Integrable ((E.at_ i θ).missq k) (volume.restrict (E.M.T k)) := fun θ =>
      Mesh.int_cont _ (Mesh.missq_cont (E.at_ i θ) k)
    refine Eq.trans ?_ (int_quad (ic 0) (ic (1 / 2)) (ic 1) θ)
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [Mesh.missq, E.t_lin i θ, E.t_lin i (1 / 2), Fin.sum_univ_three, quad]
    simp only [at_]
    push_cast; ring
  have hf : ∀ k j, j < 4 → ((E.at_ i θ).faceShare k j : ℝ) = quad ((E.at_ i 0).faceShare k j)
      ((E.at_ i (1 / 2)).faceShare k j) ((E.at_ i 1).faceShare k j) θ := by
    intro k j hj
    simp only [Mesh.faceShare_eq]
    change (if E.M.kind k j = 3 then _ else _) = quad (if E.M.kind k j = 3 then _ else _)
      (if E.M.kind k j = 3 then _ else _) (if E.M.kind k j = 3 then _ else _) θ
    split_ifs with h3
    · have ic : ∀ θ : ℚ, Integrable (fun t => (E.at_ i θ).fmiss k j ((E.at_ i θ).on k j t) ^ 2 /
          (2 * ((E.at_ i θ).h k j : ℝ))) (volume.restrict DivTri.T0) := fun θ =>
        ((Mesh.int_on _ hj (((Mesh.fmiss_cont _ k j).pow 2).continuousOn)).div_const _)
      refine Eq.trans ?_ (int_quad (ic 0) (ic (1 / 2)) (ic 1) θ)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [E.fmiss_lin i θ, E.fmiss_lin i (1 / 2), quad]
      simp only [at_, Mesh.on, Mesh.fP, Mesh.fQ, Mesh.fR]
      push_cast; ring
    · simp [quad]
  have hs : ∀ k < E.M.n, ((E.at_ i θ).share k : ℝ) = quad ((E.at_ i 0).share k)
      ((E.at_ i (1 / 2)).share k) ((E.at_ i 1).share k) θ := by
    intro k hk
    simp only [Mesh.share]
    push_cast
    rw [hv k hk, hf k 0 (by omega), hf k 1 (by omega), hf k 2 (by omega), hf k 3 (by omega)]
    simp only [quad]; ring
  simp only [Mesh.eta2]
  push_cast
  change ∑ k ∈ Finset.range E.M.n, _ = quad (∑ k ∈ Finset.range E.M.n, _)
    (∑ k ∈ Finset.range E.M.n, _) (∑ k ∈ Finset.range E.M.n, _) θ
  rw [Finset.sum_congr rfl fun k hk => hs k (Finset.mem_range.1 hk)]
  simp only [quad, Finset.sum_add_distrib, Finset.mul_sum]

lemma eta2_nonneg {M : Mesh} (h : M.Facts) : (0 : ℝ) ≤ M.eta2 := by
  rw [Mesh.eta2]; push_cast
  refine Finset.sum_nonneg fun k hk => ?_
  have F := h (Finset.mem_range.1 hk)
  have hf : ∀ j < 4, (0 : ℝ) ≤ M.faceShare k j := by
    intro j hj
    rw [Mesh.faceShare_eq]
    split_ifs with h3
    · have := (F.face j hj).h_pos h3
      exact integral_nonneg fun t => by positivity
    · exact le_rfl
  rw [Mesh.share]; push_cast
  have := F.a_pos
  have hv : (0 : ℝ) ≤ M.volShare k := by
    rw [M.share_eq F]
    exact integral_nonneg fun w => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith [hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega)]

end At

/-! ### The true solution over time -/

/-- The load on a test function at time `tm i`: the source and the slope load weighted by it, and
the inflow. -/
noncomputable def load (i : ℕ) (v : ℕ → P3 → ℝ) (v' : ℕ → P3 → P3 →L[ℝ] ℝ) : ℝ :=
  (∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, (Poly3.ev (E.f i k) w * v k w +
    ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j))) +
  Mesh.inflowOf { E.M with inflow := E.inflow i } v

/-- Position of time `t` in step `i`: 0 at its start, 1 at its end. -/
noncomputable def pos (i : ℕ) (t : ℝ) : ℝ := (t - E.tm i) / E.dt i

/-- The approximate solution at time `t` of step `i`, on tetrahedron `k`. -/
noncomputable def uh (i : ℕ) (t : ℝ) (k : ℕ) (w : P3) : ℝ :=
  (1 - E.pos i t) * Poly3.ev (E.U i k) w + E.pos i t * Poly3.ev (E.U (i + 1) k) w

/-- A true solution over time.
* `S t` is the solution at time `t`, of the kind of `Pre` (its values for `t ≤ 0` and after the last
  time play no part);
* `cont`: for `t > 0` it is continuous in time and space together, on each closed tetrahedron;
* `deriv`, `cont_ut`: inside each step it has the rate of change `ut`, continuous in time and space
  together on each closed tetrahedron;
* `start`: as `t` goes to 0, it goes to the given state `u0`, in the mean square;
* `weak`: the model holds in the weak sense, for every test function, at each time inside a step. -/
structure Sol where
  /-- The solution at each time. -/
  S : ℝ → Pre E.M
  /-- Its rate of change. -/
  ut : ℝ → P3 → ℝ
  cont : ∀ k < E.M.n, ContinuousOn (fun z : ℝ × P3 => (S z.1).u z.2)
    (Ioc 0 (E.tm E.N : ℝ) ×ˢ E.M.T k)
  deriv : ∀ i < E.N, ∀ t ∈ Ioo (E.tm i : ℝ) (E.tm (i + 1)), ∀ k < E.M.n, ∀ w ∈ E.M.T k,
    HasDerivAt (fun r => (S r).u w) (ut t w) t
  cont_ut : ∀ i < E.N, ∀ k < E.M.n, ContinuousOn (fun z : ℝ × P3 => ut z.1 z.2)
    (Ioo (E.tm i : ℝ) (E.tm (i + 1)) ×ˢ E.M.T k)
  start : ∀ k < E.M.n, Tendsto (fun t => ∫ w in E.M.T k, ((S t).u w - Poly3.ev (E.u0 k) w) ^ 2)
    (𝓝[>] 0) (𝓝 0)
  weak : ∀ i < E.N, ∀ t ∈ Ioo (E.tm i : ℝ) (E.tm (i + 1)), ∀ v v', Adm E.M v v' →
    (∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, (E.m k : ℝ) * ut t w * v k w) +
      ((∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, ((E.M.a k : ℝ) *
        ∑ j, (S t).u' w (DivTet.E j) * v' k w (DivTet.E j) + (E.M.c k : ℝ) * (S t).u w * v k w)) +
          E.M.exch (fun _ => (S t).u) v) =
      (1 - E.pos i t) * E.load i v v' + E.pos i t * E.load (i + 1) v v'

/-! ### What the checks say about time -/

/-- **`tab` changes nothing.** -/
theorem tab_eq (i : ℕ) : E.tab i = E := by
  have e : ∀ f : ℕ → ℕ → Poly × Poly × Poly, (fun x => if x = i then f i else f x) = f := by
    intro f; funext x; split_ifs with h
    · rw [h]
    · rfl
  simp only [tab, Par.tab_eq, e]

namespace Ok

variable {E} (h : E.Ok)
include h

lemma tm_zero : E.tm 0 = 0 := by
  have := h.base
  simp only [baseOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

lemma m_pos {k : ℕ} (hk : k < E.M.n) : (0 : ℝ) < E.m k := by
  have := h.base
  simp only [baseOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
  exact_mod_cast this.2 k hk

lemma tm_lt {i : ℕ} (hi : i < E.N) : (E.tm i : ℝ) < E.tm (i + 1) := by
  have := h.step i hi
  simp only [stepOk, Evo.step, Bool.and_eq_true, decide_eq_true_eq] at this
  exact_mod_cast this.1.1

lemma facts0 {i : ℕ} (hi : i < E.N) : (E.at_ i 0).Facts := by
  have := h.step i hi
  simp only [stepOk, Evo.step, tab_eq, Mesh.tab_eq, Bool.and_eq_true] at this
  exact Mesh.allFacts _ (Mesh.okPar_eq _ ▸ this.1.2)

lemma facts1 {i : ℕ} (hi : i < E.N) : (E.at_ i 1).Facts := by
  have := h.step i hi
  simp only [stepOk, Evo.step, tab_eq, Mesh.tab_eq, Bool.and_eq_true] at this
  exact Mesh.allFacts _ (Mesh.okPar_eq _ ▸ this.2)

lemma tm_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ E.N) : (E.tm i : ℝ) ≤ E.tm j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.tm_lt (by omega)).le

lemma tm_nonneg {i : ℕ} (hi : i ≤ E.N) : (0 : ℝ) ≤ E.tm i := by
  have := h.tm_le (Nat.zero_le i) hi
  rwa [h.tm_zero, Rat.cast_zero] at this

lemma dt_pos {i : ℕ} (hi : i < E.N) : (0 : ℝ) < E.dt i := by
  have := h.tm_lt hi
  rw [dt]; push_cast; linarith

omit h in
lemma pos_start {i : ℕ} : E.pos i (E.tm i) = 0 := by simp [pos]

lemma pos_end {i : ℕ} (hi : i < E.N) : E.pos i (E.tm (i + 1)) = 1 := by
  have := h.dt_pos hi
  rw [pos, div_eq_one_iff_eq this.ne', dt]; push_cast; ring

lemma pos_mem {i : ℕ} (hi : i < E.N) {t : ℝ} (ht : t ∈ Icc (E.tm i : ℝ) (E.tm (i + 1))) :
    E.pos i t ∈ Icc (0 : ℝ) 1 := by
  have := h.dt_pos hi
  refine ⟨div_nonneg (by linarith [ht.1]) this.le, (div_le_one this).2 ?_⟩
  rw [dt]; push_cast; linarith [ht.2]

end Ok

lemma pos_cont (i : ℕ) : Continuous (E.pos i) := by unfold pos; fun_prop

lemma pos_deriv (i : ℕ) (t : ℝ) : HasDerivAt (E.pos i) (1 / E.dt i) t :=
  ((hasDerivAt_id t).sub_const _).div_const _

lemma uh_cont (i k : ℕ) : Continuous fun z : ℝ × P3 => E.uh i z.1 k z.2 := by
  have h1 := Poly3.continuous_ev (E.U i k)
  have h2 := Poly3.continuous_ev (E.U (i + 1) k)
  have h3 := E.pos_cont i
  unfold uh
  fun_prop

lemma ev_rate (i k : ℕ) (w : P3) : Poly3.ev (E.rate i k) w =
    1 / E.dt i * (Poly3.ev (E.U (i + 1) k) w - Poly3.ev (E.U i k) w) := by
  rw [rate, Poly3.ev_smul, Mesh.ev_sub3]; push_cast; ring

lemma uh_deriv (i k : ℕ) (w : P3) (t : ℝ) :
    HasDerivAt (fun r => E.uh i r k w) (Poly3.ev (E.rate i k) w) t := by
  have h := E.pos_deriv i t
  have := ((h.const_sub 1).mul_const (Poly3.ev (E.U i k) w)).add
    (h.mul_const (Poly3.ev (E.U (i + 1) k) w))
  rw [ev_rate]
  refine this.congr_deriv ?_
  ring

/-! ### The error over time -/

namespace Sol

variable {E} (S : Sol E)

/-- **The error at time `t` of step `i`**, in stored heat: `Σ ∫ m (u − u_h)²`. -/
noncomputable def err (i : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range E.M.n, (E.m k : ℝ) * ∫ w in E.M.T k, ((S.S t).u w - E.uh i t k w) ^ 2

/-- The rate of change of `err`. -/
noncomputable def derr (i : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range E.M.n, (E.m k : ℝ) * ∫ w in E.M.T k,
    2 * ((S.S t).u w - E.uh i t k w) * (S.ut t w - Poly3.ev (E.rate i k) w)

variable (h : E.Ok)
include h

lemma Ioo_sub {i : ℕ} (hi : i < E.N) :
    Ioo (E.tm i : ℝ) (E.tm (i + 1)) ⊆ Ioc (0 : ℝ) (E.tm E.N) := fun _ ht =>
  ⟨(h.tm_nonneg hi.le).trans_lt ht.1, ht.2.le.trans (h.tm_le hi le_rfl)⟩

lemma e_cont {i k : ℕ} (hk : k < E.M.n) : ContinuousOn
    (fun z : ℝ × P3 => (S.S z.1).u z.2 - E.uh i z.1 k z.2)
      (Ioc (0 : ℝ) (E.tm E.N) ×ˢ E.M.T k) := by
  have := h
  exact (S.cont k hk).sub (E.uh_cont i k).continuousOn

lemma de_cont {i k : ℕ} (hi : i < E.N) (hk : k < E.M.n) : ContinuousOn
    (fun z : ℝ × P3 => 2 * ((S.S z.1).u z.2 - E.uh i z.1 k z.2) *
      (S.ut z.1 z.2 - Poly3.ev (E.rate i k) z.2)) (Ioo (E.tm i : ℝ) (E.tm (i + 1)) ×ˢ E.M.T k) :=
  (continuousOn_const.mul ((S.e_cont h hk).mono (prod_mono (Ioo_sub h hi) subset_rfl))).mul
    ((S.cont_ut i hi k hk).sub ((Poly3.continuous_ev _).comp continuous_snd).continuousOn)

lemma err_deriv {i : ℕ} (hi : i < E.N) {t : ℝ} (ht : t ∈ Ioo (E.tm i : ℝ) (E.tm (i + 1))) :
    HasDerivAt (S.err i) (S.derr i t) t := by
  have : ∀ k ∈ Finset.range E.M.n, HasDerivAt
      (fun t => (E.m k : ℝ) * ∫ w in E.M.T k, ((S.S t).u w - E.uh i t k w) ^ 2)
      ((E.m k : ℝ) * ∫ w in E.M.T k,
        2 * ((S.S t).u w - E.uh i t k w) * (S.ut t w - Poly3.ev (E.rate i k) w)) t := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    refine (param_deriv (F := fun t w => ((S.S t).u w - E.uh i t k w) ^ 2)
      (F' := fun t w => 2 * ((S.S t).u w - E.uh i t k w) * (S.ut t w - Poly3.ev (E.rate i k) w))
      (E.M.T_compact k) ?_ (S.de_cont h hi hk) ?_ ht).const_mul _
    · exact ((S.e_cont h hk).mono (prod_mono (Ioo_sub h hi) subset_rfl)).pow 2
    · intro t ht w hw
      have := ((S.deriv i hi t ht k hk w hw).sub (E.uh_deriv i k w t)).pow 2
      refine this.congr_deriv ?_
      simp
  have hs := HasDerivAt.fun_sum this
  exact hs

lemma derr_cont {i : ℕ} (hi : i < E.N) :
    ContinuousOn (S.derr i) (Ioo (E.tm i : ℝ) (E.tm (i + 1))) := by
  refine continuousOn_finsetSum _ fun k hk => continuousOn_const.mul fun t ht => ?_
  have hk := Finset.mem_range.1 hk
  obtain ⟨p, q, hpq, hsub⟩ : ∃ p q, t ∈ Ioo p q ∧
      Icc p q ⊆ Ioo (E.tm i : ℝ) (E.tm (i + 1)) := by
    refine ⟨(E.tm i + t) / 2, (t + E.tm (i + 1)) / 2, ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩ <;>
      first | linarith [ht.1, ht.2] | linarith [ht.1, ht.2, hx.1, hx.2]
  have := param_cont (F := fun t w => 2 * ((S.S t).u w - E.uh i t k w) *
    (S.ut t w - Poly3.ev (E.rate i k) w)) (E.M.T_compact k)
      ((S.de_cont h hi hk).mono (prod_mono hsub subset_rfl))
  exact (this.continuousAt (Icc_mem_nhds hpq.1 hpq.2)).continuousWithinAt

lemma err_cont {i : ℕ} {s t : ℝ} (hs : 0 < s) (ht : t ≤ E.tm E.N) :
    ContinuousOn (S.err i) (Icc s t) := by
  refine continuousOn_finsetSum _ fun k hk => continuousOn_const.mul ?_
  exact param_cont (F := fun t w => ((S.S t).u w - E.uh i t k w) ^ 2) (E.M.T_compact k)
    (((S.e_cont h (Finset.mem_range.1 hk)).pow 2).mono
      (prod_mono (fun x hx => ⟨hs.trans_le hx.1, hx.2.trans ht⟩) subset_rfl))

/-- The load at a position of a step, less the heat stored, is the load of the static model. -/
lemma load_at {i : ℕ} (θ : ℚ) {v : ℕ → P3 → ℝ} {v' : ℕ → P3 → P3 →L[ℝ] ℝ}
    (H : Adm E.M v v') :
    (∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, (Poly3.ev ((E.at_ i θ).f k) w * v k w +
      ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j))) + (E.at_ i θ).inflowOf v =
    (1 - θ) * E.load i v v' + θ * E.load (i + 1) v v' -
      ∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, (E.m k : ℝ) * Poly3.ev (E.rate i k) w * v k w := by
  have := h
  have hin : (E.at_ i θ).inflowOf v = (1 - θ) * Mesh.inflowOf { E.M with inflow := E.inflow i } v +
      θ * Mesh.inflowOf { E.M with inflow := E.inflow (i + 1) } v := by
    simp only [Mesh.inflowOf, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hc : E.M.kind x.1 x.2 = 1 ∨ E.M.kind x.1 x.2 = 3
    · simp only [at_, hc, ite_true, Mesh.on, Mesh.fP, Mesh.fQ, Mesh.fR, integral_const_mul]
      push_cast; ring
    · simp only [at_, hc, ite_false]; ring
  have hvol : ∀ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, (Poly3.ev ((E.at_ i θ).f k) w * v k w +
      ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j)) =
      (1 - θ) * (∫ w in E.M.T k, (Poly3.ev (E.f i k) w * v k w +
        ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j))) +
      θ * (∫ w in E.M.T k, (Poly3.ev (E.f (i + 1) k) w * v k w +
        ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j))) -
      ∫ w in E.M.T k, (E.m k : ℝ) * Poly3.ev (E.rate i k) w * v k w := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have il : IntegrableOn (fun w => ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j))
        (E.M.T k) := E.M.int_sum fun j => by
      simpa only [mul_comm] using E.M.int_mul (H.int k hk j) (E.M.l k j)
    have ip : ∀ p : Poly, IntegrableOn (fun w => Poly3.ev p w * v k w) (E.M.T k) := fun p =>
      E.M.int_cont ((Poly3.continuous_ev p).continuousOn.mul (H.cont k hk))
    have i1 : IntegrableOn (fun w => (1 - θ : ℝ) * (Poly3.ev (E.f i k) w * v k w +
        ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j))) (E.M.T k) :=
      ((ip _).add il).const_mul _
    have i2 : IntegrableOn (fun w => (θ : ℝ) * (Poly3.ev (E.f (i + 1) k) w * v k w +
        ∑ j, Poly3.ev (E.M.l k j) w * v' k w (DivTet.E j))) (E.M.T k) :=
      ((ip _).add il).const_mul _
    have i3 : IntegrableOn (fun w => (E.m k : ℝ) * Poly3.ev (E.rate i k) w * v k w)
        (E.M.T k) := by
      simp only [mul_assoc]; exact (ip (E.rate i k)).const_mul (E.m k : ℝ)
    have i12 := i1.add i2
    simp only [Pi.add_def] at i12
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i12 i3]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [at_, Poly3.ev_add, Poly3.ev_smul, ev_lerp]
    push_cast; ring
  rw [hin, Finset.sum_congr rfl hvol, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, load, load]
  ring

/-- **The error grows at most as fast as the static bound**, at the rational times of a step. -/
lemma derr_le_rat {i : ℕ} (hi : i < E.N) {q : ℚ}
    (hq : (q : ℝ) ∈ Ioo (E.tm i : ℝ) (E.tm (i + 1))) :
    S.derr i q ≤ quad (E.at_ i 0).eta2 (E.at_ i (1 / 2)).eta2 (E.at_ i 1).eta2 (E.pos i q) := by
  set θ : ℚ := (q - E.tm i) / E.dt i with hθ
  have eθ : E.pos i q = (θ : ℝ) := by rw [pos, hθ]; push_cast; rfl
  have hF := E.facts_at θ (h.facts0 hi) (h.facts1 hi)
  have hm : (E.at_ i θ).n = E.M.n := rfl
  rw [eθ, ← E.eta2_at θ (h.facts0 hi) (h.facts1 hi)]
  set P := E.pre (S.S q) i θ with hP
  have hA := P.adm_e hF
  have ee : ∀ k w, P.e k w = (S.S q).u w - E.uh i q k w := by
    intro k w
    simp only [Pre.e, uh, eθ, E.ev_uh]; rfl
  have H : Adm E.M (fun k => P.e k) (fun k w => P.u' w - dP ((E.at_ i θ).uh k) w) :=
    ⟨hA.cont, hA.diff, hA.int, hA.sq, hA.shared, hA.fixed⟩
  have hw := S.weak i hi q hq _ _ H
  have hl := load_at h (i := i) θ H
  have hf := hA.form_le P hF
  have w1 : ∀ k w j, (P.u' w - dP ((E.at_ i θ).uh k) w) (DivTet.E j) = P.ed k j w := by
    intro k w j; simp only [sub_apply, Mesh.dP_der, Pre.ed]
  have hen : 0 ≤ Adm.energy (E.at_ i θ) (fun k => P.e k)
      (fun k w => P.u' w - dP ((E.at_ i θ).uh k) w) := by
    refine add_nonneg (Finset.sum_nonneg fun k hk => integral_nonneg fun w => ?_)
      (Finset.sum_nonneg fun x hx => ?_)
    · have F := hF (Finset.mem_range.1 hk)
      exact add_nonneg (mul_nonneg F.a_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg F.c_nonneg (sq_nonneg _))
    · obtain ⟨hk, hj⟩ : x.1 < (E.at_ i θ).n ∧ x.2 < 4 := by simpa using hx
      split_ifs with h3
      · have := ((hF hk).face x.2 hj).h_pos h3
        exact integral_nonneg fun t => mul_nonneg (by positivity) (mul_self_nonneg _)
      · exact le_rfl
  -- The form of the error with itself is its energy.
  have hs : (∑ k ∈ Finset.range (E.at_ i θ).n, ∫ w in (E.at_ i θ).T k, Adm.form P (fun k => P.e k)
      (fun k w => P.u' w - dP ((E.at_ i θ).uh k) w) k w) + (E.at_ i θ).exch P.e (fun k => P.e k) =
      Adm.energy (E.at_ i θ) (fun k => P.e k) (fun k w => P.u' w - dP ((E.at_ i θ).uh k) w) := by
    simp only [Adm.form, Adm.energy, w1, ← sq]
  -- What is missing in the weak form is the rate of change of the error.
  have hd : P.defect (fun k => P.e k) (fun k w => P.u' w - dP ((E.at_ i θ).uh k) w) =
      -(S.derr i q) / 2 := by
    have hsplit : S.derr i q / 2 =
        (∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, (E.m k : ℝ) * S.ut q w * P.e k w) -
        ∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k,
          (E.m k : ℝ) * Poly3.ev (E.rate i k) w * P.e k w := by
      rw [derr, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      have cu : ContinuousOn (S.ut q) (E.M.T k) := (S.cont_ut i hi k hk).comp
        (f := fun w => ((q : ℝ), w)) (continuous_const.prodMk continuous_id).continuousOn
          fun w hw => ⟨hq, hw⟩
      have ce := H.cont k hk
      have cr := (Poly3.continuous_ev (E.rate i k)).continuousOn (s := E.M.T k)
      have i1 : IntegrableOn (fun w => (E.m k : ℝ) * S.ut q w * P.e k w) (E.M.T k) :=
        E.M.int_cont ((continuousOn_const.mul cu).mul ce)
      have i2 : IntegrableOn (fun w => (E.m k : ℝ) * Poly3.ev (E.rate i k) w * P.e k w)
        (E.M.T k) := E.M.int_cont ((continuousOn_const.mul cr).mul ce)
      rw [← integral_sub i1 i2, ← integral_const_mul, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [ee]; ring
    rw [eθ] at hw
    have : P.defect (fun k => P.e k) (fun k w => P.u' w - dP ((E.at_ i θ).uh k) w) =
      ((∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, ((E.M.a k : ℝ) *
        ∑ j, (S.S q).u' w (DivTet.E j) * (P.u' w - dP ((E.at_ i θ).uh k) w) (DivTet.E j) +
          (E.M.c k : ℝ) * (S.S q).u w * P.e k w)) +
          E.M.exch (fun _ => (S.S q).u) (fun k => P.e k)) -
      ((∑ k ∈ Finset.range E.M.n, ∫ w in E.M.T k, (Poly3.ev ((E.at_ i θ).f k) w * P.e k w +
        ∑ j, Poly3.ev (E.M.l k j) w * (P.u' w - dP ((E.at_ i θ).uh k) w) (DivTet.E j))) +
          (E.at_ i θ).inflowOf (fun k => P.e k)) := rfl
    rw [this, hl]
    linarith
  rw [hs, hd] at hf
  linarith

/-- What step `i` adds to the bound, exactly. -/
noncomputable def _root_.Englib.HyperTet.Evo.stepEx (E : Evo) (i : ℕ) : ℝ :=
  (E.dt i : ℝ) / 6 * ((E.at_ i 0).eta2 + 4 * (E.at_ i (1 / 2)).eta2 + (E.at_ i 1).eta2)

omit h S in
lemma _root_.Englib.HyperTet.Evo.Ok.stepEx_le (h : E.Ok) {i : ℕ} (hi : i < E.N) :
    E.stepEx i ≤ E.stepUp i := by
  have hd := h.dt_pos hi
  have a : ((E.at_ i 0).eta2 : ℝ) ≤ (E.at_ i 0).eta2Par := by
    exact_mod_cast Mesh.eta2_le_eta2Par _
  have b : ((E.at_ i (1 / 2)).eta2 : ℝ) ≤ (E.at_ i (1 / 2)).eta2Par := by
    exact_mod_cast Mesh.eta2_le_eta2Par _
  have c : ((E.at_ i 1).eta2 : ℝ) ≤ (E.at_ i 1).eta2Par := by
    exact_mod_cast Mesh.eta2_le_eta2Par _
  simp only [stepEx, stepUp, Evo.step, tab_eq, Mesh.tab_eq]; push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- **During a step, the error grows by at most the integral of the static bound.** -/
lemma err_step {i : ℕ} (hi : i < E.N) {s t : ℝ} (hs : 0 < s) (his : E.tm i ≤ s) (hst : s ≤ t)
    (hti : t ≤ E.tm (i + 1)) : S.err i t ≤ S.err i s + E.stepEx i := by
  have hd := h.dt_pos hi
  set A : ℝ := Rat.cast (E.at_ i 0).eta2 with hA
  set B : ℝ := Rat.cast (E.at_ i (1 / 2)).eta2 with hB
  set C : ℝ := Rat.cast (E.at_ i 1).eta2 with hC
  -- An antiderivative of `quad`.
  set Q : ℝ → ℝ := fun x => A * (x - 3 * x ^ 2 / 2 + 2 * x ^ 3 / 3) +
    B * (2 * x ^ 2 - 4 * x ^ 3 / 3) + C * (2 * x ^ 3 / 3 - x ^ 2 / 2) with hQ
  have dQ : ∀ x, HasDerivAt Q (quad A B C x) x := by
    intro x
    have x1 := hasDerivAt_id x
    have x2 := hasDerivAt_pow 2 x
    have x3 := hasDerivAt_pow 3 x
    have := ((((x1.sub ((x2.const_mul 3).div_const 2)).add
      ((x3.const_mul 2).div_const 3)).const_mul A).add
        (((x2.const_mul 2).sub ((x3.const_mul 4).div_const 3)).const_mul B)).add
          ((((x3.const_mul 2).div_const 3).sub (x2.div_const 2)).const_mul C)
    refine this.congr_deriv ?_
    simp only [quad]; push_cast; ring
  have cq : Continuous (quad A B C) := by unfold quad; fun_prop
  -- `quad` is at least 0 between 0 and 1, and so `Q` grows.
  have q0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ quad A B C x := by
    intro x hx
    have := le_zero_of_rat (G := fun x => -quad A B C x) cq.neg.continuousOn (fun q _ => ?_) x hx
    · linarith
    · have := eta2_nonneg (E.facts_at q (h.facts0 hi) (h.facts1 hi))
      rw [E.eta2_at q (h.facts0 hi) (h.facts1 hi)] at this
      exact neg_nonpos.2 this
  have mQ : MonotoneOn Q (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x _ => (dQ x).continuousAt.continuousWithinAt)
      (fun x _ => (dQ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(dQ x).deriv]; exact q0 x hx
  have hr : ∀ r ∈ Ioo (E.tm i : ℝ) (E.tm (i + 1)), S.derr i r ≤ quad A B C (E.pos i r) := by
    intro r hr
    have := le_zero_of_rat (G := fun r => S.derr i r - quad A B C (E.pos i r))
      ((S.derr_cont h hi).sub (cq.comp (E.pos_cont i)).continuousOn)
      (fun q hq => sub_nonpos.2 (S.derr_le_rat h hi hq)) r hr
    linarith
  have hsub : Ioo s t ⊆ Ioo (E.tm i : ℝ) (E.tm (i + 1)) := Ioo_subset_Ioo his hti
  have dG : ∀ r ∈ Ioo s t, HasDerivAt (fun r => S.err i r - E.dt i * Q (E.pos i r))
      (S.derr i r - quad A B C (E.pos i r)) r := by
    intro r hr
    have h1 := ((dQ (E.pos i r)).comp r (E.pos_deriv i r)).const_mul (E.dt i : ℝ)
    refine ((S.err_deriv h hi (hsub hr)).sub h1).congr_deriv ?_
    field_simp
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun x => (dQ x).continuousAt
  have anti : AntitoneOn (fun r => S.err i r - E.dt i * Q (E.pos i r)) (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t) ?_ ?_ fun r hr' => ?_
    · exact (S.err_cont h hs (hti.trans (h.tm_le hi le_rfl))).sub
        (continuous_const.mul (cQ.comp (E.pos_cont i))).continuousOn
    · rw [interior_Icc]
      exact fun r hr => (dG r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr'
      rw [(dG r hr').deriv]
      linarith [hr r (hsub hr')]
  have key := anti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  simp only at key
  have ps := h.pos_mem hi ⟨his, hst.trans hti⟩
  have pt := h.pos_mem hi ⟨his.trans hst, hti⟩
  have m0 := mQ (left_mem_Icc.2 zero_le_one) ps ps.1
  have m1 := mQ pt (right_mem_Icc.2 zero_le_one) pt.2
  have Q0 : Q 0 = 0 := by simp [hQ]
  have Q1 : Q 1 = (A + 4 * B + C) / 6 := by simp only [hQ]; ring
  rw [Q0] at m0
  rw [Q1] at m1
  have : E.stepEx i = E.dt i * ((A + 4 * B + C) / 6) := by rw [stepEx]; ring
  rw [this]
  nlinarith

omit h S in
lemma _root_.Englib.HyperTet.Evo.Ok.start_eq (h : E.Ok) (h0 : 0 < E.N) :
    (∑ k ∈ Finset.range E.M.n, (E.m k : ℝ) * ∫ w in E.M.T k,
      (Poly3.ev (E.u0 k) w - Poly3.ev (E.U 0 k) w) ^ 2) ≤ E.startUp := by
  have : (∑ k ∈ Finset.range E.M.n, E.startOn k) ≤ E.startUp := by
    simp only [startUp, Par.sum_range]
    exact Finset.sum_le_sum fun _ _ => HyperTri.Mesh.le_upBits _
  have hc : ((∑ k ∈ Finset.range E.M.n, E.startOn k : ℚ) : ℝ) ≤ E.startUp := by
    exact_mod_cast this
  refine le_trans (le_of_eq ?_) hc
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hm := Mesh.mulOn_eq (E.at_ 0 0) (h.facts0 h0 (Finset.mem_range.1 hk))
    (Mesh.sub3 (E.u0 k) (E.U 0 k)) (Mesh.sub3 (E.u0 k) (E.U 0 k))
  change (E.M.mulOn k _ _ : ℝ) = ∫ w in E.M.T k, _ at hm
  rw [startOn]; push_cast
  rw [hm]
  simp only [Mesh.ev_sub3, ← sq]

/-- During the first step, the error is at most the one at time 0 plus what the step adds. -/
lemma err_first (h0 : 0 < E.N) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ E.tm 1) :
    S.err 0 t ≤ E.startUp + E.stepEx 0 := by
  set st : ℝ := ∑ k ∈ Finset.range E.M.n, (E.m k : ℝ) * ∫ w in E.M.T k,
    (Poly3.ev (E.u0 k) w - Poly3.ev (E.U 0 k) w) ^ 2 with hst
  have hstart : st ≤ E.startUp := h.start_eq h0
  have st0 : 0 ≤ st := Finset.sum_nonneg fun k hk =>
    mul_nonneg (h.m_pos (Finset.mem_range.1 hk)).le (integral_nonneg fun _ => sq_nonneg _)
  refine le_trans ?_ (add_le_add_left hstart _)
  -- For each `δ > 0`, the error near time 0 is at most `(1 + δ) st` and something that goes to 0.
  have main : ∀ δ > 0, S.err 0 t ≤ (1 + δ) * st + E.stepEx 0 := by
    intro δ hδ
    set R : ℝ → ℝ := fun s => ∑ k ∈ Finset.range E.M.n, (E.m k : ℝ) * ((1 + δ) *
      (∫ w in E.M.T k, (Poly3.ev (E.u0 k) w - Poly3.ev (E.U 0 k) w) ^ 2) + (1 + 1 / δ) *
        (2 * (∫ w in E.M.T k, ((S.S s).u w - Poly3.ev (E.u0 k) w) ^ 2) +
          2 * E.pos 0 s ^ 2 *
            ∫ w in E.M.T k, (Poly3.ev (E.U 0 k) w - Poly3.ev (E.U 1 k) w) ^ 2)) with hR
    have hlim : Tendsto R (𝓝[>] 0) (𝓝 ((1 + δ) * st)) := by
      have hp : Tendsto (fun s => E.pos 0 s) (𝓝[>] 0) (𝓝 0) := by
        have := (E.pos_cont 0).tendsto 0
        have e : E.pos 0 0 = 0 := by simp [pos, h.tm_zero]
        rw [e] at this
        exact this.mono_left nhdsWithin_le_nhds
      have : Tendsto R (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.range E.M.n, (E.m k : ℝ) * ((1 + δ) *
          (∫ w in E.M.T k, (Poly3.ev (E.u0 k) w - Poly3.ev (E.U 0 k) w) ^ 2) + (1 + 1 / δ) *
            (2 * 0 + 2 * 0 ^ 2 *
              ∫ w in E.M.T k, (Poly3.ev (E.U 0 k) w - Poly3.ev (E.U 1 k) w) ^ 2)))) := by
        refine tendsto_finsetSum _ fun k hk => Tendsto.const_mul _ (Tendsto.const_add _
          (Tendsto.const_mul _ (((S.start k (Finset.mem_range.1 hk)).const_mul 2).add
            (((hp.pow 2).const_mul 2).mul_const _))))
      convert this using 2
      rw [hst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), S.err 0 t ≤ R s + E.stepEx 0 := by
      filter_upwards [Ioc_mem_nhdsGT ht] with s hs
      have z : (E.tm 0 : ℝ) = 0 := by rw [h.tm_zero]; simp
      refine (S.err_step h h0 hs.1 (by rw [z]; exact hs.1.le) hs.2 ht1).trans
        (add_le_add_left (Finset.sum_le_sum fun k hk => ?_) _)
      have hk := Finset.mem_range.1 hk
      refine mul_le_mul_of_nonneg_left ?_ (h.m_pos hk).le
      have c0 := (Poly3.continuous_ev (E.u0 k)).continuousOn (s := E.M.T k)
      have c1 := (Poly3.continuous_ev (E.U 0 k)).continuousOn (s := E.M.T k)
      have c2 := (Poly3.continuous_ev (E.U 1 k)).continuousOn (s := E.M.T k)
      have cu := (S.S s).cont k hk
      have i1 : IntegrableOn (fun w => (1 + δ) *
        (Poly3.ev (E.u0 k) w - Poly3.ev (E.U 0 k) w) ^ 2) (E.M.T k) :=
          E.M.int_cont (continuousOn_const.mul ((c0.sub c1).pow 2))
      have i2 : IntegrableOn (fun w => 2 * ((S.S s).u w - Poly3.ev (E.u0 k) w) ^ 2) (E.M.T k) :=
          E.M.int_cont (continuousOn_const.mul ((cu.sub c0).pow 2))
      have i3 : IntegrableOn (fun w => 2 * E.pos 0 s ^ 2 *
        (Poly3.ev (E.U 0 k) w - Poly3.ev (E.U 1 k) w) ^ 2) (E.M.T k) :=
          E.M.int_cont (continuousOn_const.mul ((c1.sub c2).pow 2))
      have i23 := (i2.add i3).const_mul (1 + 1 / δ)
      simp only [Pi.add_apply] at i23
      rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i2 i3,
        ← integral_const_mul, ← integral_add i1 i23]
      have ie : IntegrableOn (fun w => ((S.S s).u w - E.uh 0 s k w) ^ 2) (E.M.T k) := by
        refine E.M.int_cont ((cu.sub ?_).pow 2)
        exact ((E.uh_cont 0 k).comp (continuous_const.prodMk continuous_id)).continuousOn
      refine setIntegral_mono ie (i1.add i23) fun w => ?_
      simp only [uh]
      set p := E.pos 0 s
      set a := Poly3.ev (E.u0 k) w - Poly3.ev (E.U 0 k) w
      set b := (S.S s).u w - Poly3.ev (E.u0 k) w
      set c := Poly3.ev (E.U 0 k) w - Poly3.ev (E.U 1 k) w
      have e : (S.S s).u w - ((1 - p) * Poly3.ev (E.U 0 k) w + p * Poly3.ev (E.U (0 + 1) k) w) =
          a + (b + p * c) := by simp only [a, b, c, zero_add]; ring
      rw [e]
      have y1 : (b + p * c) ^ 2 ≤ 2 * b ^ 2 + 2 * p ^ 2 * c ^ 2 := by
        nlinarith [sq_nonneg (b - p * c)]
      have y2 : (a + (b + p * c)) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * (b + p * c) ^ 2 := by
        have : (1 + δ) * a ^ 2 + (1 + 1 / δ) * (b + p * c) ^ 2 - (a + (b + p * c)) ^ 2 =
            (δ * a - (b + p * c)) ^ 2 / δ := by field_simp; ring
        have : 0 ≤ (δ * a - (b + p * c)) ^ 2 / δ := by positivity
        linarith
      have : (1 + 1 / δ) * (b + p * c) ^ 2 ≤ (1 + 1 / δ) * (2 * b ^ 2 + 2 * p ^ 2 * c ^ 2) :=
        mul_le_mul_of_nonneg_left y1 (by positivity)
      linarith
    exact ge_of_tendsto (hlim.add_const _) hle
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < st + 1 := by linarith
  have := main (ε / (st + 1)) (div_pos hε hp)
  have e : ε / (st + 1) * st ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    nlinarith
  linarith

lemma err_join {i : ℕ} (hi : i < E.N) :
    S.err (i + 1) (E.tm (i + 1)) = S.err i (E.tm (i + 1)) := by
  simp only [err, uh, h.pos_end hi, Ok.pos_start]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only; ring

/-- **At every time `t > 0` of step `i`, the error `Σ ∫ m (u − u_h)²` is at most the bound `e (i+1)`
of that step**, for numbers `e` that start from the error at time 0 and grow by what each step
adds. -/
theorem err_le {e : ℕ → ℚ} (e0 : E.startUp ≤ e 0) (he : ∀ i < E.N, e i + E.stepUp i ≤ e (i + 1)) :
    ∀ i < E.N, ∀ t ∈ Icc (E.tm i : ℝ) (E.tm (i + 1)), 0 < t → S.err i t ≤ e (i + 1) := by
  have he' : ∀ i < E.N, (e i : ℝ) + E.stepEx i ≤ e (i + 1) := fun i hi => by
    have a := h.stepEx_le hi
    have b : (e i : ℝ) + E.stepUp i ≤ e (i + 1) := by exact_mod_cast he i hi
    linarith
  intro i
  induction i with
  | zero =>
    intro hi t ht h0
    have a := S.err_first h hi h0 (by simpa using ht.2)
    have b : (E.startUp : ℝ) ≤ e 0 := by exact_mod_cast e0
    linarith [he' 0 hi]
  | succ i ih =>
    intro hi t ht h0
    have hi' : i < E.N := by omega
    have p : (0 : ℝ) < E.tm (i + 1) := (h.tm_nonneg hi'.le).trans_lt (h.tm_lt hi')
    have a := ih hi' _ (right_mem_Icc.2 (h.tm_lt hi').le) p
    have b := S.err_step h hi p le_rfl ht.1 ht.2
    rw [S.err_join h hi'] at b
    linarith [he' (i + 1) hi]

/-! ### A weighted average -/

omit h in
/-- The quantity of interest at time `t`: `Σ wₖ ∫ u` over the tetrahedra. -/
noncomputable def quant (w : ℕ → ℚ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range E.M.n, (w k : ℝ) * ∫ z in E.M.T k, (S.S t).u z

omit h S in
lemma _root_.Englib.HyperTet.Evo.Ok.mul_const (h : E.Ok) (h0 : 0 < E.N) {k : ℕ} (hk : k < E.M.n)
    (p : Poly) : (E.M.mulOn k (const 1) p : ℝ) = ∫ z in E.M.T k, Poly3.ev p z := by
  have := Mesh.mulOn_eq (E.at_ 0 0) (h.facts0 h0 hk) (const 1) p
  refine Eq.trans this (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp [const, Poly3.ev, Poly2.ev, Poly.ev]

omit h S in
lemma _root_.Englib.HyperTet.Evo.Ok.quant_eq (h : E.Ok) (h0 : 0 < E.N) (w : ℕ → ℚ) (i : ℕ) :
    (E.quant w i : ℝ) =
      ∑ k ∈ Finset.range E.M.n, (w k : ℝ) * ∫ z in E.M.T k, Poly3.ev (E.U i k) z := by
  rw [Evo.quant, Par.sum_range]; push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← h.mul_const h0 (Finset.mem_range.1 hk)]
  split_ifs with hw <;> simp [hw]

omit h S in
lemma _root_.Englib.HyperTet.Evo.Ok.gain_eq (h : E.Ok) (h0 : 0 < E.N) (w : ℕ → ℚ) :
    (E.gain w : ℝ) =
      ∑ k ∈ Finset.range E.M.n, ∫ _z in E.M.T k, (w k : ℝ) ^ 2 / E.m k := by
  rw [gain, Par.sum_range]; push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have e : ∫ _z in E.M.T k, (w k : ℝ) ^ 2 / E.m k =
      (w k : ℝ) ^ 2 / E.m k * ∫ z in E.M.T k, Poly3.ev (const 1) z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [const, Poly3.ev, Poly2.ev, Poly.ev]
  rw [e, ← h.mul_const h0 (Finset.mem_range.1 hk)]
  split_ifs with hw <;> simp [hw]

/-- The square of the error in the quantity is at most `gain` times the error in stored heat. -/
lemma quant_sq (h0 : 0 < E.N) (w : ℕ → ℚ) (i : ℕ) {t : ℝ} :
    (S.quant w t - ((1 - E.pos i t) * E.quant w i + E.pos i t * E.quant w (i + 1))) ^ 2 ≤
      E.gain w * S.err i t := by
  set X : ℝ := S.quant w t - ((1 - E.pos i t) * E.quant w i + E.pos i t * E.quant w (i + 1))
    with hX
  have cuh : ∀ k, ContinuousOn (E.uh i t k) (E.M.T k) := fun k =>
    ((E.uh_cont i k).comp (continuous_const.prodMk continuous_id)).continuousOn
  have ce : ∀ k < E.M.n, ContinuousOn (fun z => (S.S t).u z - E.uh i t k z) (E.M.T k) :=
    fun k hk => ((S.S t).cont k hk).sub (cuh k)
  have eX : X = ∑ k ∈ Finset.range E.M.n, ∫ z in E.M.T k,
      (w k : ℝ) * ((S.S t).u z - E.uh i t k z) := by
    rw [hX, quant, h.quant_eq h0, h.quant_eq h0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have i1 := E.M.int_cont ((S.S t).cont k (Finset.mem_range.1 hk))
    have i2 := (E.M.int_cont ((Poly3.continuous_ev (E.U i k)).continuousOn)
      (k := k)).const_mul (1 - E.pos i t)
    have i3 := (E.M.int_cont ((Poly3.continuous_ev (E.U (i + 1) k)).continuousOn)
      (k := k)).const_mul (E.pos i t)
    have e : ∫ z in E.M.T k, E.uh i t k z = (1 - E.pos i t) * (∫ z in E.M.T k,
        Poly3.ev (E.U i k) z) + E.pos i t * ∫ z in E.M.T k, Poly3.ev (E.U (i + 1) k) z := by
      simp only [uh]
      rw [integral_add i2 i3, integral_const_mul, integral_const_mul]
    rw [integral_const_mul, integral_sub i1 (E.M.int_cont (cuh k)), e]
    ring
  have hq : ∀ x : ℝ, 0 ≤ (E.gain w : ℝ) * (x * x) + (-2 * X) * x + S.err i t := by
    intro x
    have : (E.gain w : ℝ) * (x * x) + (-2 * X) * x + S.err i t =
        ∑ k ∈ Finset.range E.M.n, ∫ z in E.M.T k,
          ((E.m k : ℝ) * ((S.S t).u z - E.uh i t k z) - x * w k) ^ 2 / E.m k := by
      rw [h.gain_eq h0, eX, err, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      have hm := (h.m_pos hk).ne'
      have i1 : IntegrableOn (fun _ : P3 => (w k : ℝ) ^ 2 / E.m k * (x * x)) (E.M.T k) :=
        E.M.int_cont continuousOn_const
      have i2 : IntegrableOn (fun z => -2 * x * ((w k : ℝ) * ((S.S t).u z - E.uh i t k z)))
        (E.M.T k) := E.M.int_cont (continuousOn_const.mul (continuousOn_const.mul (ce k hk)))
      have i3 : IntegrableOn (fun z => (E.m k : ℝ) * ((S.S t).u z - E.uh i t k z) ^ 2)
        (E.M.T k) := E.M.int_cont (continuousOn_const.mul ((ce k hk).pow 2))
      have i12 := i1.add i2
      simp only [Pi.add_def] at i12
      have e2 : -2 * (∫ z in E.M.T k, (w k : ℝ) * ((S.S t).u z - E.uh i t k z)) * x =
          ∫ z in E.M.T k, -2 * x * ((w k : ℝ) * ((S.S t).u z - E.uh i t k z)) := by
        rw [integral_const_mul (-2 * x)]; ring
      rw [e2, ← integral_mul_const, ← integral_const_mul, ← integral_add i1 i2,
        ← integral_add i12 i3]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      field_simp; ring
    rw [this]
    exact Finset.sum_nonneg fun k hk => integral_nonneg fun z =>
      div_nonneg (sq_nonneg _) (h.m_pos (Finset.mem_range.1 hk)).le
  have := discrim_le_zero hq
  rw [discrim] at this
  linarith

omit h S in
lemma abs_le_of_goal {g b q lo hi : ℚ} (hg : goalOk g b q lo hi = true) {x y : ℝ}
    (hx : x ^ 2 ≤ g * y) (hy : y ≤ b) (g0 : (0 : ℝ) ≤ g) :
    (lo : ℝ) ≤ q ∧ (q : ℝ) ≤ hi ∧ |x| ≤ q - lo ∧ |x| ≤ hi - q := by
  simp only [goalOk, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hg
  have h1 : (lo : ℝ) ≤ q := by exact_mod_cast h1
  have h2 : (q : ℝ) ≤ hi := by exact_mod_cast h2
  have h3 : (g : ℝ) * b ≤ (q - lo) ^ 2 := by exact_mod_cast h3
  have h4 : (g : ℝ) * b ≤ (hi - q) ^ 2 := by exact_mod_cast h4
  have hb := mul_le_mul_of_nonneg_left hy g0
  exact ⟨h1, h2, abs_le_of_sq_le_sq (by linarith) (by linarith),
    abs_le_of_sq_le_sq (by linarith) (by linarith)⟩

lemma gain_nonneg (h0 : 0 < E.N) (w : ℕ → ℚ) : (0 : ℝ) ≤ E.gain w := by
  rw [h.gain_eq h0]
  exact Finset.sum_nonneg fun k hk => integral_nonneg fun z =>
    div_nonneg (sq_nonneg _) (h.m_pos (Finset.mem_range.1 hk)).le

/-- **During step `i`, the quantity stays between `lo` and `hi`**, at every time `t > 0`, when the
check `goalOk` holds at both ends of the step with its bound `b`. -/
theorem quant_within {w : ℕ → ℚ} {i : ℕ} (hi : i < E.N) {b lo hi' : ℚ}
    (g0 : goalOk (E.gain w) b (E.quant w i) lo hi' = true)
    (g1 : goalOk (E.gain w) b (E.quant w (i + 1)) lo hi' = true) {t : ℝ}
    (ht : t ∈ Icc (E.tm i : ℝ) (E.tm (i + 1))) (hb : S.err i t ≤ b) :
    (lo : ℝ) ≤ S.quant w t ∧ S.quant w t ≤ hi' := by
  have h0 : 0 < E.N := by omega
  have hs := S.quant_sq h h0 w i (t := t)
  have hg := gain_nonneg h h0 w
  obtain ⟨-, -, a1, a2⟩ := abs_le_of_goal g0 hs hb hg
  obtain ⟨-, -, b1, b2⟩ := abs_le_of_goal g1 hs hb hg
  obtain ⟨p0, p1⟩ := h.pos_mem hi ht
  rw [abs_le] at a1 a2 b1 b2
  constructor <;> nlinarith

/-- **At the end of step `i`, the quantity lies between `lo` and `hi`**, when the check `goalOk`
holds there. -/
theorem quant_end {w : ℕ → ℚ} {i : ℕ} (hi : i < E.N) {b lo hi' : ℚ}
    (g1 : goalOk (E.gain w) b (E.quant w (i + 1)) lo hi' = true)
    (hb : S.err i (E.tm (i + 1)) ≤ b) :
    (lo : ℝ) ≤ S.quant w (E.tm (i + 1)) ∧ S.quant w (E.tm (i + 1)) ≤ hi' := by
  have h0 : 0 < E.N := by omega
  have hs := S.quant_sq h h0 w i (t := E.tm (i + 1))
  rw [h.pos_end hi] at hs
  obtain ⟨-, -, b1, b2⟩ := abs_le_of_goal g1 hs hb (gain_nonneg h h0 w)
  rw [abs_le] at b1 b2
  constructor <;> linarith [b1.1, b2.2]

end Sol

end Evo

end HyperTet

end Englib
