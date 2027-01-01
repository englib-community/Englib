/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TriLaw.Defs
public import Englib.Core.FiniteElement.Tri
public import Englib.Core.FiniteElement.SecantLaw

/-!
# A proved bound on the error of finite elements with a saturating material

The model, on a region made of triangles: `−div (ν(|∇u|²) ∇u − F) = f`, with a coefficient `ν` that
depends on the slope of the solution (`SecantLaw`), and `f` and `F` constant on each triangle. Each
side on the edge is either *insulated* (nothing flows across it) or *fixed* (`u = g`).

The usual example is the magnetic field in the cross-section of a long machine: `u` is the vector
potential along the axis, `|∇u|` the flux density `B`, `ν` the reluctivity of air or steel, `f` the
current density and `F` the magnets. On a fixed side with a constant value no flux crosses; on an
insulated side the flux crosses at a right angle.

A solver gives linear finite elements `u_h`; a producer adds a *balanced flux* `σ`. On each triangle
the checker finds a number `m` such that, seen from the computed slope `q`, the flux of the material
changes at least `m` times as fast as the slope (`SecantLaw.strong`). Then:

* the error satisfies `Σ ∫ m |∇u − ∇u_h|² ≤ η² = Σ ∫ |σ − ν(|q|²) q|² / m`, for the true solution
  `u`, whatever it is (`energy_le`). It is the bound of the linear problem with the coefficient `m`
  and the load `F + (m − ν) q` on the slope (`LawMesh.mesh`): what the material adds to the weak
  form, tested with the error, can only make the error smaller (`defectE_le`);
* the total energy `J(u) = Σ ∫ (W(|∇u|²) − F · ∇u − f u)` is at most that of `u_h`, and at least
  that less `η²/2` (`pot_le`, `le_pot`). This range is narrow: it shrinks with the square of the
  error. For a magnetic field with `u = 0` on the edge, `−J` is the co-energy per length of the
  machine, whose change with a current is the flux linked by the coil.

What "the true solution" means (`LawSol`): as in `HyperTri.Sol`, with the model of the material in
the weak form. What is not checked: that the triangles cover the intended region once; that the
curve of the material is right; hysteresis and eddy currents are not in the model.

## Main definitions

* `HyperTri.LawMesh`: the data; `LawMesh.ok`: the checks; `LawMesh.mesh`: the linear problem.
* `HyperTri.LawSol`: a true solution; `LawSol.pot`: its total energy.

## Main statements

* `HyperTri.LawSol.energy_le`: **the error is at most `η²`**.
* `HyperTri.LawSol.pot_within`: **the total energy lies in a range computed exactly**.

## Summary

- Contents: error bounds for finite elements with a material that saturates
- Results: **the error of a computed magnetic field in saturated steel is at most a number the
  checker computes exactly**, and the energy of the field lies in a proved range
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

open Poly2 PolyTri DivTri

namespace HyperTri

namespace LawMesh

variable (L : LawMesh)

lemma ok_mesh (h : L.ok = true) : L.mesh.ok = true := by
  simp only [ok, Bool.and_eq_true] at h
  exact L.mesh.okPar_eq ▸ h.1

lemma ok_law (h : L.ok = true) {k : ℕ} (hk : k < L.n) : L.lawOk k = true := by
  simp only [ok, Bool.and_eq_true, Par.all_eq, List.all_eq_true, List.mem_range] at h
  exact h.2 k hk

end LawMesh

/-- A true solution of the model with the material: a function of the right kind (`Pre`) for which
the model holds in the weak sense: for every test function `v`,
`Σ ∫ ν(|∇u|²) ∇u · ∇v = Σ ∫ (f v + F · ∇v)`. -/
structure LawSol (L : LawMesh) extends Pre L.mesh where
  weak : ∀ v v', Adm L.mesh v v' →
    ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, (L.law k).nu (u' z (1, 0) ^ 2 + u' z (0, 1) ^ 2) *
        (u' z (1, 0) * v' k z (1, 0) + u' z (0, 1) * v' k z (0, 1)) =
      ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
        ((L.f k : ℝ) * v k z + ((L.Fx k : ℝ) * v' k z (1, 0) + (L.Fy k : ℝ) * v' k z (0, 1)))

namespace LawSol

variable {L : LawMesh} (S : LawSol L)

/-- The total energy of a function: `Σ ∫ (W(|∇u|²) − F · ∇u − f u)`. -/
noncomputable def pot : ℝ :=
  ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
    ((L.law k).W (S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2) -
      ((L.Fx k : ℝ) * S.u' z (1, 0) + (L.Fy k : ℝ) * S.u' z (0, 1)) - (L.f k : ℝ) * S.u z)

/-- The coefficient at the true slope. -/
noncomputable def N (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  (L.law k).nu (S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2)

/-- The flux of the material at the true slope, against the slope of the error. -/
noncomputable def H (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  S.N k z * (S.u' z (1, 0) * S.ex k z + S.u' z (0, 1) * S.ey k z)

/-- The loads against the error. -/
noncomputable def R (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  (L.f k : ℝ) * S.e k z + ((L.Fx k : ℝ) * S.ex k z + (L.Fy k : ℝ) * S.ey k z)

lemma ex_eq (k : ℕ) (z : ℝ × ℝ) : S.ex k z = S.u' z (1, 0) - L.qx k := by
  simp [Pre.ex, LawMesh.mesh, Poly2.dx, Poly2.add, Poly2.ev, Poly.ev, Poly.add]

lemma ey_eq (k : ℕ) (z : ℝ × ℝ) : S.ey k z = S.u' z (0, 1) - L.qy k := by
  simp [Pre.ey, LawMesh.mesh, Poly2.dy, Poly.deriv, Poly2.ev, Poly.ev, Poly.add]

lemma nuh (k : ℕ) : (L.law k).nu ((L.qx k : ℝ) ^ 2 + (L.qy k : ℝ) ^ 2) = L.nu k := by
  rw [LawMesh.nu, ← SecantLaw.nu_cast, LawMesh.sq]
  congr 1
  push_cast; ring

/-- Products with a bounded coefficient keep a finite integral. -/
lemma int_N (h : L.ok = true) {k : ℕ} (hk : k < L.n) {w : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (L.mesh.T k)) : IntegrableOn (fun z => S.N k z * w z) (L.mesh.T k) := by
  have hl := L.ok_law h hk
  simp only [LawMesh.lawOk, Bool.and_eq_true] at hl
  obtain ⟨V, hV⟩ := (L.law k).nu_bounded hl.1
  refine hw.bdd_mul (c := V) ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact ((L.law k).nu_continuous hl.1).comp_aestronglyMeasurable
      ((S.sqx k hk).aestronglyMeasurable.add (S.sqy k hk).aestronglyMeasurable)
  · have hs : 0 ≤ S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2 := by positivity
    have := (L.law k).le_nu hl.1 hs
    rw [Rat.cast_zero] at this
    rw [N, Real.norm_eq_abs, abs_of_nonneg this]
    exact hV _ hs

/-- The product of two parts of slopes of finite energy has a finite integral. -/
lemma int_prod {k : ℕ} {f g : ℝ × ℝ → ℝ} (hf : IntegrableOn f (L.mesh.T k))
    (hf2 : IntegrableOn (fun z => f z ^ 2) (L.mesh.T k)) (hg : IntegrableOn g (L.mesh.T k))
    (hg2 : IntegrableOn (fun z => g z ^ 2) (L.mesh.T k)) :
    IntegrableOn (fun z => f z * g z) (L.mesh.T k) := by
  refine Integrable.mono' ((hf2.add hg2).div_const 2)
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall
      fun z => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
  nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)]

/-- The true slope against the slope of the error. -/
lemma int_slope {k : ℕ} (hk : k < L.n) : IntegrableOn
    (fun z => S.u' z (1, 0) * S.ex k z + S.u' z (0, 1) * S.ey k z) (L.mesh.T k) :=
  (int_prod (S.intx k hk) (S.sqx k hk) (S.int_ex hk) (S.int_ex2 hk)).add
    (int_prod (S.inty k hk) (S.sqy k hk) (S.int_ey hk) (S.int_ey2 hk))

lemma int_H (h : L.ok = true) {k : ℕ} (hk : k < L.n) : IntegrableOn (S.H k) (L.mesh.T k) :=
  S.int_N h hk (S.int_slope hk)

lemma int_R {k : ℕ} (hk : k < L.n) : IntegrableOn (S.R k) (L.mesh.T k) :=
  ((L.mesh.int_cont (S.e_cont hk)).const_mul _).add
    (((S.int_ex hk).const_mul _).add ((S.int_ey hk).const_mul _))

/-- The weak form, tested with the error. -/
lemma weak_e (h : L.ok = true) : ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, S.H k z =
    ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, S.R k z := by
  have := S.weak _ _ (S.adm_e (L.ok_mesh h))
  simpa only [sub_apply, Mesh.dP_10, Mesh.dP_01, H, N, R, Pre.ex, Pre.ey] using this

/-- What is missing in the weak form of the linear problem, as an integral: the flux of the linear
material at the true slope, less that of the real one, with the loads that make them equal at the
computed slope. -/
lemma defectE_eq' (h : L.ok = true) : S.defectE = ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
    ((L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) -
      (S.H k z - (L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z))) := by
  have hw := S.weak_e h
  have i0 : ∀ k < L.n, IntegrableOn (fun z => (L.m k : ℝ) *
      (S.u' z (1, 0) * S.ex k z + S.u' z (0, 1) * S.ey k z)) (L.mesh.T k) := fun k hk =>
    (S.int_slope hk).const_mul _
  have i1 : ∀ k < L.n, IntegrableOn (fun z => (L.f k : ℝ) * S.e k z +
      ((L.lx k : ℝ) * S.ex k z + (L.ly k : ℝ) * S.ey k z)) (L.mesh.T k) := fun k hk =>
    ((L.mesh.int_cont (S.e_cont hk)).const_mul _).add
      (((S.int_ex hk).const_mul _).add ((S.int_ey hk).const_mul _))
  have e : S.defectE = (∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, (L.m k : ℝ) *
      (S.u' z (1, 0) * S.ex k z + S.u' z (0, 1) * S.ey k z)) -
        ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, ((L.f k : ℝ) * S.e k z +
          ((L.lx k : ℝ) * S.ex k z + (L.ly k : ℝ) * S.ey k z)) := by
    rw [S.defectE_eq]
    simp [LawMesh.mesh, Poly2.ev, Poly.ev]
  have c : ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
      ((L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) -
        (S.H k z - (L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z))) =
      (∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, (L.m k : ℝ) *
        (S.u' z (1, 0) * S.ex k z + S.u' z (0, 1) * S.ey k z)) -
        (∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, ((L.f k : ℝ) * S.e k z +
          ((L.lx k : ℝ) * S.ex k z + (L.ly k : ℝ) * S.ey k z))) -
        ((∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, S.H k z) -
          ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, S.R k z) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have iA := (i0 k hk).sub (i1 k hk)
    have iB := (S.int_H h hk).sub (S.int_R hk)
    simp only [Pi.sub_def] at iA iB
    rw [← integral_sub (i0 k hk) (i1 k hk), ← integral_sub (S.int_H h hk) (S.int_R hk),
      ← integral_sub iA iB]
    refine setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => ?_
    simp only [R, LawMesh.lx, LawMesh.ly, S.ex_eq, S.ey_eq]
    push_cast
    ring
  rw [e, c, hw]; ring

/-- **The material can only help**: what is missing in the weak form of the linear problem is never
above 0. -/
lemma defectE_le (h : L.ok = true) : S.defectE ≤ 0 := by
  rw [S.defectE_eq' h]
  refine Finset.sum_nonpos fun k hk => setIntegral_nonpos (L.mesh.T_meas k) fun z _ => ?_
  have hl := L.ok_law h (Finset.mem_range.1 hk)
  simp only [LawMesh.lawOk, Bool.and_eq_true] at hl
  have := (L.law k).strong hl.2 (S.u' z (1, 0)) (S.u' z (0, 1))
  change _ ≤ ((L.law k).nu _ * _ - (L.nu k : ℝ) * _) * _ +
    ((L.law k).nu _ * _ - (L.nu k : ℝ) * _) * _ at this
  simp only [H, N, S.ex_eq, S.ey_eq]
  linarith

/-- **The error is at most `η²`**: `Σ ∫ m |∇u − ∇u_h|² ≤ η²` for every solution `u` of the model
with the material. -/
theorem energy_le (h : L.ok = true) : S.energy ≤ L.mesh.eta2 := by
  have h1 := S.toPre.energy_le_add (L.ok_mesh h)
  have h2 := S.defectE_le h
  linarith

/-! ### The total energy -/

lemma energy_eq : S.energy = ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
    (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) := by
  simp [Pre.energy, LawMesh.mesh]

lemma ev_dens (k : ℕ) (z : ℝ × ℝ) : Poly2.ev (L.dens k) z =
    ((L.law k).energy (L.sq k) : ℝ) - ((L.Fx k : ℝ) * L.qx k + (L.Fy k : ℝ) * L.qy k) -
      (L.f k : ℝ) * Poly2.ev (L.mesh.uh k) z := by
  simp only [LawMesh.dens, LawMesh.mesh, ev_add, ev_smul, Poly2.ev, Poly.ev]
  push_cast; ring

/-- The energy per area at the true slope has a finite integral. -/
lemma int_W (h : L.ok = true) {k : ℕ} (hk : k < L.n) : IntegrableOn
    (fun z => (L.law k).W (S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2)) (L.mesh.T k) := by
  have hl := L.ok_law h hk
  simp only [LawMesh.lawOk, Bool.and_eq_true] at hl
  obtain ⟨V, hV⟩ := (L.law k).nu_bounded hl.1
  refine Integrable.mono' (((S.sqx k hk).add (S.sqy k hk)).const_mul (V / 2))
    (((L.law k).W_continuous hl.1).comp_aestronglyMeasurable
      ((S.sqx k hk).aestronglyMeasurable.add (S.sqy k hk).aestronglyMeasurable))
    (Filter.Eventually.of_forall fun z => ?_)
  have hs : 0 ≤ S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2 := by positivity
  have c := (L.law k).nu_continuous hl.1
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..(S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2), (L.law k).nu x :=
    intervalIntegral.integral_nonneg hs fun x hx => by
      have := (L.law k).le_nu hl.1 hx.1
      rwa [Rat.cast_zero] at this
  have h1 : ∫ x in (0 : ℝ)..(S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2), (L.law k).nu x ≤
      ∫ _ in (0 : ℝ)..(S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2), V :=
    intervalIntegral.integral_mono_on hs (c.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun x hx => hV x hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  simp only [SecantLaw.W, Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (div_nonneg h0 zero_le_two)]
  linarith

/-- The total energy of `u` less that of `u_h`. -/
lemma pot_sub (h : L.ok = true) :
    S.pot - ((∑ k ∈ Finset.range L.n, L.share k : ℚ) : ℝ) =
      ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
        ((L.law k).W (S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2) -
          (L.law k).W ((L.qx k : ℝ) ^ 2 + (L.qy k : ℝ) ^ 2) - S.R k z) := by
  rw [pot, Rat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hl := L.ok_law h hk
  simp only [LawMesh.lawOk, Bool.and_eq_true] at hl
  have hJ := (L.mesh.facts (L.ok_mesh h) hk).J_pos
  have e : (L.share k : ℝ) = ∫ z in L.mesh.T k, Poly2.ev (L.dens k) z := by
    rw [LawMesh.share, intTriZ_eq]
    exact (integral_tri _ hJ).symm
  have i1 : IntegrableOn (fun z => (L.law k).W (S.u' z (1, 0) ^ 2 + S.u' z (0, 1) ^ 2) -
      ((L.Fx k : ℝ) * S.u' z (1, 0) + (L.Fy k : ℝ) * S.u' z (0, 1)) - (L.f k : ℝ) * S.u z)
        (L.mesh.T k) :=
    ((S.int_W h hk).sub (((S.intx k hk).const_mul _).add ((S.inty k hk).const_mul _))).sub
      ((L.mesh.int_cont (S.cont k hk)).const_mul _)
  rw [e, ← integral_sub i1 (L.mesh.int_cont (Poly2.continuous_ev _).continuousOn)]
  refine setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => ?_
  have hs : 0 ≤ L.sq k := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hq : ((L.sq k : ℚ) : ℝ) = (L.qx k : ℝ) ^ 2 + (L.qy k : ℝ) ^ 2 := by
    rw [LawMesh.sq]; push_cast; ring
  simp only [ev_dens, R, S.ex_eq, S.ey_eq, Pre.e, (L.law k).energy_cast hl.1 hs, hq]
  ring

/-- **The total energy of the true solution is at most that of the computed one.** -/
theorem pot_le (h : L.ok = true) : S.pot ≤ ((∑ k ∈ Finset.range L.n, L.share k : ℚ) : ℝ) := by
  rw [← sub_nonpos, S.pot_sub h]
  have e : ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, (S.H k z - S.R k z) = 0 := by
    rw [Finset.sum_congr rfl fun k hk => integral_sub (S.int_H h (Finset.mem_range.1 hk))
      (S.int_R (Finset.mem_range.1 hk)), Finset.sum_sub_distrib, S.weak_e h, sub_self]
  refine le_of_le_of_eq (Finset.sum_le_sum fun k hk => ?_) e
  have hk := Finset.mem_range.1 hk
  have hl := L.ok_law h hk
  simp only [LawMesh.lawOk, Bool.and_eq_true] at hl
  refine setIntegral_mono (((S.int_W h hk).sub (L.mesh.int_cont continuousOn_const)).sub
    (S.int_R hk)) ((S.int_H h hk).sub (S.int_R hk)) fun z => ?_
  have := (L.law k).energy_above hl.1 (m := 0) (qx := S.u' z (1, 0)) (qy := S.u' z (0, 1))
    (fun px py => by simpa using (L.law k).mono hl.1 px py (S.u' z (1, 0)) (S.u' z (0, 1)))
    (L.qx k) (L.qy k)
  simp only [H, N, S.ex_eq, S.ey_eq]
  linarith

/-- **The total energy of the true solution is at least that of the computed one less `η²/2`.** -/
theorem le_pot (h : L.ok = true) :
    ((∑ k ∈ Finset.range L.n, L.share k : ℚ) : ℝ) - L.mesh.eta2 / 2 ≤ S.pot := by
  have h1 := S.toPre.energy_le_add (L.ok_mesh h)
  have hp := S.pot_sub h
  -- At least half of the energy of the error, less the loads and the flux at the computed slope.
  have iE : ∀ k < L.n, IntegrableOn (fun z => (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2))
      (L.mesh.T k) := fun k hk => ((S.int_ex2 hk).add (S.int_ey2 hk)).const_mul _
  have iq : ∀ k < L.n, IntegrableOn
      (fun z => (L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z)) (L.mesh.T k) :=
    fun k hk => (((S.int_ex hk).const_mul _).add ((S.int_ey hk).const_mul _)).const_mul _
  have low : ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
      ((L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z) +
        (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) / 2 - S.R k z) ≤
      S.pot - ((∑ k ∈ Finset.range L.n, L.share k : ℚ) : ℝ) := by
    rw [hp]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have hl := L.ok_law h hk
    simp only [LawMesh.lawOk, Bool.and_eq_true] at hl
    refine setIntegral_mono (((iq k hk).add ((iE k hk).div_const 2)).sub (S.int_R hk))
      (((S.int_W h hk).sub (L.mesh.int_cont continuousOn_const)).sub (S.int_R hk)) fun z => ?_
    have := (L.law k).energy_above hl.1 (m := (L.m k : ℝ)) (qx := (L.qx k : ℝ))
      (qy := (L.qy k : ℝ)) (fun px py => by
        have := (L.law k).strong hl.2 px py
        rw [nuh]
        exact this) (S.u' z (1, 0)) (S.u' z (0, 1))
    rw [nuh] at this
    simp only [S.ex_eq, S.ey_eq]
    linarith
  -- The same sum, from what is missing in the weak form of the linear problem.
  have e : ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
      ((L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z) +
        (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) / 2 - S.R k z) =
      S.defectE - S.energy / 2 := by
    have c : ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
        ((L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z) +
          (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) / 2 - S.R k z) =
        (∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
          ((L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) -
            (S.H k z - (L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z)))) -
          (∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
            (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) / 2) +
          ((∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, S.H k z) -
            ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k, S.R k z) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      have iD : IntegrableOn (fun z => (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) -
          (S.H k z - (L.nu k : ℝ) * (L.qx k * S.ex k z + L.qy k * S.ey k z))) (L.mesh.T k) :=
        (iE k hk).sub ((S.int_H h hk).sub (iq k hk))
      have iA := iD.sub ((iE k hk).div_const 2)
      have iB := (S.int_H h hk).sub (S.int_R hk)
      simp only [Pi.sub_def] at iA iB
      rw [← integral_sub iD ((iE k hk).div_const 2), ← integral_sub (S.int_H h hk) (S.int_R hk),
        ← integral_add iA iB]
      exact setIntegral_congr_fun (L.mesh.T_meas k) fun z _ => by ring
    have d : ∑ k ∈ Finset.range L.n, ∫ z in L.mesh.T k,
        (L.m k : ℝ) * (S.ex k z ^ 2 + S.ey k z ^ 2) / 2 = S.energy / 2 := by
      rw [S.energy_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => integral_div _ _
    rw [c, d, S.weak_e h, S.defectE_eq' h]; ring
  rw [e] at low
  linarith

/-- **The total energy lies in a range computed exactly.** -/
theorem pot_within (h : L.ok = true) {t : ℚ} (ht : L.mesh.eta2 ≤ t ^ 2) :
    ((L.potDown - t ^ 2 / 2 : ℚ) : ℝ) ≤ S.pot ∧ S.pot ≤ L.potUp := by
  have d : L.potDown ≤ ∑ k ∈ Finset.range L.n, L.share k := by
    rw [LawMesh.potDown, Par.sum_range]
    exact Finset.sum_le_sum fun k _ => Mesh.downBits_le _
  have u : ∑ k ∈ Finset.range L.n, L.share k ≤ L.potUp := by
    rw [LawMesh.potUp, Par.sum_range]
    exact Finset.sum_le_sum fun k _ => Mesh.le_upBits _
  have d' : (L.potDown : ℝ) ≤ ((∑ k ∈ Finset.range L.n, L.share k : ℚ) : ℝ) := by exact_mod_cast d
  have u' : ((∑ k ∈ Finset.range L.n, L.share k : ℚ) : ℝ) ≤ L.potUp := by exact_mod_cast u
  have t' : (L.mesh.eta2 : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast ht
  have h1 := S.le_pot h
  refine ⟨?_, (S.pot_le h).trans u'⟩
  push_cast
  linarith

end LawSol

end HyperTri

end Englib
