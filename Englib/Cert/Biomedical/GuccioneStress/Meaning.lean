/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.GuccioneStress
public import Englib.Biomedical.Guccione

/-!
# Guccione law stress certificates: meaning

What a verified `guccione-stress` certificate proves (`Englib.Cert.Biomedical.GuccioneStress`
runs the check without Mathlib).

## Main statements

* `Cert.VerifiedGuccione.stress_within`: **every claimed `S_ij` is within the tolerance of
  `∂W/∂E_ij = C e^Q B_ij E_ij`**, at the Green–Lagrange strain of the given `F`.
* `Cert.VerifiedGuccione.energy_within`: every claimed `W` is within the tolerance of `W`.
* `Cert.VerifiedGuccioneUniaxial.stress_within`: **every claimed nominal stress is within the
  tolerance of that of an incompressible block stretched along its fibres, lateral faces free**.
-/

@[expose] public section

namespace Englib.Cert

open Englib.Guccione

/-- **Every claimed stress component is within the tolerance of the stress of the law**, the
derivative of `W` along `E_ij` (`Guccione.hasDerivAt_W`) at `E = (Fᵀ F − I) / 2`, plus the
active stress `T_a` on the fibre component. -/
theorem VerifiedGuccione.stress_within (V : VerifiedGuccione) {p : GuccionePoint}
    (h : p ∈ V.points) (i j : Fin 3) :
    HasDerivAt (fun s => W V.P (perturb (fun a b => (strain p.F a b : ℝ)) i j s))
      ((V.P.C : ℝ) * Real.exp (Q V.P (fun a b => (strain p.F a b : ℝ))) * coef V.P i j *
        strain p.F i j) 0 ∧
    |(V.P.C : ℝ) * Real.exp (Q V.P (fun a b => (strain p.F a b : ℝ))) * coef V.P i j *
        strain p.F i j + active V.Ta i j - p.S i j| ≤ V.tol := by
  refine ⟨hasDerivAt_W _ _ i j, ?_⟩
  obtain ⟨lo, hi⟩ := stress_mem V.P (strain p.F) i j
  obtain ⟨h1, h2⟩ := (V.ok p h).1 i j
  have h1' : ((p.S i j - V.tol : ℚ) : ℝ) ≤
      ((stressLo V.P (strain p.F) i j + active V.Ta i j : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : ((stressHi V.P (strain p.F) i j + active V.Ta i j : ℚ) : ℝ) ≤
      ((p.S i j + V.tol : ℚ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1' h2'
  rw [abs_le]
  constructor <;> linarith

/-- **Every claimed strain energy is within the tolerance of `W`.** -/
theorem VerifiedGuccione.energy_within (V : VerifiedGuccione) {p : GuccionePoint}
    (h : p ∈ V.points) {w : ℚ} (hw : p.W = some w) :
    |W V.P (fun a b => (strain p.F a b : ℝ)) - w| ≤ V.tol := by
  obtain ⟨lo, hi⟩ := energy_mem V.P (strain p.F) V.hC
  obtain ⟨h1, h2⟩ := (V.ok p h).2 w (by simp [hw])
  have h1' : ((w - V.tol : ℚ) : ℝ) ≤ energyLo V.P (strain p.F) := by exact_mod_cast h1
  have h2' : (energyHi V.P (strain p.F) : ℝ) ≤ ((w + V.tol : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  rw [abs_le]
  constructor <;> linarith

/-- **Every claimed nominal stress is within the tolerance of the exact one**: `λ T₁₁` for the
incompressible law at `F = diag(λ, λ^(-1/2), λ^(-1/2))`, with the pressure that frees the
lateral faces (`Guccione.uniaxial_free`). -/
theorem VerifiedGuccioneUniaxial.stress_within (V : VerifiedGuccioneUniaxial)
    {pt : ℚ × ℚ} (h : pt ∈ V.points) :
    |(pt.1 : ℝ) * totalStress V.P V.Ta (lateralPressure V.P pt.1) pt.1 0 0 - pt.2| ≤ V.tol := by
  obtain ⟨hpos, h1, h2⟩ := V.ok pt h
  obtain ⟨lo, hi⟩ := nominal_mem V.P V.Ta pt.1 hpos.ne'
  have h1' : ((pt.2 - V.tol : ℚ) : ℝ) ≤ uniLo V.P V.Ta pt.1 := by exact_mod_cast h1
  have h2' : (uniHi V.P V.Ta pt.1 : ℝ) ≤ ((pt.2 + V.tol : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  rw [abs_le]
  constructor <;> linarith

end Englib.Cert
