/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.ODE.Trajectory
public import Englib.Core.ODE.Matrix
public import Englib.Cert.Core.Formula.Robust.Meaning

/-!
# Trajectory certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.le_roundUp`.
* `Cert.VerifiedTrajectory.holds`.
-/

@[expose] public section

open Englib.Run Set
open Englib.Run Englib.Cert

namespace Englib.Cert


lemma le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp
  have h : (0 : ℚ) < errorScale := by unfold errorScale; positivity
  rw [le_div_iff₀ h]
  have := Int.floor_le (-(q * (errorScale : ℚ)))
  have e : (-(q * (errorScale : ℚ))).floor = ⌊-(q * (errorScale : ℚ))⌋ := rfl
  rw [e]
  linarith

end Englib.Cert

namespace Englib.Cert


/-- **Every true solution stays within the limits at every time from the first to the last**, for
parameters in their ranges and a true start within `δ` of the first state in every value. -/
theorem VerifiedTrajectory.holds (V : VerifiedTrajectory) {p : ℕ → ℝ}
    (hp : ODECheck.ParamsIn V.params p) {x : ℝ → Fin V.n → ℝ}
    (hc : ContinuousOn x (Icc (V.T 0 : ℝ) (V.T V.N)))
    (hx : ∀ t ∈ Ico (V.T 0 : ℝ) (V.T V.N),
      HasDerivWithinAt x (ODECheck.field V.fs p t (x t)) (Ici t) t)
    (h0 : ‖x (V.T 0) - ODECheck.toRv (V.Y 0)‖ ≤ V.δ) {t : ℝ}
    (ht : t ∈ Icc (V.T 0 : ℝ) (V.T V.N)) (j : Fin V.n) :
    (∀ l ∈ V.low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ V.high j, x t j ≤ u) := by
  have h_V_ok := V.ok
  simp only [TrajGood, Englib.ODEMatrix.LimitsOkMQ_eq, Englib.ODEPath.LimitsOkQQ_eq,
      Englib.ODEMatrix.TrajOkMQ_eq, Englib.ODEPath.TrajOkQQ_eq] at h_V_ok
  have hok := h_V_ok
  revert hok
  cases V.coords with
  | none =>
    intro hok
    obtain ⟨h1, h2⟩ := hok
    exact ODEPath.within_limitsQ V.hN h1 h2 hp hc hx h0 ht j
  | some PQ =>
    intro hok
    obtain ⟨h1, h2⟩ := hok
    exact ODEMatrix.within_limitsM V.hN h1 h2 hp hc hx h0 ht j

end Englib.Cert
