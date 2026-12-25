/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dimensional
public import Englib.Core.Dimensional

/-!
# Dimensional analysis: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPiGroups.complete`, `Cert.VerifiedPiGroups.independent`,
  `Cert.VerifiedPiGroups.pi_theorem`: the groups of a `pi-groups` certificate are a complete
  set (Buckingham); `Cert.VerifiedPiGroups.bounds_hold`: the values of the groups are within
  their ranges.
* `Cert.VerifiedSimilitude.prediction`: if the physics relates the groups so that the target's
  group is a function of the matched ones, the prototype's target is the prediction.
* `Cert.VerifiedNormalizedEquation.normalized_iff`: the equation holds exactly when its
  normalized form does.
-/

@[expose] public section

open Finset Englib.Dimensional

namespace Englib.Cert

namespace VerifiedPiGroups

variable (V : VerifiedPiGroups)

/-- **Complete**: every dimensionless product of powers of the quantities (exponents `v`) is a
product of powers of the groups. -/
theorem complete {v : Fin V.S.P.n → ℚ} (hv : ∀ b, ∑ q, V.S.P.D b q * v q = 0) :
    ∀ q, v q = ∑ i, V.S.P.coef v i * V.S.P.G i q :=
  V.S.P.span V.S.ok hv

/-- **Independent**: no product of powers of the groups is 1, except the trivial one. -/
theorem independent {c : Fin V.S.P.k → ℚ} (hc : ∀ q, ∑ i, c i * V.S.P.G i q = 0) : c = 0 :=
  V.S.P.independent V.S.ok hc

/-- **The Π theorem** for the certificate's quantities: anything computed from their positive
values that does not change when the base units do is a function of the groups. It says
nothing about a quantity missing from the list. -/
theorem pi_theorem {α : Type*} (f : (Fin V.S.P.n → ℝ) → α)
    (hf : ∀ lam : Fin V.S.P.m → ℝ, (∀ b, 0 < lam b) → ∀ x : Fin V.S.P.n → ℝ, (∀ q, 0 < x q) →
      f (V.S.P.rescale lam x) = f x) :
    ∃ F : (Fin V.S.P.k → ℝ) → α, ∀ x : Fin V.S.P.n → ℝ, (∀ q, 0 < x q) →
      f x = F (fun i => V.S.P.groupValue i x) :=
  V.S.P.pi_theorem V.S.ok f hf

/-- The values of the quantities are positive. -/
theorem x_pos : ∀ q, 0 < V.x q := by
  have h := V.xPos
  simp only [daPosB, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact h

/-- **The ranges hold**: the value of each bounded group (its quantities at the certificate's
values, in coherent SI units) is within its limits. -/
theorem bounds_hold : ∀ b ∈ V.bounds,
    (∀ l, b.2.2.1 = some l → (l : ℝ) ≤ V.S.P.groupValue b.1 (fun q => (V.x q : ℝ))) ∧
    (∀ u, b.2.2.2 = some u → V.S.P.groupValue b.1 (fun q => (V.x q : ℝ)) ≤ (u : ℝ)) := by
  intro b hb
  have h := List.all_eq_true.mp V.boundsOk b hb
  obtain ⟨i, d, lo, hi⟩ := b
  simp only [boundOkB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hd0, hd⟩, hl⟩, hu⟩ := h
  refine ⟨fun l hl' => ?_, fun u hu' => ?_⟩
  · simp only at hl'
    rw [hl'] at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact V.S.P.le_groupValue hd hd0 V.x_pos hl.1 hl.2
  · simp only at hu'
    rw [hu'] at hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    exact V.S.P.groupValue_le hd hd0 V.x_pos hu.1 hu.2

end VerifiedPiGroups

namespace VerifiedSimilitude

variable (V : VerifiedSimilitude)

/-- **The prediction of the scale model.** Assume the physics relates the groups so that the
target's group is a function `Φ` of the matched groups (the same law for the model and the
prototype; unmatched groups assumed not to matter). Then a prototype with positive values `y`,
equal to the certificate's except for the target, has the predicted target. -/
theorem prediction (Φ : (V.matched.toFinset → ℝ) → ℝ)
    (hlaw : ∀ x : Fin V.S.P.n → ℝ, (∀ q, 0 < x q) →
      V.S.P.groupValue V.t x = Φ (fun i => V.S.P.groupValue i x))
    {y : Fin V.S.P.n → ℝ} (hy : ∀ q, 0 < y q) (hyp : ∀ q, q ≠ V.T → y q = V.xp q) :
    y V.T = V.pred := by
  have h := V.ok
  simp only [simOkB, daPosB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hp⟩, hT⟩, hG⟩, hdt⟩, hit⟩, ht⟩, hmat⟩ := h
  have hmR : ∀ q, 0 < (V.xm q : ℝ) := fun q => by exact_mod_cast hm q
  have hpred : 0 < V.pred := hT ▸ hp V.T
  have hupd : Function.update y V.T (V.pred : ℝ) = fun q => (V.xp q : ℝ) := by
    funext q
    by_cases hq : q = V.T
    · subst hq; rw [Function.update_self, hT]
    · rw [Function.update_of_ne hq, hyp q hq]
  refine V.S.P.predict hG hmR hy (by exact_mod_cast hpred) (S := V.matched.toFinset)
    (fun i hi => ?_) ?_ Φ hlaw
  · obtain ⟨⟨⟨hiT, hd0⟩, hd⟩, he⟩ := by
      have := hmat i (List.mem_toFinset.mp hi)
      simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] using this
    rw [V.S.P.groupValue_eq_of_pow hd hd0 hm hp he, ← hupd,
      V.S.P.groupValue_update hiT]
  · rw [hupd]
    exact V.S.P.groupValue_eq_of_pow hit hdt hp hm ht

end VerifiedSimilitude

namespace VerifiedNormalizedEquation

variable (V : VerifiedNormalizedEquation)

/-- **Normalization**: for any positive values `ρ` of the references, writing each quantity as
its scale times a dimensionless value `xs`, the equation holds exactly when its normalized form
does. -/
theorem normalized_iff {ρ : Fin V.E.p → ℝ} (hρ : ∀ j, 0 < ρ j) (xs : Fin V.E.n → ℝ) :
    V.E.lhs (fun q => V.E.scale ρ q * xs q) = 0 ↔ V.E.normLhs ρ xs = 0 :=
  V.E.normalized_iff V.ok hρ xs

/-- The equation is the reference scale times its normalized form. -/
theorem lhs_eq {ρ : Fin V.E.p → ℝ} (hρ : ∀ j, 0 < ρ j) (xs : Fin V.E.n → ℝ) :
    V.E.lhs (fun q => V.E.scale ρ q * xs q) = V.E.refScale ρ * V.E.normLhs ρ xs :=
  V.E.lhs_eq V.ok hρ xs

end VerifiedNormalizedEquation

end Englib.Cert
