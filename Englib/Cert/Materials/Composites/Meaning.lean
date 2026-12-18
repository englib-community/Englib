/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.Composites
public import Englib.Materials.Composites
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Composite stiffness certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedComposite.min_le_reuss`.
* `Cert.VerifiedComposite.voigt_le_max`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The check, in the model's words. -/
theorem VerifiedComposite.ok' (C : VerifiedComposite) :
    (∀ i, 0 < C.φ i) ∧ ∑ i, C.φ i = 1 ∧ (∀ i, 0 < C.E i) ∧ C.lo ≤ Composite.reuss C.φ C.E ∧
      ∀ M ∈ C.hi, Composite.voigt C.φ C.E ≤ M := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := C.ok
  refine ⟨h1, by simpa only [Fin.sum_ofFn] using h2, h3,
    by simpa only [Composite.reussQ_eq] using h4, fun M hM => ?_⟩
  rw [Option.mem_def] at hM
  rw [hM] at h5
  simpa [Composite.voigtQ_eq] using h5

/-- **The Reuss estimate is at least the modulus claimed**, and at most the Voigt estimate. -/
theorem VerifiedComposite.min_le_reuss (C : VerifiedComposite) :
    C.lo ≤ Composite.reuss C.φ C.E ∧ Composite.reuss C.φ C.E ≤ Composite.voigt C.φ C.E :=
  ⟨C.ok'.2.2.2.1, Composite.reuss_le_voigt C.ok'.1 C.ok'.2.1 C.ok'.2.2.1⟩

/-- **The Voigt estimate is at most the largest modulus claimed**, when one is given. -/
theorem VerifiedComposite.voigt_le_max (C : VerifiedComposite) {M : ℚ} (h : C.hi = some M) :
    Composite.voigt C.φ C.E ≤ M :=
  C.ok'.2.2.2.2 M (by simp [h])

end Englib.Cert
