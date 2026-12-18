/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Truss.Design
public import Englib.Civil.Truss.Strength

/-!
# Design: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDesign.strength`.
* `Cert.VerifiedDesign.buckling`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- Every member of a verified design satisfies `|N| ≤ A σ_allow`, with the
axial force `N = q · L`, `L = √ℓ²`. -/
theorem VerifiedDesign.strength (V : VerifiedDesign) (j : Fin V.truss.mesh.numElements) :
    |(V.truss.sol.q j : ℝ) * Real.sqrt (V.truss.mesh.sqLength (V.truss.mesh.elem j))| ≤
      (((V.props j).area * (V.props j).allowStress : ℚ) : ℝ) :=
  (TrussSolution.DesignOKQ_eq _ _ _ _ ▸ V.ok).strength j

/-- Every compressed member of a verified design is below the capacity of the
chosen law. -/
theorem VerifiedDesign.buckling (V : VerifiedDesign) (j : Fin V.truss.mesh.numElements)
    (hq : V.truss.sol.q j < 0) :
    |(V.truss.sol.q j : ℝ) * Real.sqrt (V.truss.mesh.sqLength (V.truss.mesh.elem j))| ≤
      V.law.capacity (V.props j) V.params (V.truss.mesh.sqLength (V.truss.mesh.elem j)) :=
  (TrussSolution.DesignOKQ_eq _ _ _ _ ▸ V.ok).buckling (piSqCertified_le V.piSq_le) j hq

end Englib.Cert
