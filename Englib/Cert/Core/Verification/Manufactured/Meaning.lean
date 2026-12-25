/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Verification.Manufactured
public import Englib.Cert.Core.Verification.Meaning
public import Englib.Core.Verification.Manufactured

/-!
# Manufactured-solution certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedManufacturedSolution.solves_eq`: **the operator of calculus applied to the
  solution is the source term, at every real point**.
* `Cert.VerifiedManufacturedSolution.boundary_eq`: **every boundary condition holds at every
  point of its face**.
* `Cert.VerifiedManufacturedSolution.order_mem`: the observed order of every mesh study is
  within its tolerance of the formal order (about the error values given, which are trusted).
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.MvPoly Englib.Verification Englib.Verification.Manufactured

namespace Englib.Cert

/-- **The manufactured problem is the right one**: for every real point `x`, the operator `L`,
with the partial derivatives of calculus, applied to the function `u` gives `f(x)`. -/
theorem VerifiedManufacturedSolution.solves_eq (V : VerifiedManufacturedSolution)
    (x : ℕ → ℝ) : applyR V.L (ev V.u) x = ev V.f x :=
  V.solves.eq x

/-- **The boundary data are those of the solution**: for every condition of the certificate and
every real point `x` of its face (`xᵢ = c`),
`alpha · u(x) + beta · normal · ∂u/∂xᵢ(x) = g(x)`. -/
theorem VerifiedManufacturedSolution.boundary_eq (V : VerifiedManufacturedSolution)
    {F : Face} (hF : F ∈ V.faces) (x : ℕ → ℝ) (hx : x F.i = (F.c : ℝ)) :
    F.alpha * ev V.u x + F.beta * (F.normal * partialDeriv F.i (ev V.u) x) = ev F.g x :=
  (V.boundary F hF).eq x hx

/-- **The observed order of every mesh study is within its tolerance of the formal order**, on
its two finest meshes. This is about the error values given: the checker trusts that they are
the code's errors against the manufactured solution. -/
theorem VerifiedManufacturedSolution.order_mem (V : VerifiedManufacturedSolution)
    {S : VerifiedOrderOfAccuracy} (_hS : S ∈ V.studies) :
    ((S.pf - S.tol : ℚ) : ℝ) ≤ observedOrder ((S.hc / S.hf : ℚ) : ℝ) S.ec S.ef ∧
      observedOrder ((S.hc / S.hf : ℚ) : ℝ) S.ec S.ef ≤ ((S.pf + S.tol : ℚ) : ℝ) :=
  S.mem

end Englib.Cert
