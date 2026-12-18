/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.BarError
public import Englib.Core.FiniteElement.Bar

/-!
# Certificates: the error of a finite element solution on a bar: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBarError.abs_err_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every exact solution is within `tol` of the finite element solution**, at every point `y`
of every element `m`. Here `u` is any function with `u' = u1`, `u1' = u2` (continuous) on the
bar, satisfying the equation and the end values (`Hypercircle.Bar.Sol`). -/
theorem VerifiedBarError.abs_err_le (V : VerifiedBarError) {u u1 u2 : ℝ → ℝ}
    (hs : V.B.Sol u u1 u2) {m : ℕ} (hm : m < V.B.N) {y : ℝ} (hy1 : (V.B.x m : ℝ) ≤ y)
    (hy2 : y ≤ V.B.x (m + 1)) : |u y - Poly.ev (V.B.lin m) y| ≤ V.tol := by
  have h_V_bound := V.bound
  simp only [Englib.Hypercircle.Bar.eta2Q_eq] at h_V_bound
  exact Hypercircle.Bar.abs_err_le hs (Hypercircle.Bar.facts V.ok) V.tol_pos h_V_bound hm hy1 hy2

end Englib.Cert
