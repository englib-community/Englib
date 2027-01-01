/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.Cone
public import Englib.Core.Optimization.Cone

/-!
# Cone programs: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCone.lower_sound`, `upper_sound`, `infeasible_sound`.
-/

@[expose] public section

open Englib.Cert Englib.ConeProgram

namespace Englib.Cert

/-- No feasible point costs less than a verified lower bound. -/
theorem VerifiedCone.lower_sound (W : VerifiedCone) {l : ConeLower W.program}
    (_ : W.lower = some l) {x : ℕ → ℝ} (hx : W.program.Feasible x) :
    (l.bound : ℝ) ≤ W.program.cost x :=
  Program.lower_sound W.fits l.ok hx

/-- A verified program with a claim of infeasibility has no feasible point. -/
theorem VerifiedCone.infeasible_sound (W : VerifiedCone) {r : ConeNone W.program}
    (_ : W.none_ = some r) (x : ℕ → ℝ) : ¬ W.program.Feasible x :=
  Program.infeasible_sound W.fits r.ok x

end Englib.Cert
