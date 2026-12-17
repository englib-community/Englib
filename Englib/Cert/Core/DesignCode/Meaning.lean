/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.DesignCode
public import Englib.Cert.Core.Formula.Robust.Meaning

/-!
# Certificates: checks of a design code, with the text cited: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.DesignCheck.holds`.
* `Cert.VerifiedDesignCode.complies`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **For every input in range, the demand is at most the capacity.** -/
theorem DesignCheck.holds {box : Array (Interval ℚ)} (c : DesignCheck box) {x : ℕ → ℝ}
    (hx : Formula.InBox box x) : c.demand.eval x ≤ c.capacity.eval x := by
  have := (c.V.holds (by rw [c.hbox]; exact hx)).1 0 (by rw [c.hlow]; rfl)
  rw [c.hf] at this
  simp only [Formula.eval, Rat.cast_zero] at this
  linarith

end Englib.Cert

namespace Englib.Cert


/-- The rule as transcribed: one requirement per check, on the cases with inputs in range. -/
noncomputable def VerifiedDesignCode.rule (V : VerifiedDesignCode) : Rule (ℕ → ℝ) :=
  ⟨V.checks.map fun c => ⟨{ V.ref with clause := c.clause }, Formula.InBox V.box,
    fun x => c.demand.eval x ≤ c.capacity.eval x⟩⟩

end Englib.Cert

namespace Englib.Cert


/-- **Every case with inputs in their ranges complies with the rule as transcribed.** This says
nothing about whether the transcription is faithful, or whether the rule applies. -/
theorem VerifiedDesignCode.complies (V : VerifiedDesignCode) (x : ℕ → ℝ) :
    V.rule.Complies x := by
  intro r hr ha
  simp only [VerifiedDesignCode.rule, List.mem_map] at hr
  obtain ⟨c, -, rfl⟩ := hr
  exact c.holds ha

end Englib.Cert
