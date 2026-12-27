/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.Formula.Defined

/-!
# Robust check certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRobust.holds`, `Cert.VerifiedRobust.defined`.
* `Cert.robustOk_holds`, `Cert.robustOk_defined`.
* `Cert.RobustMargins.holds`.
* `Cert.RobustMargins.slope`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **For every real input in its range, the formula is within the limits.** -/
theorem VerifiedRobust.holds (V : VerifiedRobust) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    (∀ l ∈ V.low, (l : ℝ) ≤ V.f.eval x) ∧ ∀ u ∈ V.high, V.f.eval x ≤ u := by
  have h_V_ok := V.ok
  simp only [Englib.Formula.checkPinnedQ_eq, Englib.Formula.checkSplitMVQ_eq] at h_V_ok
  rcases Bool.or_eq_true_iff.1 h_V_ok with h | h
  · exact Formula.holds_of_checkPinned h hx
  · exact Formula.holds_of_checkSplitMV V.depth h hx

end Englib.Cert

namespace Englib.Cert


/-- **What `robustOk` proves about definedness**: with at least one limit, the formula is defined
for every real input in the box (no division by 0, no square root of a negative number, no table
read outside its points). -/
theorem robustOk_defined {f : Formula} {low high : Option ℚ} {depth : ℕ}
    {box : Array (Interval ℚ)} (h : robustOk f low high depth box = true)
    (hl : low.isSome ∨ high.isSome) {x : ℕ → ℝ} (hx : Formula.InBox box x) :
    Formula.Defined x f := by
  simp only [robustOk, Englib.Formula.checkPinnedQ_eq, Englib.Formula.checkSplitMVQ_eq] at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Formula.defined_of_checkPinned h hl hx
  · exact Formula.defined_of_checkSplitMV depth h hx

/-- **For every real input in its range, the formula is defined**: the claim is never about a
value such as `1 / 0`, which Lean sets to 0. -/
theorem VerifiedRobust.defined (V : VerifiedRobust) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    Formula.Defined x V.f :=
  robustOk_defined V.ok (by simpa using V.given) hx

/-- **What `robustOk` proves**: for every real input in the box, the formula is within the
limits. -/
theorem robustOk_holds {f : Formula} {low high : Option ℚ} {depth : ℕ}
    {box : Array (Interval ℚ)} (h : robustOk f low high depth box = true) {x : ℕ → ℝ}
    (hx : Formula.InBox box x) :
    (∀ l ∈ low, (l : ℝ) ≤ f.eval x) ∧ ∀ u ∈ high, f.eval x ≤ u := by
  simp only [robustOk, Englib.Formula.checkPinnedQ_eq, Englib.Formula.checkSplitMVQ_eq] at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Formula.holds_of_checkPinned h hx
  · exact Formula.holds_of_checkSplitMV depth h hx

end Englib.Cert

namespace Englib.Cert


/-- **Each margin holds**: for every real input in the box of a further check, the formula is
within its limits. -/
theorem RobustMargins.holds {V : VerifiedRobust} (M : RobustMargins V)
    {e : Array (Interval ℚ) × Option ℚ × Option ℚ × String} (he : e ∈ M.extra) {x : ℕ → ℝ}
    (hx : Formula.InBox e.1 x) :
    (∀ l ∈ e.2.1, (l : ℝ) ≤ V.f.eval x) ∧ ∀ u ∈ e.2.2.1, V.f.eval x ≤ u :=
  robustOk_holds (M.ok e he) hx

end Englib.Cert

namespace Englib.Cert


/-- **The effect of input `k`**: between two points of the box that differ only in input `k`,
the formula changes by `σ (t − s)` with `σ` in the slope range of input `k`. -/
theorem RobustMargins.slope {V : VerifiedRobust} (M : RobustMargins V) {k : ℕ}
    (hk : k < V.box.size) {S : Interval ℚ} (hS : M.slopes[k]? = some (some S)) {x0 : ℕ → ℝ}
    {s t : ℝ} (hs : Formula.InBox V.box (Function.update x0 k s))
    (ht : Formula.InBox V.box (Function.update x0 k t)) :
    ∃ σ, Interval.Mem σ (Formula.toR S) ∧
      V.f.eval (Function.update x0 k t) - V.f.eval (Function.update x0 k s) = σ * (t - s) := by
  rw [M.hs, List.getElem?_map, List.getElem?_range hk] at hS
  simp only [Option.map_some, Option.some.injEq, Englib.Formula.slopeQ_eq] at hS
  exact Formula.slope_mem hs ht V.f hS

end Englib.Cert
