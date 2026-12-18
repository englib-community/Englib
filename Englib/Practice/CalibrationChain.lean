/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.CalibrationChain.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Practice.UncertaintyBudget

/-!
# Calibration chains

A workshop gauge is calibrated against a better gauge, which was calibrated against a better one
still, up to a national standard. Each step adds its own uncertainty `sᵢ` (one standard
deviation). Independent steps add up in squares: after step `k`, the standard uncertainty is
`√(s₀² + … + sₖ²)`. With a coverage factor `c` (2 for about 95%), the expanded uncertainty at
step `k` is `c √(s₀² + … + sₖ²)`.

A step may have a limit: the instrument at that step must be known to within it.

## Main definitions

* `CalibrationChain.upTo s k`: `s₀² + … + sₖ²`.
* `CalibrationChain.Check`: at every step with a limit, `c² (s₀² + … + sₖ²) ≤ limit²`.
* `CalibrationChain.checkB`: the same check as one pass with a running total
  (`check_of_checkB`).

## Main statements

* `CalibrationChain.step_within`: **at every step with a limit, the expanded uncertainty
  `c √(s₀² + … + sₖ²)` is at most the limit.**

## Implementation notes

Independent steps, each uncertainty in the unit of the final measurement (sensitivity 1).

## Tags

calibration, traceability, measurement uncertainty, GUM

## Summary

- Contents: calibration chains, from a reference standard down
- Results: **each step within its limit**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.CalibrationChain

open Finset

/-- `s₀² + … + sₖ²`. -/
def upTo (s : ℕ → ℚ) (k : ℕ) : ℚ := ∑ j ∈ range (k + 1), s j ^ 2

/-- The checker's `upToQ` (over `ℚ`, in `Defs`) is `upTo`. -/
theorem upToQ_eq (s : ℕ → ℚ) (k : ℕ) :
    upToQ s k = upTo s k := by simp only [upToQ, upTo, Fin.sum_ofFn, Finset.sum_range]

/-- **The exact check**: the coverage factor is not negative, and at every step `k < n` with a
limit `L`, `L ≥ 0` and `c² upTo s k ≤ L²`. -/
def Check (n : ℕ) (s : ℕ → ℚ) (c : ℚ) (limit : ℕ → Option ℚ) : Prop :=
  0 ≤ c ∧ ∀ k ∈ List.range n, ∀ L ∈ limit k, 0 ≤ L ∧ c ^ 2 * upTo s k ≤ L ^ 2

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq (n : ℕ) (s : ℕ → ℚ) (c : ℚ) (limit : ℕ → Option ℚ) :
    CheckQ n s c limit = Check n s c limit :=
  by simp only [CheckQ, Check, Englib.CalibrationChain.upToQ_eq]

instance (n : ℕ) (s : ℕ → ℚ) (c : ℚ) (limit : ℕ → Option ℚ) :
    Decidable (Check n s c limit) := by
  unfold Check; infer_instance

/-- A running total checked step by step is `upTo`. -/
theorem acc_eq {n : ℕ} {s : ℕ → ℚ} {acc : ℕ → ℚ}
    (h : ∀ k < n, acc k = (if k = 0 then 0 else acc (k - 1)) + s k ^ 2) :
    ∀ k < n, acc k = upTo s k := by
  intro k
  induction k with
  | zero => intro hk; simp [h 0 hk, upTo]
  | succ k ih =>
    intro hk
    rw [h (k + 1) hk, ite_eq_right (by omega), show k + 1 - 1 = k by omega, ih (by omega), upTo,
      upTo, Finset.sum_range_succ _ (k + 1)]

/-- **The loop is sound**: when it says yes, the check holds. -/
theorem check_of_checkB {n : ℕ} {s : ℕ → ℚ} {c : ℚ} {limit : ℕ → Option ℚ} {acc : ℕ → ℚ}
    (h : checkB n s c limit acc = true) : Check n s c limit := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Option.all_eq_true] at h
  obtain ⟨hc, hall⟩ := h
  have hacc := acc_eq (n := n) (s := s) (acc := acc) fun k hk => (hall k hk).1
  refine ⟨hc, fun k hk L hL => ?_⟩
  have hk' := List.mem_range.1 hk
  obtain ⟨h0, hle⟩ := (hall k hk').2 L hL
  exact ⟨h0, by rw [← hacc k hk']; exact hle⟩

/-- **At every step with a limit, the expanded uncertainty is at most the limit.** -/
theorem step_within {n : ℕ} {s : ℕ → ℚ} {c : ℚ} {limit : ℕ → Option ℚ}
    (h : Check n s c limit) {k : ℕ} (hk : k < n) {L : ℚ} (hL : limit k = some L) :
    (c : ℝ) * Real.sqrt (upTo s k) ≤ L := by
  obtain ⟨hc, hall⟩ := h
  obtain ⟨hL0, hle⟩ := hall k (List.mem_range.2 hk) L (by rw [hL]; rfl)
  have hb : UncertaintyBudget.Check (n := k + 1) (fun _ => 1) (fun j => s j) c L :=
    ⟨hc, hL0, by
      simpa [UncertaintyBudget.sumSq, upTo, Finset.sum_range, one_mul] using hle⟩
  have := UncertaintyBudget.expanded_le hb
  simpa [UncertaintyBudget.sumSq, upTo, Finset.sum_range, one_mul] using this

end Englib.CalibrationChain
