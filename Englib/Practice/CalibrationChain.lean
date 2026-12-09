/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Practice.UncertaintyBudget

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

## Main statements

* `CalibrationChain.step_within`: **at every step with a limit, the expanded uncertainty
  `c √(s₀² + … + sₖ²)` is at most the limit.**

## Implementation notes

Independent steps, each uncertainty in the unit of the final measurement (sensitivity 1).

## Tags

calibration, traceability, measurement uncertainty, GUM
-/

namespace Englib.CalibrationChain

open Finset

/-- `s₀² + … + sₖ²`. -/
def upTo (s : ℕ → ℚ) (k : ℕ) : ℚ := ∑ j ∈ range (k + 1), s j ^ 2

/-- **The exact check**: the coverage factor is not negative, and at every step `k < n` with a
limit `L`, `L ≥ 0` and `c² upTo s k ≤ L²`. -/
def Check (n : ℕ) (s : ℕ → ℚ) (c : ℚ) (limit : ℕ → Option ℚ) : Prop :=
  0 ≤ c ∧ ∀ k ∈ List.range n, ∀ L ∈ limit k, 0 ≤ L ∧ c ^ 2 * upTo s k ≤ L ^ 2

instance (n : ℕ) (s : ℕ → ℚ) (c : ℚ) (limit : ℕ → Option ℚ) :
    Decidable (Check n s c limit) := by
  unfold Check; infer_instance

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
