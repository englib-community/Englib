/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Optimization.LinearRange
public import Englib.Core.Optimization.LinearRange

/-!
# Linear ranges: what a verified certificate means

The theorem about verified certificates that needs Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLinearRange.sound`: the claimed ranges hold wherever the other rows are met.
-/

@[expose] public section

open Englib.Cert Englib.LinearRange

namespace Englib.Cert

/-- **The ranges hold.** Take any values of the unknowns that meet every row other than the one a
claim leaves out. Then the expression of the claim is at least its lower bound and at most its
upper bound. -/
theorem VerifiedLinearRange.sound (W : VerifiedLinearRange) {c : LinearRangeClaim}
    (hc : c ∈ W.claims) (x : Nat → Rat)
    (hx : ∀ i, c.without ≠ some i → ∀ r, W.rows[i]? = some r →
      r.admits (value x r.terms) = true) :
    (∀ b l, c.low = some (b, l) → b ≤ value x c.target) ∧
    (∀ b l, c.high = some (b, l) → value x c.target ≤ b) := by
  have h := W.valid c hc
  unfold LinearRangeClaim.ok at h
  rw [Bool.and_eq_true] at h
  have avoid : ∀ l : List (Nat × Rat), c.avoids l = true → ∀ p ∈ l, ∀ r,
      W.rows[p.1]? = some r → r.admits (value x r.terms) = true := fun l hl p hp r hr =>
    hx p.1 (by simpa [LinearRangeClaim.avoids] using List.all_eq_true.mp hl p hp) r hr
  constructor
  · intro b l hl
    have h1 := h.1
    rw [hl] at h1
    simp only [Bool.and_eq_true] at h1
    exact atLeast_sound x h1.2 (avoid l h1.1)
  · intro b l hl
    have h2 := h.2
    rw [hl] at h2
    simp only [Bool.and_eq_true] at h2
    have := atLeast_sound x h2.2 fun p hp r hr => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact avoid l h2.1 q hq r hr
    rw [value_negate] at this
    exact neg_le_neg_iff.mp this

end Englib.Cert
