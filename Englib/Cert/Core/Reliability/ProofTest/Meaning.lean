/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Reliability.ProofTest
public import Englib.Core.Reliability.ProofTest

/-!
# Demand failure probabilities: what a verified certificate means

`Englib.ProofTest.Group.average_le` and `Group.le_average` say how the bounds of a group relate to
the probability of its being down; here are the claims about the whole function.

## Main statements

* `Cert.VerifiedProofTest.sum_average_le`, `Cert.VerifiedProofTest.exists_lt_average`.
-/

@[expose] public section

open MeasureTheory Englib.ProofTest

namespace Englib.Cert

/-- **The function is down with an average probability of at most `atMost`.** `A g` is the average
probability that group `g` is down, at most `g.upper` by `Group.average_le`; the function is down
only if some group is, so the sum of the averages bounds its own, however the groups depend on
each other. -/
theorem VerifiedProofTest.sum_average_le (W : VerifiedProofTest) {a : ℚ}
    (h : W.claim = .atMost a) (A : Group → ℝ) (hA : ∀ g ∈ W.groups, A g ≤ g.upper) :
    (W.groups.map A).sum ≤ a := by
  have claim := W.holds
  rw [h] at claim
  have cast : ∀ l : List Group, (l.map fun g => (g.upper : ℝ)).sum = (upperAll l : ℝ) := by
    intro l
    induction l with
    | nil => simp [upperAll]
    | cons g l ih => simp [upperAll, ih]
  exact le_trans (List.sum_le_sum hA) (by rw [cast]; exact_mod_cast claim)

/-- **Or it is above `moreThan`**: one group alone is, whatever the others do. `A g` is the average
probability that group `g` is down, at least `g.lower` by `Group.le_average`. -/
theorem VerifiedProofTest.exists_lt_average (W : VerifiedProofTest) {a : ℚ}
    (h : W.claim = .moreThan a) (A : Group → ℝ) (hA : ∀ g ∈ W.groups, (g.lower : ℝ) ≤ A g) :
    ∃ g ∈ W.groups, (a : ℝ) < A g := by
  have claim := W.holds
  rw [h] at claim
  obtain ⟨g, hg, hlt⟩ := claim
  exact ⟨g, hg, lt_of_lt_of_le (by exact_mod_cast hlt) (hA g hg)⟩

end Englib.Cert
