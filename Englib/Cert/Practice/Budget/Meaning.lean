/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Budget
public import Englib.Practice.Budget

/-!
# Budget certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBudget.within`.
* `Cert.VerifiedBudget.shares_fit`.
* `Cert.VerifiedBudget.nothing_missed`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every item's total is within its allocation.** -/
theorem VerifiedBudget.within (V : VerifiedBudget) {i : Fin V.n} {a : ℚ}
    (h : V.data.alloc i = some a) : V.data.total i ≤ a :=
  Budget.Tree.total_le (V.data.check_iff.1 V.ok) h

/-- **The parts' shares (allocation, or total if none) and the own value with margin fit
within the item's allocation.** -/
theorem VerifiedBudget.shares_fit (V : VerifiedBudget) {i : Fin V.n} {a : ℚ}
    (h : V.data.alloc i = some a) : V.data.weight i + V.data.childSum V.data.share i ≤ a :=
  Budget.Tree.shares_le (V.data.check_iff.1 V.ok) h

/-- **Nothing counted twice or missed**: the top items' totals add up to every item's own value
with margin. -/
theorem VerifiedBudget.nothing_missed (V : VerifiedBudget) :
    (∑ i, if V.data.parent i = none then V.data.total i else 0) = ∑ i, V.data.weight i :=
  Budget.Tree.top_sum (V.data.check_iff.1 V.ok)

end Englib.Cert
