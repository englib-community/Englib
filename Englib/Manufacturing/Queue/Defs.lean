/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Waiting lines: definitions

The definitions of `Englib.Manufacturing.Queue` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401404`
-/

@[expose] public section

namespace Englib

namespace Queue

/-- Line with few places. -/
structure Line where
  /-- Largest arrival rate. -/
  arrive : Rat
  /-- Smallest service rate. -/
  serve : Rat
  /-- Places, the one being served included. -/
  places : Nat
  /-- Largest allowed share of customers lost. -/
  lost : Rat

namespace Line

variable (c : Line)

/-- Load. -/
def load : Rat := c.arrive / c.serve

variable {c}

end Line

end Queue

end Englib

namespace Englib

namespace Queue

namespace Line

variable (c : Line)

/-- Share of customers lost. Over `Rat`, the model's `share` (`shareQ_eq`). -/
def shareQ : Rat :=
  c.load ^ c.places / (List.ofFn fun (j : Fin (c.places + 1)) => (fun k : Nat => c.load ^ k) j).sum

/-- **Exact check.** Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop := 0 ≤ c.arrive ∧ 0 < c.serve ∧ c.shareQ ≤ c.lost

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ; infer_instance

variable {c}

end Line

end Queue

end Englib
