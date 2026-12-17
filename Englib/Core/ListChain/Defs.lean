/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Chains in a list: definitions

The definitions of `Englib.Core.ListChain` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- Whether each element of `l` is related by `R` to the next one (`true` for fewer than two
elements): `List.IsChain` as a test, which the checker runs without Mathlib (`isChainB_iff`). -/
def isChainB {α : Type} (R : α → α → Bool) : List α → Bool
  | a :: b :: rest => R a b && isChainB R (b :: rest)
  | _ => true

end Englib
