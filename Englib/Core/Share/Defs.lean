/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic

/-!
# A function mapped over an array, its equal results kept once: definitions

The definitions of `Englib.Core.Share` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section
universe u v

namespace Englib

namespace Share

variable {α : Type u} {β : Type v}

/-- One more element: the result kept for an element with the same key, if `same` says that it
serves, or a new one, which is then kept. -/
def next (same : α → α → Bool) (key : α → UInt64) (f : α → β)
    (st : Std.HashMap UInt64 (α × β) × Array β) (a : α) :
    Std.HashMap UInt64 (α × β) × Array β :=
  let new (_ : Unit) :=
    let b := f a
    (st.1.insert (key a) (a, b), st.2.push b)
  match st.1[key a]? with
  | some p => if same a p.1 then (st.1, st.2.push p.2) else new ()
  | none => new ()

/-- **`xs.map f`, with one object for the results of the elements that are the `same`**, where the
keys find them. -/
def map (same : α → α → Bool) (key : α → UInt64) (f : α → β) (xs : Array α) : Array β :=
  (xs.foldl (next same key f) (∅, Array.mkEmpty xs.size)).2

end Share

end Englib
