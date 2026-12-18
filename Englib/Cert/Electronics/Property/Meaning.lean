/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Property
public import Englib.Electronics.Property

/-!
# Logic-property certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLogicProperty.always`.
* `Cert.VerifiedLogicProperty.reached`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every property net is 1 at every clock step after reset**, for every input sequence. -/
theorem VerifiedLogicProperty.always (V : VerifiedLogicProperty) {x w : ℕ → ℕ → Bool}
    (hw : V.C.Steps x w) (h0 : ∀ j < V.C.nFF, w 0 (V.C.nIn + j) = V.reset.getD j false) :
    ∀ t, ∀ p ∈ V.props, w t p = true := by
  rcases V.okP with h | h
  · intro t p hp; rw [h] at hp; simp at hp
  · exact Netlist.prop_holds h hw h0

/-- **Each cover is reached**: its inputs give a run from reset in which its net is 1 at the
last step. -/
theorem VerifiedLogicProperty.reached (V : VerifiedLogicProperty) {cv : List (List Bool) × ℕ}
    (h : cv ∈ V.covers) :
    Netlist.Run V.C V.reset cv.1 (Netlist.trace V.C V.reset cv.1) ∧
      ∃ a, (Netlist.trace V.C V.reset cv.1).getLast? = some a ∧ a.getD cv.2 false = true :=
  Netlist.cover_reached (V.okC cv h)

end Englib.Cert
