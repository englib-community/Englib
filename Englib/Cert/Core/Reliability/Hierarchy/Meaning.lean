/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Reliability.Hierarchy
public import Englib.Core.Reliability.Hierarchy

/-!
# Capacity design: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCapacityDesign.within_parts`, `Cert.VerifiedCapacityDesign.fuses_reach` (without
  `states` or `constraints`).
* `Cert.VerifiedCapacityDesign.constrained_parts` (without `states`): every protected part
  holds whatever the fuses carry up to their overstrength, among the forces that satisfy every
  constraint (all forces when there is none).
* `Cert.VerifiedCapacityDesign.states_hold` (with `states`): each state is within the
  overstrength and every protected part holds at it.
* `Cert.VerifiedCapacityDesign.groups_hold`: the parts of each amplified group hold their
  amplified demands.
-/

@[expose] public section

open Englib.Hierarchy

namespace Englib.Cert.VerifiedCapacityDesign

variable (V : VerifiedCapacityDesign)

/-- **Every protected part holds whatever the fuses carry, up to their overstrength** (a
certificate without `states` or `constraints`). -/
theorem within_parts (hs : V.states = none) (hc : V.cons = #[]) {x : Fin V.f → ℚ}
    (hx : V.D.Within x) : ∀ P ∈ V.D.parts, P.Holds x :=
  V.D.within_parts (V.ok hs hc) hx

/-- **Every protected part holds whatever the fuses carry up to their overstrength, among the
forces that satisfy every constraint** (a certificate without `states`; with no constraint,
every force within the overstrength). The constraints are the certificate's assumptions:
forces that break one are not covered. -/
theorem constrained_parts (hs : V.states = none) {x : Fin V.f → ℚ} (hx : V.D.Within x)
    (hc : ∀ C ∈ V.cons.toList, C.Holds x) : ∀ P ∈ V.D.parts, P.Holds x := by
  by_cases h0 : V.cons = #[]
  · exact V.within_parts hs h0 hx
  · exact V.D.constrained_parts (V.consOk hs h0) hx hc

/-- **The fuses can all reach their strength first**, with every protected part holding (a
certificate without `states` or `constraints`). -/
theorem fuses_reach (hs : V.states = none) (hc : V.cons = #[]) {x : Fin V.f → ℚ}
    (hx : ∀ k, (V.D.fuses k).lo ≤ x k ∧ x k ≤ (V.D.fuses k).hi) :
    ∀ P ∈ V.D.parts, P.Holds x :=
  V.D.fuses_reach (V.ok hs hc) hx

/-- **At each given state, the fuses are within their overstrength and every protected part
holds** (a certificate with `states`; only these states are covered). -/
theorem states_hold {xs : List (Fin V.f → ℚ)} (hs : V.states = some xs) :
    ∀ x ∈ xs, V.D.Within x ∧ ∀ P ∈ V.D.parts, P.Holds x :=
  V.D.states_hold (V.statesOk xs hs)

/-- **The parts of each amplified group hold their amplified demands**: `Ω` is the smallest
ratio `(R − F0) / F` over the group's fuses with `F > 0` (`Hierarchy.omegaOf_le`,
`Hierarchy.omegaOf_attained`), and every part holds
`base + min(factor · max(Ω, Ω_min), cap) · load`. -/
theorem groups_hold : ∀ G ∈ V.groups, ∃ w, G.omegaUsed = some w ∧ ∀ P ∈ G.parts,
    (∀ l ∈ P.lo, l ≤ G.demand w P) ∧ G.demand w P ≤ P.hi :=
  fun G hG => AmpGroup.okB_holds (V.groupsOk G hG)

end Englib.Cert.VerifiedCapacityDesign
