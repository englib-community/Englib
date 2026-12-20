/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.StateMachine
public import Englib.Core.StateMachine

/-!
# State machines: what a verified certificate means

The theorems about verified `state-machine` certificates, apart from the checker so that the
checker runs without them.

## Main statements

* `Cert.VerifiedStateMachine.deterministic`, `Cert.VerifiedStateMachine.no_deadlock`,
  `Cert.VerifiedStateMachine.reachable`.
-/

@[expose] public section

namespace Englib.Cert

open Englib.StateMachine Englib.StateMachine.Machine

/-- **Deterministic**, if claimed: no values within range enable two transitions that leave one
state on one event. -/
theorem VerifiedStateMachine.deterministic (V : VerifiedStateMachine) (h : V.det = true)
    {i j : Nat} (hi : i < V.M.trans.size) (hj : j < V.M.trans.size) (hne : i ≠ j)
    (hk : (V.M.tr i).src = (V.M.tr j).src ∧ (V.M.tr i).ev = (V.M.tr j).ev) {v : Array Int}
    (hv : V.M.valid v = true) (h₁ : V.M.enabled (V.M.tr i) v = true)
    (h₂ : V.M.enabled (V.M.tr j) v = true) : False :=
  deterministic_sound (V.okDet h) hi hj hne hk hv h₁ h₂

/-- **No deadlock**, if claimed: in every state that is not final, all values within range
enable some transition leaving it. -/
theorem VerifiedStateMachine.no_deadlock (V : VerifiedStateMachine) (h : V.live = true)
    {s : Nat} (hs : s < V.M.nS) (hf : V.final s = false) {v : Array Int}
    (hv : V.M.valid v = true) :
    ∃ i < V.M.trans.size, (V.M.tr i).src = s ∧ V.M.enabled (V.M.tr i) v = true :=
  Machine.no_deadlock (V.okLive h s hs hf) hv

/-- **Every state reachable**, if claimed: some run from the initial state and values reaches
it, with values within range throughout. -/
theorem VerifiedStateMachine.reachable (V : VerifiedStateMachine) (h : V.reach = true) {s : Nat}
    (hs : s < V.M.nS) : ∃ v, Reachable V.M s v :=
  all_reachable (V.okReach h) hs

end Englib.Cert
