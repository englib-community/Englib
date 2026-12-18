/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.Reactor
public import Englib.Chemical.Reactor
public import Englib.Core.Elementary.Exp

/-!
# Reactor conversion certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedReactor.tanks_le`.
* `Cert.VerifiedReactor.plug_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The tanks leave at most `1 − X` of the reactant** (outlet over inlet concentration). -/
theorem VerifiedReactor.tanks_le (V : VerifiedReactor) (h : V.plug = false) :
    Reactor.tanks V.n 1 V.k V.τ ≤ 1 - V.X := by
  have := V.ok
  simp only [reactorLeft, h, Bool.false_eq_true, ite_false, tanksLeft] at this
  have this' : (1 / (1 + V.k * V.τ / V.n) ^ V.n : ℚ) ≤ 1 - V.X := this
  have c : (((1 / (1 + V.k * V.τ / V.n) ^ V.n : ℚ)) : ℝ) ≤ ((1 - V.X : ℚ) : ℝ) := by
    exact_mod_cast this'
  push_cast at c
  simpa [Reactor.tanks] using c

/-- **The tube leaves at most `1 − X` of the reactant**: every concentration `c` along the tube
that obeys the first order law, with `c 0 ≥ 0` at the inlet, has `c τ ≤ (1 − X) c 0`. -/
theorem VerifiedReactor.plug_le (V : VerifiedReactor) (h : V.plug = true) {c : ℝ → ℝ}
    (hc : Reactor.IsPlug V.k c) (h0 : 0 ≤ c 0) : c V.τ ≤ (1 - V.X) * c 0 := by
  have := V.ok
  simp only [reactorLeft, h, ite_true, plugLeft, ExpBounds.expHiQ_eq] at this
  have e := ExpBounds.le_expHi (-(V.k * V.τ))
  have b : Real.exp (-((V.k : ℝ) * V.τ)) ≤ 1 - V.X := by
    have c' : ((ExpBounds.expHi (-(V.k * V.τ)) : ℚ) : ℝ) ≤ ((1 - V.X : ℚ) : ℝ) := by
      exact_mod_cast this
    push_cast at e c'
    linarith
  rw [hc.eq V.τ, mul_comm (1 - (V.X : ℝ))]
  exact mul_le_mul_of_nonneg_left b h0

end Englib.Cert
