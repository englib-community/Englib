/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.MatQ.Defs
public import Englib.Core.Dynamics.Lyapunov.Continuous.Defs
public import Englib.Core.Dynamics.StateSpace.Defs
public import Englib.Core.Dynamics.Lyapunov.SOS.Defs

/-!
# Feedback linearization: a nonlinear system made exactly linear: definitions

The definitions of `Englib.Control.FeedbackLinearization` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace MvPoly

/-- The variable `x_i` as a polynomial. -/
def var (i : Nat) : MvPoly := [(1, unitExp i 1)]

end MvPoly

open MvPoly

/-- A polynomial system `ẋ = f(x) + g(x) u` with `n` states and `m` commands, a feedback
`u = α(x) + β(x) v` and `r` new coordinates `z = T(x)`, claimed to give `ż = A z + B v`. -/
structure LinearizingFeedback (n m r : Nat) where
  /-- The drift `f`, one polynomial per state. -/
  f : Fin n → MvPoly
  /-- The input fields: `g i j` multiplies command `j` in the equation of state `i`. -/
  g : Fin n → Fin m → MvPoly
  /-- The cancelling part of the feedback. -/
  α : Fin m → MvPoly
  /-- The scaling of the new input. -/
  β : Fin m → Fin m → MvPoly
  /-- The new coordinates. -/
  T : Fin r → MvPoly
  /-- The linear dynamics claimed for `z` (`Am` in the model, as a Mathlib matrix). -/
  A : Fin r → Fin r → Rat
  /-- The input matrix claimed for `z` (`Bm` in the model). -/
  B : Fin r → Fin m → Rat

namespace LinearizingFeedback

variable {n m r : Nat} (c : LinearizingFeedback n m r)

/-- Command `j` of the feedback, a polynomial in `x` and the new inputs `v_k = x_{n+k}`. -/
def command (j : Fin m) : MvPoly :=
  add (c.α j) ((List.finRange m).flatMap fun k => mul (c.β j k) (var (n + k.val)))

/-- The closed-loop field of state `i`: `f_i + Σ_j g_ij · command_j`. -/
def field (i : Fin n) : MvPoly :=
  add (c.f i) ((List.finRange m).flatMap fun j => mul (c.g i j) (c.command j))

/-- The claimed derivative of coordinate `l`: `Σ A_{l l'} T_{l'} + Σ B_{l k} v_k`. -/
def target (l : Fin r) : MvPoly :=
  add ((List.finRange r).flatMap fun l' => smul (c.A l l') (c.T l'))
    ((List.finRange m).flatMap fun k => smul (c.B l k) (var (n + k.val)))

/-- Validity: every polynomial of the system, the feedback and the coordinates uses only the
state variables, and `∇T_l · field = target_l` as polynomials, for every `l`. -/
def Valid : Prop :=
  (∀ i, maxLen (c.f i) ≤ n) ∧ (∀ i j, maxLen (c.g i j) ≤ n) ∧ (∀ j, maxLen (c.α j) ≤ n) ∧
    (∀ j k, maxLen (c.β j k) ≤ n) ∧ (∀ l, maxLen (c.T l) ≤ n) ∧
    ∀ l, eqv (lie (c.T l) c.field) (c.target l) = true

instance : Decidable c.Valid := by unfold Valid; infer_instance

end LinearizingFeedback

end Englib
