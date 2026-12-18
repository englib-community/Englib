/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.StateSpace.Defs
public import Englib.Core.MatQ.Defs

/-!
# State feedback computed with integers (fixed point): definitions

The definitions of `Englib.Control.FixedPoint` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib. The controller is
given by its parts: integer gains `gain`, `scale`, reading steps `step`, error bounds `measErr`
and `cmdErr`.

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace FixedPoint

variable {n m : Nat}

/-- The effective gain `K_q`: `scale * gain i j / step j`. Over `Rat`, the model's
`Controller.gainQ` (`gainQ'_eq`); written by hand. -/
def gainQ' (gain : Fin m → Fin n → Int) (scale : Rat) (step : Fin n → Rat) :
    Fin m → Fin n → Rat :=
  fun i j => scale * gain i j / step j

/-- The bound `δ_i` on the error of command `i`: `Σ_j |K_q ij| * measErr j + cmdErr`. Over
`Rat`, the model's `Controller.errBound` (`errBoundQ_eq`); written by hand. -/
def errBoundQ (Kq : Fin m → Fin n → Rat) (measErr : Fin n → Rat) (cmdErr : Rat) (i : Fin m) :
    Rat :=
  (List.ofFn fun j => (Kq i j).abs * measErr j).sum + cmdErr

/-- The exact loop `x⁺ = (A + B K_q) x + B w`. Over `Rat`, the model's `loop` (`loopQ_eq`);
written by hand. -/
def loopQ (A : Fin n → Fin n → Rat) (B : Fin n → Fin m → Rat) (Kq : Fin m → Fin n → Rat) :
    DLTIQ n m m :=
  ⟨MatQ.add A (MatQ.mul B Kq), B, fun _ _ => 0, fun _ _ => 0⟩

end FixedPoint

end Englib
