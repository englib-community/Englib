/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Critical speeds of a rotor: definitions

The definitions of `Englib.Mechanical.Rotor.CriticalSpeed` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

namespace Englib

namespace Rotor

variable {n : Nat}

/-- The direction of a whirl, for a rotor whose supports are the same in both planes: with the
rotation, against it, or, for any other rotor, not told apart. -/
inductive Whirl where
  /-- The shaft whirls in the direction of its rotation. -/
  | forward
  /-- The shaft whirls against its rotation. -/
  | backward
  /-- Any whirl, for a rotor whose two planes differ. -/
  | any
  deriving DecidableEq

/-- `s² M ∓ s G`, the matrix that weakens the stiffness as the square of the speed grows, for a
rotor with the same supports in both planes: minus for a forward whirl, plus for a backward one. -/
def sameN (M G : Fin n → Fin n → Rat) (s : Rat) (forward : Bool) : Fin n → Fin n → Rat :=
  fun i j => s * s * M i j - (if forward then s else -s) * G i j

/-- The block matrix `[[A, B], [C, D]]`. -/
def blocks {α : Type} (A B C D : Fin n → Fin n → α) : Fin (n + n) → Fin (n + n) → α :=
  fun i j => Fin.addCases (motive := fun _ => α)
    (fun i => Fin.addCases (motive := fun _ => α) (A i) (B i) j)
    (fun i => Fin.addCases (motive := fun _ => α) (C i) (D i) j) i

/-- `[[s² M, s G], [−s G, s² M]]`: the matrix that weakens the stiffness `[[K, 0], [0, K]]`, for any
rotor. The two halves are the real and the imaginary parts of the whirl. -/
def anyN (M G : Fin n → Fin n → Rat) (s : Rat) : Fin (n + n) → Fin (n + n) → Rat :=
  blocks (fun i j => s * s * M i j) (fun i j => s * G i j) (fun i j => -(s * G i j))
    (fun i j => s * s * M i j)

/-- `[[K, 0], [0, K]]`. -/
def twice (K : Fin n → Fin n → Rat) : Fin (n + n) → Fin (n + n) → Rat :=
  blocks K (fun _ _ => 0) (fun _ _ => 0) K

/-- The stiffness `K + x₁ A₁ + x₂ A₂ + …`. -/
def stiffQ (K : Fin n → Fin n → Rat) :
    List (Fin n → Fin n → Rat) → List Rat → Fin n → Fin n → Rat
  | A :: As, x :: xs => stiffQ (fun i j => K i j + x * A i j) As xs
  | _, _ => K

end Rotor

end Englib
