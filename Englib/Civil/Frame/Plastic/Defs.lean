/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Frame.Equilibrium.Defs

/-!
# Plane frames: virtual work and the static theorem of plasticity: definitions

The definitions of `Englib.Civil.Frame.Plastic` that the checker runs (see there for what they
mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib. A
motion here has rational velocities, one row `(u, w, θ)` per node.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Frame

variable {n m : Nat} (F : Frame n m) (v : Fin n → Fin 3 → Rat)

/-- Stretching of member `j` times its length, for a rational motion: the model's `stretch`
(`stretchQ_eq`). -/
def stretchQ (j : Fin m) : Rat :=
  (v (F.stop j) 0 - v (F.start j) 0) * F.dx j + (v (F.stop j) 1 - v (F.start j) 1) * F.dy j

/-- Rotation rate of the chord of member `j`, for a rational motion: the model's `chord`
(`chordQ_eq`). -/
def chordQ (j : Fin m) : Rat :=
  ((v (F.stop j) 1 - v (F.start j) 1) * F.dx j - (v (F.stop j) 0 - v (F.start j) 0) * F.dy j) /
    F.lenSq j

/-- Hinge rotation rate at the start of member `j`: the model's `hingeS`. -/
def hingeSQ (j : Fin m) : Rat := v (F.start j) 2 - F.chordQ v j

/-- Hinge rotation rate at the end of member `j`: the model's `hingeE`. -/
def hingeEQ (j : Fin m) : Rat := v (F.stop j) 2 - F.chordQ v j

/-- A rational upper bound of `√q` for `q ≥ 0`, within a relative `10⁻⁶`: with `q = a / b`,
`(⌊√(a b 10¹²)⌋ + 1) / (10⁶ b)`. The checker decides that its square is at least `q`. -/
def rootUpQ (q : Rat) : Rat :=
  ((Nat.sqrt (q.num.toNat * q.den * 1000000000000) + 1 : Nat) : Rat) / (1000000 * q.den)

/-- A rational upper bound of the dissipation of member `j` (`dissipation_le_dissUpQ`), given
`U ≥ √(lenSq j)`: `max (axial |stretch| U / lenSq) (bending (|hingeS| + |hingeE|))`. -/
def dissUpQ (c : Capacity m) (U : Rat) (j : Fin m) : Rat :=
  max (c.axial j * (F.stretchQ v j).abs * U / F.lenSq j)
    (c.bending j * ((F.hingeSQ v j).abs + (F.hingeEQ v j).abs))

/-- Work of the nodal loads `p` on the rational motion `v`: `∑ᵢ ∑ₖ pᵢₖ vᵢₖ`. -/
def workQ (p : Fin n → Fin 3 → Rat) : Rat :=
  (List.ofFn fun i => (List.ofFn fun k => p i k * v i k).sum).sum

end Frame

end Englib
