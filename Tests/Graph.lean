/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Graph connectivity (Bool checker → Prop via soundness)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Graph connectivity (Bool checker → Prop via soundness) -/

/-- A triangle on 3 vertices. -/
def tri : FinGraph 3 :=
  ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨0, 2, by decide⟩]⟩

example : tri.Connected :=
  tri.connected_of_connectedFrom (tri.connectedFromB_sound 0 (by decide))

/-- Two disjoint vertices are *not* reported connected. -/
example : (⟨[]⟩ : FinGraph 2).connectedFromB 0 = false := by decide

/-- Connectivity is decidable, in both directions. -/
example : tri.Connected := by decide +kernel
example : ¬ (⟨[]⟩ : FinGraph 2).Connected := by decide +kernel
example : (⟨[]⟩ : FinGraph 0).Connected := by decide +kernel

/-! ## Potentials, walks and bounded disturbances -/

/-- A countdown `x ↦ x − 3` that runs while `x > 0` from `10`: the ranking
bound gives `(n − 1) · 3 < 10` for any `n` iterations. -/
example (n : ℕ) (hn : 1 ≤ n) (h : ∀ k < n, 0 < (fun x : ℤ => x - 3)^[k] 10) :
    ((n - 1 : ℕ) : ℤ) * 3 < 10 :=
  Potential.ranking_bound (fun x : ℤ => x - 3) (fun x => 0 < x) id 3 (fun _ _ => le_rfl)
    (fun _ hx => hx) 10 n hn h

/-- Edge `0 → 1` of `tri`. -/
def triE0 : Fin tri.numEdges := ⟨0, by decide⟩

/-- Edge `1 → 2` of `tri`. -/
def triE1 : Fin tri.numEdges := ⟨1, by decide⟩

/-- The edges `0 → 1 → 2` of `tri` form a walk from `0` to `2`. -/
example : tri.IsWalk 0 2 [triE0, triE1] := by decide

/-- Taken in the other order they do not. -/
example : ¬ tri.IsWalk 0 2 [triE1, triE0] := by decide

/-- Weak duality: unit edge costs are at most the drops of `π = (2, 1, 0)`, so
the walk `0 → 1 → 2` costs at most `π 0 − π 2 = 2`. -/
example : ([triE0, triE1].map fun _ => (1 : ℤ)).sum ≤ 2 - 0 :=
  FinGraph.IsWalk.cost_le (a := 0) (b := 2) (by decide) (fun _ => 1) ![2, 1, 0] (by decide)

end Englib.Tests
