/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.Laminate
public import Englib.Materials.Laminate

/-!
# What a verified `laminate` certificate means

For every load in the ranges, the deformation in balance with it exists, is unique, and gives in
every ply, at every height, a stress that meets the criterion.

## Main statements

* `Cert.VerifiedLaminate.holds`: **every ply, at every height, for every load**.
* `Cert.VerifiedLaminate.exists_unique_balanced`, `Cert.VerifiedLaminate.exists_inRange`: the
  claim is not empty.
-/

@[expose] public section

namespace Englib.Cert.VerifiedLaminate

open Englib.Laminate

variable (V : VerifiedLaminate)

/-- **For every load in the ranges, every ply meets the criterion at every height**: `n` are the
forces and moments for a unit of width, `e` the deformation in balance with them, `z` the height. -/
theorem holds {n e : Pair ℝ} (hn : V.data.InRange n) (he : Balanced V.data.layers e n)
    {p : Layer ℚ × Strength ℚ} (hp : p ∈ V.data.plies) {z : ℝ} (h1 : (p.1.z1 : ℝ) ≤ z)
    (h2 : z ≤ p.1.z2) : V.data.crit.Holds p.2 (p.1.real.stress (at_ e z)) :=
  Data.holds V.ok hn he hp h1 h2

/-- Each load has exactly one deformation in balance with it. -/
theorem exists_unique_balanced (n : Pair ℝ) : ∃! e, Balanced V.data.layers e n :=
  Data.exists_unique_balanced V.ok n

/-- Some loads are in the ranges. -/
theorem exists_inRange : ∃ n, V.data.InRange n := Data.exists_inRange V.ok

end Englib.Cert.VerifiedLaminate
