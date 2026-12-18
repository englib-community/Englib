/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.BrickError
public import Englib.Core.FiniteElement.Brick

/-!
# BrickError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBrickError.energy_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The energy of the error is at most `tol²`**: for every exact solution `u`
(`Hypercircle3.Brick.Sol`: smooth inside each brick, with the same value and flow on both sides
of every face, `u = g` on the held faces and no flow across the insulated ones; the slope may
blow up along edges, more slowly than `1/ρ`),
`Σ ∫ (a |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the bricks of the solid. -/
theorem VerifiedBrickError.energy_le (V : VerifiedBrickError) (S : V.P.Sol) :
    ∑ i ∈ Finset.range V.P.N, ∑ j ∈ Finset.range V.P.M, ∑ k ∈ Finset.range V.P.K,
      (if V.P.inside i j k then S.energy i j k else 0) ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le (Hypercircle3.Brick.facts V.ok)).trans
    (by exact_mod_cast Hypercircle3.Brick.eta2Q_eq V.P ▸ V.bound)

end Englib.Cert
