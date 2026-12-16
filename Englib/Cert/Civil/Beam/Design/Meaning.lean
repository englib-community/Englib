/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Beam.Design
public import Englib.Civil.Beam.Design
public import Englib.Civil.Steel.Profiles

/-!
# Beam certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBeam.simple`.
* `Cert.VerifiedBeam.cantilever`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- Beam on two supports: the limits hold on the half span. -/
theorem VerifiedBeam.simple (V : VerifiedBeam) (hs : V.design.support = .simple)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.SimpleHalf (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span / 2)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.simple_ok V.ok hs hb h0 hx hy

end Englib.Cert

namespace Englib.Cert

/-- Cantilever: the limits hold on the whole span. -/
theorem VerifiedBeam.cantilever (V : VerifiedBeam) (hs : V.design.support = .cantilever)
    {v s M Q : ℝ → ℝ}
    (hb : Beam.Cantilever (V.design.modulus * V.design.inertia) V.design.span V.design.uniform
      V.design.point v s M Q) {x y : ℝ} (h0 : 0 ≤ x) (hx : x ≤ V.design.span)
    (hy : |y| ≤ V.design.fibre) :
    |Beam.bendingStress (M x) V.design.inertia y| ≤ V.design.stress ∧
      v x ≤ V.design.deflection :=
  Beam.Design.cantilever_ok V.ok hs hb h0 hx hy

end Englib.Cert
