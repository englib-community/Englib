/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Concrete.Interaction
public import Englib.Civil.Concrete.Interaction

/-!
# Reinforced concrete interaction certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRCInteraction.axial_eq`.
* `Cert.VerifiedRCInteraction.moment_eq`.
* `Cert.VerifiedRCInteraction.strain_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.Concrete.Interaction

namespace Englib.Cert

namespace VerifiedRCInteraction

variable (V : VerifiedRCInteraction)

/-- **Each claimed `N` is the integral of the concrete stresses plus the forces of the bars.** -/
theorem axial_eq {p : RCPoint} (hp : p ∈ V.points) :
    (p.N : ℝ) = (V.sec.layers.map fun l => (l.width : ℝ) *
        ∫ d in (l.top : ℝ)..l.bottom, (V.sec.law.map (↑)).stress (p.e0 + p.k * d)).sum +
      (V.sec.bars.map fun b =>
        ((b.area * V.sec.steel.stress (p.e0 + p.k * b.depth) : ℚ) : ℝ)).sum := by
  rw [(V.valid p hp).2.1, Section.axialQ_eq]
  exact V.sec.axial_eq V.peak_pos V.exponent_pos p.e0 p.k

/-- **Each claimed `M` is the moment of the concrete stresses about the reference depth plus
that of the bars.** -/
theorem moment_eq {p : RCPoint} (hp : p ∈ V.points) :
    (p.M : ℝ) = (V.sec.layers.map fun l => (l.width : ℝ) *
        ∫ d in (l.top : ℝ)..l.bottom,
          (V.sec.law.map (↑)).stress (p.e0 + p.k * d) * (V.ref - d)).sum +
      (V.sec.bars.map fun b => ((b.area * V.sec.steel.stress (p.e0 + p.k * b.depth) *
        (V.ref - b.depth) : ℚ) : ℝ)).sum := by
  rw [(V.valid p hp).2.2, Section.momentQ_eq]
  exact V.sec.moment_eq V.peak_pos V.exponent_pos V.ref p.e0 p.k

/-- **In each plane, the concrete strain is within its limit at every depth.** -/
theorem strain_le {p : RCPoint} (hp : p ∈ V.points) {l : Layer ℚ} (hl : l ∈ V.sec.layers)
    {d : ℚ} (h0 : l.top ≤ d) (h1 : d ≤ l.bottom) : p.e0 + p.k * d ≤ V.εcu :=
  V.sec.strain_le (Section.AdmissibleQ_eq _ _ _ _ _ ▸ (V.valid p hp).1) hl h0 h1

end VerifiedRCInteraction

end Englib.Cert
