/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.CapacityDesign
public import Englib.Civil.Frame.CapacityDesign

/-!
# Plane frames: capacity design with demands proved from equilibrium: what a verified
certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrameCD.holds`, `Cert.VerifiedFrameCD.holds_of_equilibrium`,
  `Cert.VerifiedFrameCD.axial_fuse`.
-/

@[expose] public section

open Englib.Frame

namespace Englib.Cert.VerifiedFrameCD

variable (V : VerifiedFrameCD)

/-- **Every protected part holds**: in every state of the frame in equilibrium with the loads
(fixed node loads, the span loads, and the patterns times any factors; pinned members without
end moments), whose fuses (hinge moments, load factors, and for an axial fuse its form, which a
range of the axial force bounds: `axial_fuse`) are within their overstrength, the demand of
every protected part is within its strengths. -/
theorem holds {s : State V.n V.m} {lam : Fin V.L.nv → ℚ} (h : V.F.SpanEquilibrium V.sp s)
    (hL : Loaded V.L s lam) (hx : V.D.Within fun k => evalT s lam (V.fuseForm k)) :
    ∀ e ∈ V.D.parts.zip V.bodies, (∀ l ∈ e.1.lo, l ≤ evalT s lam e.2.2) ∧
      evalT s lam e.2.2 ≤ e.1.hi :=
  V.F.capacity_holds V.ok h hL hx

/-- **An axial fuse is within its range when the member's axial force is**: for a fuse that is
the axial force `N = -(fx dx + fy dy) / L` of a member (tension positive), if `N` lies within
`[lo, hi]` with `lo ≤ 0 ≤ hi`, so does the fuse's form (`N · L / ℓ`, `ℓ ≥ L`). -/
theorem axial_fuse {e : Fin V.f × Fin V.m × ℚ} (he : e ∈ V.axial) {nv : ℕ}
    (s : State V.n V.m) (lam : Fin nv → ℚ) {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hN : lo ≤ -(s.fx e.2.1 * V.F.dx e.2.1 + s.fy e.2.1 * V.F.dy e.2.1) /
        Real.sqrt (V.F.lenSq e.2.1) ∧
      -(s.fx e.2.1 * V.F.dx e.2.1 + s.fy e.2.1 * V.F.dy e.2.1) /
        Real.sqrt (V.F.lenSq e.2.1) ≤ hi) :
    lo ≤ (evalT s lam (V.fuseForm e.1) : ℝ) ∧ (evalT s lam (V.fuseForm e.1) : ℝ) ≤ hi := by
  obtain ⟨hf, hℓ, hpos, hL⟩ := V.axialOk e he
  rw [hf]
  exact V.F.axial_scaled s lam e.2.1 hℓ hL hpos hlo hhi hN

/-- Without span loads or pinned members, equilibrium is `SpanEquilibrium`
(`Frame.spanEquilibrium_none`): the claim of `holds` for frames loaded at their nodes only. -/
theorem holds_of_equilibrium (hsp : V.sp = Frame.Spans.none V.m) {s : State V.n V.m}
    {lam : Fin V.L.nv → ℚ} (h : V.F.Equilibrium s) (hL : Loaded V.L s lam)
    (hx : V.D.Within fun k => evalT s lam (V.fuseForm k)) :
    ∀ e ∈ V.D.parts.zip V.bodies, (∀ l ∈ e.1.lo, l ≤ evalT s lam e.2.2) ∧
      evalT s lam e.2.2 ≤ e.1.hi :=
  V.holds (hsp ▸ V.F.spanEquilibrium_none h) hL hx

/-- Every protected part has its free body. -/
theorem length_eq : V.bodies.length = V.D.parts.length :=
  V.F.capacity_length V.ok

end Englib.Cert.VerifiedFrameCD
