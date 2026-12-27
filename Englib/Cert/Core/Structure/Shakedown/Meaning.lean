/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Structure.Shakedown
public import Englib.Core.Structure.Shakedown.Discrete

/-!
# Shakedown certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedShakedown.work_le`.
* `Cert.VerifiedShakedown.keeps_yielding`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.Shakedown Matrix

namespace Englib.Cert

variable (V : VerifiedShakedown)

/-- The histories of the structure of a certificate under `g` times its range of loads, in real
time, with the strength `Y`. -/
abbrev VerifiedShakedown.Life (g : ℝ) (Y : Set (Idx V.el → ℝ)) :=
  History (equilibrium V.el V.d) (flexibility V.el) Y
    (convexHull ℝ (Set.range fun i : Fin V.cs.length => g • V.cs[i].real V.d))

/-- **What `shakes-down` proves**: in every history whose loads stay in `required` times the
polytope of the corners, in any order and for any time, the total plastic work is at most the bound
that the checker shows. The strength may be any convex set that contains the limits given. -/
theorem VerifiedShakedown.work_le {f ρ safe above up}
    (_h : V.result = .settles f ρ safe above up) {Y : Set (Idx V.el → ℝ)} (hY : Convex ℝ Y)
    (hsub : Strength V.el ⊆ Y) (H : V.Life V.g Y) {t : ℝ} (ht : 0 ≤ t) :
    H.work t ≤ workBoundQ V.el f V.g ρ :=
  shakes_down V.partsOK V.cornersOK safe V.pos above hY hsub H ht

/-- **What a mechanism proves**: for every load factor `γ` above its bound, in every history that
comes back to `γ` times each corner after any time, the plastic strain changes again after any time.
For the verdict `no-shakedown` this holds at `required`, which is above the bound. -/
theorem VerifiedShakedown.keeps_yielding (m : ShakedownMechanism V.el V.cs) {γ : ℝ}
    (hγ : (upperQ V.el m.steps : ℝ) < γ) {Y : Set (Idx V.el → ℝ)} (hY : Y ⊆ Strength V.el)
    {P : Set (Load (Fin V.d) (Idx V.el))}
    (H : History (equilibrium V.el V.d) (flexibility V.el) Y P)
    (again : ∀ T, ∀ c ∈ V.cs, ∃ t, T ≤ t ∧ H.load t = γ • c.real V.d) {T : ℝ} (hT : 0 ≤ T) :
    ∃ t, T ≤ t ∧ H.e t ≠ H.e T := by
  have hmem : ∀ c ∈ m.steps, c.1 ∈ V.cs := fun c hc => m.same ▸ List.mem_map_of_mem hc
  exact Shakedown.keeps_yielding V.partsOK (fun c hc => V.cornersOK _ (hmem c hc)) m.ok hγ hY H
    (fun T i => again T _ (hmem _ (List.getElem_mem _))) hT

end Englib.Cert
