/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Cable.VoltageDrop
public import Englib.Electrical.Cable.VoltageDrop

/-!
# Cable certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCables.within`.
* `Cert.VerifiedCables.area_ok`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every circuit is within its limit**, also for any shorter length or smaller current. -/
theorem VerifiedCables.within (V : VerifiedCables) (i : Fin V.n) {L I : ℚ} (hL : 0 ≤ L)
    (hI : 0 ≤ I) (hL' : L ≤ V.L i) (hI' : I ≤ V.I i) :
    VoltageDrop.drop (V.ρ i) L I (V.A i) ≤ V.U i := by
  obtain ⟨hρ, hA, h⟩ := V.ok i
  refine le_trans ?_ h
  unfold VoltageDrop.drop
  apply div_le_div_of_nonneg_right _ hA.le
  have := mul_le_mul hL' hI' hI (hL.trans hL')
  nlinarith [mul_le_mul_of_nonneg_right this hρ]

end Englib.Cert

namespace Englib.Cert

/-- Every section is at least the smallest one allowed. -/
theorem VerifiedCables.area_ok (V : VerifiedCables) (i : Fin V.n) (hU : 0 < V.U i) :
    VoltageDrop.minSection (V.ρ i) (V.L i) (V.I i) (V.U i) ≤ V.A i :=
  (VoltageDrop.drop_le_iff (V.ok i).2.1 hU).1 (V.ok i).2.2

end Englib.Cert
