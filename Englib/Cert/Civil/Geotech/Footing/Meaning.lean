/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Geotech.Footing
public import Englib.Civil.Geotech.Footing

/-!
# Footing certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFooting.pressure_mem`.
* `Cert.VerifiedFooting.settlement_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The pressure is within the limit everywhere, and never negative.** -/
theorem VerifiedFooting.pressure_mem (V : VerifiedFooting) {y : ℚ}
    (hy : |y| ≤ V.footing.width / 2) :
    0 ≤ Geotech.linearPressure V.footing.load V.footing.moment V.footing.area V.footing.width y ∧
      Geotech.linearPressure V.footing.load V.footing.moment V.footing.area V.footing.width y ≤
        V.footing.pressure := Geotech.Footing.pressure_mem (V.footing.CheckQ_eq ▸ V.ok) hy

/-- **The settlement is within the limit**, if evidence bounds the stress and the stiffness of
every layer. -/
theorem VerifiedFooting.settlement_le (V : VerifiedFooting) {q E : Fin V.n → ℚ}
    (hq0 : ∀ i, 0 ≤ q i) (hq : ∀ i, q i ≤ V.footing.top) (hE : ∀ i, V.footing.stiffness i ≤ E i) :
    ∑ i, V.footing.thickness i * q i / E i ≤ V.footing.settlement :=
  Geotech.Footing.settlement_le (V.footing.CheckQ_eq ▸ V.ok) hq0 hq hE

end Englib.Cert
