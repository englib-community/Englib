/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Linear vibrations: natural-frequency certificates

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Linear vibrations: natural-frequency certificates -/

/-- Two unit masses, springs `1–1–1` (ground–mass–mass–ground): `K = !![2, −1; −1, 2]`,
natural `ω² = 1` and `3`. -/
def twoMass : LinearVibration (Fin 2) ℚ := ⟨1, 0, !![2, -1; -1, 2]⟩

/-- Certificate `λ = 1/2`: `K − λ M = L diag(3/2, 5/6) Lᵀ`, `M − I/2 = diag(1/2, 1/2)`. -/
def twoMassCert : LinearVibration.FreqCert (Fin 2) ℚ :=
  ⟨1/2, 1/2, 1, ![1/2, 1/2], !![1, 0; -2/3, 1], ![3/2, 5/6]⟩

theorem twoMassCert_valid : twoMassCert.Valid twoMass := by decide +kernel

/-- Hence the in-phase mode `φ = (1, 1)`, `ω² = 1`, satisfies `ω² ≥ 1/2`. -/
example : twoMassCert.lam ≤ 1 :=
  twoMassCert_valid.le_of_mode (φ := ![1, 1]) (by decide) (by decide +kernel)

/-- `λ = 2` exceeds the first `ω² = 1`: no valid factorisation exists. -/
example : ¬ (⟨2, 1/2, 1, ![1/2, 1/2], !![1, 0; -2/3, 1], ![3/2, 5/6]⟩ :
    LinearVibration.FreqCert (Fin 2) ℚ).Valid twoMass := by decide +kernel

/-- The same certificate as JSON. -/
def twoMassJson : String :=
  "{\"kind\":\"vibration-frequency\"," ++
  "\"M\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"K\":[[{\"num\":2,\"den\":1},{\"num\":-1,\"den\":1}],[{\"num\":-1,\"den\":1" ++
  "},{\"num\":2,\"den\":1}]]," ++
  "\"lambda\":{\"num\":1,\"den\":2},\"epsilon\":{\"num\":1,\"den\":2}," ++
  "\"L0\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":0,\"den\":1" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"D0\":[{\"num\":1,\"den\":2},{\"num\":1,\"den\":2}]," ++
  "\"L\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}],[{\"num\":-2,\"den\":3" ++
  "},{\"num\":1,\"den\":1}]]," ++
  "\"D\":[{\"num\":3,\"den\":2},{\"num\":5,\"den\":6}]}"

#guard (Cert.verifyFrequencyJson twoMassJson).toBool
#guard Cert.certKind twoMassJson == .ok "vibration-frequency"
#guard (Cert.verifyFrequencyJson (twoMassJson.replace "\"lambda\":{\"num\":1,\"den\":2}"
  "\"lambda\":{\"num\":2,\"den\":1}") matches .error "K - lambda·M ≠ L·diag(D)·Lᵀ")

/-! ## Two-sided frequency bound -/

/-- The trial vector `(1, 1)` of `twoMass` has Rayleigh quotient `1 = ω₁²`. -/
example : twoMassCert.lam ≤ LinearVibration.rayleigh twoMass ![1, 1] :=
  twoMassCert_valid.lam_le_rayleigh (by decide +kernel)

end Englib.Tests
