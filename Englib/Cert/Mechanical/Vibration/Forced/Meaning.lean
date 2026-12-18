/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Vibration.Forced
public import Englib.Mechanical.Vibration.Forced

/-!
# Forced-vibration certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedForced.isForcedSolution`.
* `Cert.VerifiedForced.abs_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The system of a verified certificate, as Mathlib matrices. -/
abbrev VerifiedForced.sys (V : VerifiedForced) : LinearVibration (Fin V.n) ℚ := ⟨V.M, V.C, V.K⟩

/-- The certificate's check, in the model's words. -/
theorem VerifiedForced.valid' (V : VerifiedForced) : V.cert.Valid V.sys :=
  (LinearVibration.HarmonicCert.ValidQ_iff _ _ _ _).1 V.valid

/-- The response of a verified certificate solves the forced equation of
motion (with the rational data cast to `ℝ`). -/
theorem VerifiedForced.isForcedSolution (V : VerifiedForced) :
    LinearVibration.IsForcedSolution
      ⟨V.sys.M.map (Rat.cast : ℚ → ℝ), V.sys.C.map Rat.cast, V.sys.K.map Rat.cast⟩
      (fun i => (V.cert.F i : ℝ)) V.cert.Ω
      (LinearVibration.harmonic (fun i => (V.cert.a i : ℝ)) (fun i => (V.cert.b i : ℝ)) V.cert.Ω)
      (LinearVibration.harmonicVel (fun i => (V.cert.a i : ℝ)) (fun i => (V.cert.b i : ℝ))
        V.cert.Ω) :=
  V.valid'.map_rat.isForcedSolution

/-- Every displacement component stays within its limit at all times. -/
theorem VerifiedForced.abs_le (V : VerifiedForced) (t : ℝ) (i : Fin V.n) :
    |LinearVibration.harmonic (fun i => (V.cert.a i : ℝ)) (fun i => (V.cert.b i : ℝ))
      V.cert.Ω t i| ≤ V.cert.A i :=
  V.valid'.map_rat.abs_le t i

end Englib.Cert
