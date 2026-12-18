/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Circuits.Network
public import Englib.Electrical.Circuits.Network
public import Englib.Electrical.Circuits.Waveform

/-!
# Circuit certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedElectricCircuit.abs_current_le`.
* `Cert.VerifiedElectricCircuit.voltage_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every current is within its limit at every moment**, at any frequency `ω` where the
reactances are the given ones. -/
theorem VerifiedElectricCircuit.abs_current_le (V : VerifiedElectricCircuit)
    {t : V.circuit.toReal.State}
    (ht : V.circuit.toReal.Solves t) (j : Fin V.circuit.graph.numEdges) (ω x : ℝ) :
    |Circuit.wave ω (t.iRe j) (t.iIm j) x| ≤ V.limits.current j :=
  V.ok.toCheck.abs_current_le ht j ω x

/-- Every voltage is within its limit. -/
theorem VerifiedElectricCircuit.voltage_le (V : VerifiedElectricCircuit)
    {t : V.circuit.toReal.State}
    (ht : V.circuit.toReal.Solves t) (h1 : t.vRe V.ground = 0) (h2 : t.vIm V.ground = 0)
    (i : Fin V.n) : t.vRe i ^ 2 + t.vIm i ^ 2 ≤ (V.limits.voltage i : ℝ) ^ 2 :=
  V.ok.toCheck.voltage_le ht h1 h2 i

end Englib.Cert
