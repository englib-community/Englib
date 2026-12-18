/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.DCPowerFlow
public import Englib.Electrical.Power.DCPowerFlow

/-!
# DC power flow certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDCPowerFlow.slack_balance`.
* `Cert.VerifiedDCPowerFlow.n1Secure`.
* `Cert.VerifiedDCPowerFlow.genSecure`.
* `Cert.VerifiedDCPowerFlow.sum_redispatch`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- The slack bus balances the other injections. -/
theorem VerifiedDCPowerFlow.slack_balance (V : VerifiedDCPowerFlow) :
    V.state.slackInjection = -∑ i ∈ Finset.univ.erase V.grid.slack, V.grid.injection i := by
  have h_V_valid := V.valid
  simp only [Englib.DCGrid.State.validBQ_eq] at h_V_valid
  exact ((DCGrid.State.validB_iff _).1 h_V_valid).slack_balance

end Englib.Cert

namespace Englib.Cert


/-- A verified N−1 certificate: after any single line outage there is a valid
post-contingency state with every remaining line within its emergency limit. -/
theorem VerifiedDCPowerFlow.n1Secure (V : VerifiedDCPowerFlow) (h : V.n1 = true) :
    ∃ post, V.grid.N1Secure V.state post V.emergency := by
  have h_V_n1_spec := V.n1_spec
  simp only [Englib.DCGrid.n1SecureBQ_eq] at h_V_n1_spec
  exact (h_V_n1_spec h).imp fun _ hp => (DCGrid.n1SecureB_iff _ _ _ _).1 hp

end Englib.Cert

namespace Englib.Cert


/-- A verified generator-outage certificate: after any generator outage,
with redispatch, there is a valid power flow with every line within its
emergency limit and every remaining generator within capacity; the lost
output is exactly replaced. -/
theorem VerifiedDCPowerFlow.genSecure (V : VerifiedDCPowerFlow) (h : V.genN1 = true) :
    ∃ post, V.grid.GenSecure V.gens post V.emergency := by
  have h_V_gen_spec := V.gen_spec
  simp only [Englib.DCGrid.genSecureBQ_eq, Englib.DCGrid.shareDenQ_eq] at h_V_gen_spec
  exact (h_V_gen_spec h).2.imp fun _ hp => (DCGrid.genSecureB_iff _ _ _ _).1 hp

end Englib.Cert

namespace Englib.Cert


/-- Redispatch after any generator outage preserves the total injection. -/
theorem VerifiedDCPowerFlow.sum_redispatch (V : VerifiedDCPowerFlow) (h : V.genN1 = true)
    (k : Fin V.numGens) :
    ∑ i, DCGrid.redispatch V.gens V.grid k i = ∑ i, V.grid.injection i := by
  have h_V_gen_spec := V.gen_spec
  simp only [Englib.DCGrid.genSecureBQ_eq, Englib.DCGrid.shareDenQ_eq] at h_V_gen_spec
  exact DCGrid.sum_redispatch V.gens V.grid k ((h_V_gen_spec h).1 k)

end Englib.Cert
