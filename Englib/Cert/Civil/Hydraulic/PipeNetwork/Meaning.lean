/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Hydraulic.PipeNetwork
public import Englib.Civil.Hydraulic.PipeNetwork
public import Englib.Civil.Hydraulic.HeadLossLaw
public import Englib.Civil.Hydraulic.PipeNetwork.SteadyState
public import Englib.Core.Elementary.RatAbs

/-!
# Pipe network certificates: what they mean

The theorems about verified `pipe-network` certificates (`Englib.Cert.Civil.Hydraulic.PipeNetwork`)
that need Mathlib. The checker's network over `Rat` is the model's `PipeNetwork` once its
resistances are positive (`PipeNetworkQ.toNet`), and its balance check is the model's
(`PipeNetworkQ.State.balancedB_eq`), so the model's theorems hold for it.

## Main statements

* `Cert.pipeOk_sound`: the exact test for one pipe proves the energy equation within `tol`.
* `Cert.VerifiedPipeNetwork.energy_within`, `total_supply`, `power_balance`.
* `Cert.VerifiedPipeNetwork.service_pressure`: **the network has exactly one exact steady state,
  and the pressure limits hold in it**, when the certificate gives limits;
  `Cert.ServicePressure.some_limit`: some node has one.
-/

@[expose] public section

namespace Englib.Cert

/-- **The test is sound**: the head drop is within `tol` of the law's head loss. -/
theorem pipeOk_sound {L : HeadLossLaw} {r Q d tol lo hi : ℚ}
    (h : pipeOk L r Q d tol lo hi = true) : |(d : ℝ) - L.loss r Q| ≤ tol := by
  simp only [pipeOk, Bool.and_eq_true, decide_eq_true_eq, Rat.abs_eq_abs] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hx : (0 : ℝ) ≤ |(Q : ℝ)| := abs_nonneg _
  have hlo : (lo : ℝ) ≤ |(Q : ℝ)| ^ L.e := by
    apply HeadLossLaw.le_rpow_of_pow_le L.q_pos hx (by exact_mod_cast h0)
    exact_mod_cast h2
  have hhi : |(Q : ℝ)| ^ L.e ≤ (hi : ℝ) := by
    apply HeadLossLaw.rpow_le_of_le_pow L.q_pos hx (by exact_mod_cast h1)
    exact_mod_cast h3
  apply L.energy_of_brackets hlo hhi
  · exact_mod_cast h4
  · exact_mod_cast h5

/-- The model's network: the checker's, with its resistances positive. -/
def VerifiedPipeNetwork.N (V : VerifiedPipeNetwork) : PipeNetwork V.n ℚ :=
  V.net.toNet fun j => V.pos j (List.mem_finRange j)

/-- The model's state: the checker's. -/
def VerifiedPipeNetwork.S (V : VerifiedPipeNetwork) : V.N.State :=
  V.state.toState fun j => V.pos j (List.mem_finRange j)

/-- The verified state is balanced: continuity at every junction and reservoir heads as given. -/
theorem VerifiedPipeNetwork.balanced' (V : VerifiedPipeNetwork) : V.S.Balanced :=
  PipeNetwork.State.balanced_of_balancedB (PipeNetworkQ.State.balancedB_eq _ ▸ V.balanced)

/-- **On every pipe, the head drop is within the tolerance of the law's head loss.** -/
theorem VerifiedPipeNetwork.energy_within (V : VerifiedPipeNetwork) (j) :
    |(V.S.drop j : ℝ) - V.law.loss (V.N.resistance j) (V.S.flow j)| ≤ V.tol := by
  have h1 := pipeOk_sound (V.pipes j (List.mem_finRange j))
  have h2 : V.state.dropFast V.net.graph.edges.toArray j = V.S.drop j :=
    PipeNetwork.State.dropFast_eq V.S j
  rw [h2] at h1
  exact h1

/-- Every verified state satisfies the mass balance. -/
theorem VerifiedPipeNetwork.total_supply (V : VerifiedPipeNetwork) :
    ∑ i, V.S.supply i = ∑ i, V.N.demand i :=
  V.balanced'.total_supply

/-- Every verified state satisfies the power balance (Tellegen). -/
theorem VerifiedPipeNetwork.power_balance (V : VerifiedPipeNetwork) :
    ∑ j, V.S.flow j * V.S.drop j =
      ∑ i, V.S.head i * (V.S.supply i - V.N.demand i) :=
  V.balanced'.power_balance

/-- **What verified pressure limits mean.** The network has one, and only one, exact steady state
`(Q, H)` over `ℝ` for its demands and its head-loss law. In that state, at every node with a limit,
the pressure head `H i − z i` keeps it. The certified heads keep the limits too, and are within
`junctions × tolerance` of the exact ones. Nothing is said about other demands. -/
theorem VerifiedPipeNetwork.service_pressure (V : VerifiedPipeNetwork)
    (P : ServicePressure V.state V.tol) :
    ∃ Q H, V.N.SteadyState V.law Q H ∧ P.limits.Holds H ∧
      P.limits.Holds (fun i => V.S.head i) ∧
      (∀ i, |(V.S.head i : ℝ) - H i| ≤ V.net.junctions * V.tol) ∧
      ∀ Q' H', V.N.SteadyState V.law Q' H' → Q' = Q ∧ H' = H :=
  V.state.pressure_of_pressureB (fun j => V.pos j (List.mem_finRange j)) V.balanced'
    V.energy_within P.ok

/-- The claim on the pressure is not empty: some node has a limit. -/
theorem ServicePressure.some_limit {n : ℕ} {net : PipeNetworkQ n} {state : net.State} {tol : ℚ}
    (P : ServicePressure state tol) : ∃ i, P.limits.limited i = true := by
  have h := P.ok
  simp only [PipeNetworkQ.State.pressureB, Bool.and_eq_true] at h
  simpa using h.1.2

end Englib.Cert
