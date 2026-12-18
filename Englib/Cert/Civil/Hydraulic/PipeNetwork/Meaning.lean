/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Hydraulic.PipeNetwork
public import Englib.Civil.Hydraulic.PipeNetwork
public import Englib.Civil.Hydraulic.HeadLossLaw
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

end Englib.Cert
