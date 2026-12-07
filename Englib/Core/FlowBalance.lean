/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.FlowNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators

/-!
# Flow diagrams: balance at every node, and a relief path for every vessel

A piping and instrumentation diagram (P&ID) or an HVAC duct diagram, as a graph: nodes are
sources, sinks, junctions, vessels, relief devices (safety valves, bursting discs) and places
where relieved fluid goes (a flare, a vent to air). Each line joins two nodes and is drawn in the
direction of flow; it carries a design flow. Two checks an engineer makes on the diagram:

* **balance**: at every node, what flows in equals what flows out, plus what the node takes
  (a sink) or minus what it gives (a source). Then sources give exactly what sinks take.
* **relief**: every vessel is joined to a relief device by lines with no isolation valve, the
  device is joined in the same way to a place where the fluid can go, and the relief devices so
  joined to the vessel can pass together at least the relief load given for it.

## Main definitions

* `FlowBalance.Net`: the diagram, with flows, injections, capacities and the relief data.
* `Net.open`: the lines with no isolation valve.
* `Net.flowOk`, `Net.reliefOk`: the checks (`Bool`).

## Main statements

* `Net.balance`, `Net.total`: **balance at every node**, so sources give what sinks take.
* `Net.within`: every flow goes the drawn way and is within the line's capacity.
* `Net.relief_path`, `Net.relief_capacity`: **every vessel has a relief path** and enough relief
  capacity on it.

## Implementation notes

Steady state only: nothing builds up in a vessel. The flows are those written on the diagram
(mass flows, or volume flows when the density does not change); they are not computed from
pressures. The relief path is checked as joined lines, not as a direction of flow; the relief
loads and capacities come from the designer's relief study, which is not checked here. No
standard (for example ISO 4126 or API 520/521) is transcribed.

## Tags

P&ID, HVAC, mass balance, continuity, pressure relief, graph reachability
-/

open Finset

namespace Englib

namespace FlowBalance

/-- A flow diagram: `n` nodes and the lines of `g`, each drawn from `u` to `v`. -/
structure Net where
  /-- Number of nodes. -/
  n : ℕ
  /-- The lines, each drawn from its `u` to its `v` (the direction of flow). -/
  g : FinGraph n
  /-- Design flow in each line, from `u` to `v` (kg/s or m³/h: one unit for all). -/
  q : Fin g.numEdges → ℚ
  /-- What each node gives to the network: positive for a source, negative for a sink. -/
  s : Fin n → ℚ
  /-- Largest flow a line can carry, if given. -/
  cap : Fin g.numEdges → Option ℚ
  /-- The line has an isolation valve (one that can be closed). -/
  isolable : Fin g.numEdges → Bool
  /-- The node is a vessel that needs a relief path. -/
  vessel : Fin n → Bool
  /-- The node is a relief device. -/
  relief : Fin n → Bool
  /-- The node is a place where relieved fluid can go (a flare, a vent to air). -/
  disposal : Fin n → Bool
  /-- Relief load of a vessel, from the relief study (0 if none). -/
  load : Fin n → ℚ
  /-- Relieving capacity of a relief device (same unit as `load`). -/
  capacity : Fin n → ℚ

namespace Net

variable (N : Net)

/-- The lines with no isolation valve: those that cannot be closed. -/
def «open» : FinGraph N.n :=
  ⟨(List.finRange N.g.numEdges).filterMap fun j =>
    if N.isolable j then none else some (N.g.edge j)⟩

/-- Relief device `r` is joined to a disposal place by lines that cannot be closed. -/
def vents (r : Fin N.n) : Bool :=
  N.relief r && (List.finRange N.n).any fun d => N.disposal d && N.open.reachClosure r d

/-- The relief devices that serve vessel `v`: joined to it by lines that cannot be closed, and
themselves venting. -/
def serves (v r : Fin N.n) : Bool := N.vents r && N.open.reachClosure v r

/-- Relief capacity available to vessel `v`: the sum over the devices that serve it. -/
def available (v : Fin N.n) : ℚ := ∑ r ∈ univ.filter (fun r => N.serves v r = true), N.capacity r

/-- The flow checks: balance at every node; every flow at least zero (it goes the drawn way)
and at most the capacity of its line. -/
def flowOk : Bool :=
  decide (N.g.Conserves N.q N.s) &&
    (List.finRange N.g.numEdges).all fun j =>
      decide (0 ≤ N.q j) && match N.cap j with
        | some c => decide (N.q j ≤ c)
        | none => true

/-- The relief check: every vessel is served by some relief device, and the devices that serve
it can pass at least its relief load. -/
def reliefOk : Bool :=
  (List.finRange N.n).all fun v =>
    !N.vessel v || ((List.finRange N.n).any (N.serves v) && decide (N.load v ≤ N.available v))

variable {N}

/-- **Balance at every node**: the flow out through the lines minus the flow in equals what the
node gives (positive for a source, negative for a sink, zero for a junction or a vessel). -/
theorem balance (h : N.flowOk = true) (i : Fin N.n) : N.g.netOutflow N.q i = N.s i := by
  simp only [flowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1 i

/-- **Sources give exactly what sinks take**: the injections add up to zero. -/
theorem total (h : N.flowOk = true) : ∑ i, N.s i = 0 :=
  FinGraph.Conserves.sum_eq_zero fun i => balance h i

/-- Every flow goes the drawn way, and is within the capacity of its line when one is given. -/
theorem within (h : N.flowOk = true) (j : Fin N.g.numEdges) :
    0 ≤ N.q j ∧ ∀ c, N.cap j = some c → N.q j ≤ c := by
  simp only [flowOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  have hj := h.2 j
  refine ⟨hj.1, fun c hc => ?_⟩
  have h2 := hj.2
  rw [hc] at h2
  simpa using h2

/-- A device that vents is a relief device joined to a disposal place by open lines. -/
theorem vents_spec {r : Fin N.n} (h : N.vents r = true) :
    N.relief r = true ∧ ∃ d, N.disposal d = true ∧ N.open.Reach r d := by
  simp only [vents, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and] at h
  obtain ⟨hr, d, hd, hrd⟩ := h
  exact ⟨hr, d, hd, N.open.reachClosure_sound r d hrd⟩

/-- **Every vessel has a relief path**: a relief device joined to the vessel by lines with no
isolation valve, and a disposal place joined to the device in the same way. -/
theorem relief_path (h : N.reliefOk = true) {v : Fin N.n} (hv : N.vessel v = true) :
    ∃ r d, N.relief r = true ∧ N.disposal d = true ∧ N.open.Reach v r ∧ N.open.Reach r d := by
  simp only [reliefOk, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hv' := h v
  simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true,
    List.mem_finRange, true_and] at hv'
  obtain ⟨⟨r, hr⟩, -⟩ := hv'
  simp only [serves, Bool.and_eq_true] at hr
  obtain ⟨hrel, d, hd, hrd⟩ := vents_spec hr.1
  exact ⟨r, d, hrel, hd, N.open.reachClosure_sound v r hr.2, hrd⟩

/-- **Enough relief capacity**: for every vessel, the relief load is at most the sum of the
capacities of the devices that serve it (`serves`: joined by open lines, and venting). -/
theorem relief_capacity (h : N.reliefOk = true) {v : Fin N.n} (hv : N.vessel v = true) :
    N.load v ≤ N.available v := by
  simp only [reliefOk, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hv' := h v
  simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hv'
  exact hv'.2

/-- What `serves` means: a relief device, joined to the vessel and to a disposal place by lines
with no isolation valve. -/
theorem serves_spec {v r : Fin N.n} (h : N.serves v r = true) :
    N.relief r = true ∧ N.open.Reach v r ∧ ∃ d, N.disposal d = true ∧ N.open.Reach r d := by
  simp only [serves, Bool.and_eq_true] at h
  obtain ⟨hrel, hd⟩ := vents_spec h.1
  exact ⟨hrel, N.open.reachClosure_sound v r h.2, hd⟩

end Net

end FlowBalance

end Englib
