/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Hydraulic.PipeNetwork
public import Englib.Civil.Hydraulic.HeadLossLaw

/-!
# Pipe network certificates (JSON)

A `pipe-network` certificate describes a water distribution network and a
claimed steady state:

```json
{ "kind": "pipe-network",
  "pipes": [{"u": 0, "v": 1, "resistance": {...}}, ...],
  "reservoirs": [{"node": 0, "head": {...}}, ...],
  "demands": [...], "flows": [...], "heads": [...], "tolerance": {...},
  "law": {"name": "hazen-williams", "version": 1} }
```

`law` (optional, default `quadratic` version 1, `r Q |Q|`) names the head-loss law
(`HeadLossLaw`): `quadratic` 1 or `hazen-williams` 1 (`r Q |Q| ^ 0.852`).

The number of nodes `n` is the length of `heads`; `demands` has `n` entries
and `flows` one per pipe. The checker verifies continuity at every junction
exactly, the reservoir heads, and `|H u − H v − h(Q)| ≤ tolerance` on
every pipe, where `h` is the law's head loss. For a power that is not a fraction (such as
`|Q| ^ 0.852`), the checker finds two fractions around it and checks them with whole powers.

## Main definitions

* `Cert.PipeNetworkLit`, `Cert.PipeLit`, `Cert.ReservoirLit`: the raw schema.
* `Cert.VerifiedPipeNetwork`: the parsed network, state and law, with **proofs** of the
  balance and of the energy on every pipe (over `ℝ`).
* `Cert.verifyPipeNetwork`, `Cert.verifyPipeNetworkJson`.

## Main statements

* `Cert.VerifiedPipeNetwork.total_supply`,
  `Cert.VerifiedPipeNetwork.power_balance`: the balance laws hold for every
  verified state.
* `Cert.VerifiedPipeNetwork.energy`: on every pipe, the head drop is within the tolerance of
  the law's head loss.

## Tags

certificate, pipe network, hydraulics, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A pipe: endpoints and resistance. -/
structure PipeLit where
  /-- Upstream end (flow orientation). -/
  u : Nat
  /-- Downstream end. -/
  v : Nat
  /-- Resistance `r > 0` (head loss `r Q |Q|`). -/
  resistance : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A reservoir: node and fixed head. -/
structure ReservoirLit where
  /-- Node index. -/
  node : Nat
  /-- Hydraulic head. -/
  head : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) pipe network certificate. -/
structure PipeNetworkLit where
  /-- Must be `"pipe-network"`. -/
  kind : String
  /-- Pipes. -/
  pipes : Array PipeLit
  /-- Reservoirs (at least one). -/
  reservoirs : Array ReservoirLit
  /-- Demand at each node. -/
  demands : Array RatLit
  /-- Claimed flow in each pipe. -/
  flows : Array RatLit
  /-- Claimed head at each node. -/
  heads : Array RatLit
  /-- Energy tolerance per pipe. -/
  tolerance : RatLit
  /-- The head-loss law (default `quadratic` version 1). -/
  law : Option LawLit := none
  deriving FromJson, ToJson, Repr

/-- A verified pipe network state. -/
structure VerifiedPipeNetwork where
  /-- Number of nodes. -/
  n : ℕ
  /-- The network. -/
  net : PipeNetwork n ℚ
  /-- The state. -/
  state : net.State
  /-- The certified tolerance. -/
  tol : ℚ
  /-- The head-loss law. -/
  law : HeadLossLaw
  /-- **Proof**: continuity and reservoir heads. -/
  balanced : state.Balanced
  /-- **Proof**: on every pipe, the head drop is within `tol` of the law's head loss. -/
  energy : ∀ j, |(state.drop j : ℝ) - law.loss (net.resistance j) (state.flow j)| ≤ tol

/-- **On every pipe, the head drop is within the tolerance of the law's head loss.** -/
theorem VerifiedPipeNetwork.energy_within (V : VerifiedPipeNetwork) (j) :
    |(V.state.drop j : ℝ) - V.law.loss (V.net.resistance j) (V.state.flow j)| ≤ V.tol :=
  V.energy j

/-- Every verified state satisfies the mass balance. -/
theorem VerifiedPipeNetwork.total_supply (V : VerifiedPipeNetwork) :
    ∑ i, V.state.supply i = ∑ i, V.net.demand i :=
  V.balanced.total_supply

/-- Every verified state satisfies the power balance (Tellegen). -/
theorem VerifiedPipeNetwork.power_balance (V : VerifiedPipeNetwork) :
    ∑ j, V.state.flow j * V.state.drop j =
      ∑ i, V.state.head i * (V.state.supply i - V.net.demand i) :=
  V.balanced.power_balance

section Parse

/-- **The exact test for one pipe.** `lo` and `hi` are fractions around `|Q| ^ (p / q)`, checked
with whole powers, and the head drop `d` is within `tol` of `r Q lo` and of `r Q hi`. -/
def pipeOk (L : HeadLossLaw) (r Q d tol lo hi : ℚ) : Bool :=
  decide (0 ≤ lo) && decide (0 ≤ hi) && decide (lo ^ L.q ≤ |Q| ^ L.p) &&
    decide (|Q| ^ L.p ≤ hi ^ L.q) && decide (|d - r * Q * lo| ≤ tol) &&
    decide (|d - r * Q * hi| ≤ tol)

/-- **The test is sound**: the head drop is within `tol` of the law's head loss. -/
theorem pipeOk_sound {L : HeadLossLaw} {r Q d tol lo hi : ℚ}
    (h : pipeOk L r Q d tol lo hi = true) : |(d : ℝ) - L.loss r Q| ≤ tol := by
  simp only [pipeOk, Bool.and_eq_true, decide_eq_true_eq] at h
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

/-- A rational close to the float `f ≥ 0` (untrusted; about 12 significant digits). -/
def ratOfFloat (f : Float) : ℚ :=
  if f ≤ 0 || f.isNaN || f.isInf then 0 else
  let k : ℕ := (12 - f.log10.floor).toUInt64.toNat
  ((f * (10 : Float) ^ k.toFloat).floor.toUInt64.toNat : ℚ) / 10 ^ k

/-- Fractions `lo ≤ x ^ (p / q) ≤ hi` for `x ≥ 0` (untrusted search; the test checks them). -/
def powBrackets (L : HeadLossLaw) (x : ℚ) : ℚ × ℚ := Id.run do
  if L.q = 1 then return (x ^ L.p, x ^ L.p)
  let target := x ^ L.p
  let f := (Float.ofInt x.num / Float.ofNat x.den) ^ (L.p.toFloat / L.q.toFloat)
  let y := ratOfFloat f
  let slack : ℚ := 1 / 10 ^ 11
  let mut lo := y * (1 - slack)
  let mut hi := y * (1 + slack) + slack
  for _ in [0:8] do
    if lo ^ L.q ≤ target then break
    lo := lo * (1 - slack * 1000)
  for _ in [0:8] do
    if target ≤ hi ^ L.q then break
    hi := hi * (1 + slack * 1000) + slack
  -- always-valid fallbacks
  unless lo ^ L.q ≤ target do lo := 0
  unless target ≤ hi ^ L.q do hi := (max 1 x) ^ ((L.p + L.q - 1) / L.q)
  return (lo, hi)

/-- Validate a raw pipe network certificate. -/
def verifyPipeNetwork (c : PipeNetworkLit) : Except String VerifiedPipeNetwork := do
  unless c.kind = "pipe-network" do
    throw s!"kind: expected \"pipe-network\", got \"{c.kind}\""
  let n := c.heads.size
  checkVector "heads" c.heads n
  checkVector "demands" c.demands n
  checkVector "flows" c.flows c.pipes.size
  if c.tolerance.den = 0 then throw "tolerance: zero denominator"
  if c.reservoirs.isEmpty then throw "reservoirs: at least one reservoir is needed"
  let edges ← (c.pipes.toList.zip (List.range c.pipes.size)).mapM fun (p, j) => do
    if p.resistance.den = 0 then throw s!"pipes[{j}].resistance: zero denominator"
    unless decide (0 < p.resistance.toRat) do throw s!"pipes[{j}].resistance must be > 0"
    if hu : p.u < n then
      if hv : p.v < n then
        match Edge.mk? ⟨p.u, hu⟩ ⟨p.v, hv⟩ with
        | some e => pure e
        | none => throw s!"pipes[{j}]: endpoints coincide ({p.u})"
      else throw s!"pipes[{j}]: node {p.v} out of range (n = {n})"
    else throw s!"pipes[{j}]: node {p.u} out of range (n = {n})"
  let mut resArr : Array (Option ℚ) := Array.replicate n none
  for (r, t) in c.reservoirs.toList.zip (List.range c.reservoirs.size) do
    unless r.node < n do throw s!"reservoirs[{t}]: node {r.node} out of range (n = {n})"
    if (resArr.getD r.node none).isSome then throw s!"reservoirs[{t}]: node {r.node} repeated"
    if r.head.den = 0 then throw s!"reservoirs[{t}].head: zero denominator"
    resArr := resArr.set! r.node (some r.head.toRat)
  let graph : FinGraph n := ⟨edges⟩
  -- every number read once, into arrays
  let rA := c.pipes.map (·.resistance.toRat)
  let qA := c.flows.map (·.toRat)
  let hA := c.heads.map (·.toRat)
  let dA := c.demands.map (·.toRat)
  let resist : Fin graph.numEdges → ℚ := fun j => rA.getD j 0
  if hposB : (List.finRange graph.numEdges).all (fun j => decide (0 < resist j)) = true then
    have hpos : ∀ j, 0 < resist j := fun j => by
      simpa using List.all_eq_true.1 hposB j (List.mem_finRange j)
    let net : PipeNetwork n ℚ :=
      { graph, resistance := resist, resistance_pos := hpos,
        reservoir := fun i => (resArr.getD i none).isSome,
        reservoirHead := fun i => (resArr.getD i none).getD 0,
        demand := fun i => dA.getD i 0 }
    let state : net.State := ⟨fun j => qA.getD j 0, fun i => hA.getD i 0⟩
    let EA := graph.edges.toArray
    let drop (j : Fin graph.numEdges) : ℚ := state.dropFast EA j
    let tol := c.tolerance.toRat
    -- specific diagnostics first
    let outflow := net.graph.outflowArr state.flow
    if let some i := (List.finRange n).find? fun i =>
        net.reservoir i = false ∧ outflow[i.val]?.getD 0 ≠ -net.demand i then
      throw s!"continuity fails at junction {i}: \
        outflow {outflow[i.val]?.getD 0}, demand {net.demand i}"
    if let some i := (List.finRange n).find? fun i =>
        net.reservoir i = true ∧ state.head i ≠ net.reservoirHead i then
      throw s!"heads[{i}] differs from the head of reservoir {i}"
    let law ← match c.law with
      | none => pure HeadLossLaw.quadraticV1
      | some l =>
        match HeadLossLaw.known.find? fun k => k.name == l.name && k.version == l.version with
        | some k => pure k
        | none => throw s!"law: \"{l.name}\" version {l.version} is not known; known laws: \
            {", ".intercalate (HeadLossLaw.known.map fun k => s!"{k.name} {k.version}")}"
    let br := (Array.range graph.numEdges).map fun j =>
      powBrackets law |qA.getD j 0|
    let lo : Fin graph.numEdges → ℚ := fun j => (br.getD j (0, 0)).1
    let hi : Fin graph.numEdges → ℚ := fun j => (br.getD j (0, 0)).2
    let ok (j : Fin graph.numEdges) : Bool :=
      pipeOk law (resist j) (state.flow j) (drop j) tol (lo j) (hi j)
    if let some j := (List.finRange graph.numEdges).find? fun j => !ok j then
      let mid := resist j * state.flow j * (lo j + hi j) / 2
      throw s!"pipes[{j}]: the head drop is {showShort (drop j)}, but the {law.name} law \
        (version {law.version}) gives about {showShort mid} for the flow \
        {showShort (state.flow j)}: off by about {showShort (|drop j - mid|)}, more than \
        the tolerance {showShort tol}"
    if hbB : state.balancedB = true then
      have hb := PipeNetwork.State.balanced_of_balancedB hbB
      if hall : (List.finRange graph.numEdges).all ok = true then
        have he : ∀ j, |(state.drop j : ℝ) - law.loss (resist j) (state.flow j)| ≤ tol :=
          fun j => by
            have := pipeOk_sound (List.all_eq_true.1 hall j (List.mem_finRange j))
            rwa [show drop j = state.drop j from state.dropFast_eq j] at this
        pure ⟨n, net, state, tol, law, hb, he⟩
      else throw "certificate invalid"
    else throw "certificate invalid"
  else throw "internal error: resistance (please report)"

/-- Parse a JSON string and `verifyPipeNetwork` it. -/
def verifyPipeNetworkJson (s : String) : Except String VerifiedPipeNetwork := do
  let j ← Json.parse s
  let c ← fromJson? (α := PipeNetworkLit) j
  verifyPipeNetwork c

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilHydraulicPipeNetwork

open Englib.Run Englib.Cert

/-- Checks `pipe-network` certificates. -/
def checkPipeNetwork : KindCheck := .custom fun kind contents report => do
  match verifyPipeNetworkJson contents with
  | .ok V =>
    let tol := toString V.tol
    let supply := toString (∑ i, V.state.supply i)
    let law := s!"{V.law.name} {V.law.version}"
    report true [("kind", kind), ("verdict", "steady-state"), ("nodes", V.n),
      ("pipes", V.net.graph.numEdges), ("tolerance", tol), ("supply", supply),
      ("law", law)]
      (s!"  (steady state: continuity exact, energy within {tol} per pipe " ++
        s!"(head-loss law {law}); total supply = total demand = {supply}; nodes = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pipe-network", check := checkPipeNetwork }]

end Englib.Cert.Kinds.CivilHydraulicPipeNetwork
