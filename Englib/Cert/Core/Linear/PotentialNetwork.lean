/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Core.Linear.System

/-!
# Potential network certificates (JSON)

Many systems are networks of nodes joined by conductances: resistors (current flows from high to
low voltage), walls and air layers (heat flows from hot to cold), soil (water flows from high to
low head). The flow in a branch of conductance `g` between nodes `a` and `b` is `g (Pₐ − P_b)`,
and at every free node the flows out add up to the source there. Some nodes have a fixed
potential (ground, outdoor air, a lake level).

A `potential-network` certificate gives the network, the potentials `v` of the free nodes found
by a solver in floating point, and limits. The checker builds the matrix of the network itself,
bounds the error of `v` (as for `linear-system`) and checks the limits with the error added.

```json
{ "kind": "potential-network", "free": 3, "fixed": [],
  "branches": [{"a": 0, "b": 3, "g": {}, "limit": {}}], "sources": [], "v": [],
  "R": [[]], "nodeLimit": [] }
```

Nodes `0 … free − 1` are free; nodes `free, free + 1, …` have the potentials `fixed`. `limit` (on a
branch) bounds the size of its flow; `nodeLimit` (optional) bounds each free potential from above
(for example the highest temperature). Without `R` the checker uses the inverse of the diagonal.

## Main definitions

* `Cert.PotentialNetworkLit`, `Cert.VerifiedPotentialNetwork`, `Cert.verifyPotentialNetworkJson`.
* `Cert.pot`: the potential of any node, free or fixed.

## Main statements

* `Cert.VerifiedPotentialNetwork.exact`: **the exact potentials exist; every free potential is
  within the error bound of `v` and below its limit, and every branch flow is within its limit**.

## Tags

certificate, JSON, network, nodal analysis, thermal network, Kirchhoff, error bound
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A branch of the network. -/
structure NetBranchLit where
  /-- First node. -/
  a : Nat
  /-- Second node. -/
  b : Nat
  /-- Conductance. -/
  g : RatLit
  /-- Largest flow allowed, either way (optional). -/
  limit : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure PotentialNetworkLit where
  /-- Must be `"potential-network"`. -/
  kind : String
  /-- Number of free nodes. -/
  free : Nat
  /-- Potentials of the fixed nodes. -/
  fixed : Array RatLit
  /-- Branches. -/
  branches : Array NetBranchLit
  /-- Source at each free node (flow into the node). -/
  sources : Array RatLit
  /-- Potentials of the free nodes found by the solver. -/
  v : Array RatLit
  /-- Matrix close to the inverse of the network matrix (optional). -/
  R : Option (Array (Array RatLit)) := none
  /-- Highest potential allowed at each free node (optional). -/
  nodeLimit : Option (Array RatLit) := none
  deriving FromJson, ToJson, Repr

/-- Potential of node `k`: free nodes from `x`, the others from `fixed`. -/
def pot {n : Nat} (x : Fin n → Rat) (fixed : Nat → Rat) (k : Nat) : Rat :=
  if h : k < n then x ⟨k, h⟩ else fixed (k - n)

/-- A verified potential network certificate. -/
structure VerifiedPotentialNetwork where
  /-- Free nodes. -/
  n : Nat
  /-- Number of branches. -/
  B : Nat
  /-- Fixed potentials. -/
  fixed : Nat → Rat
  /-- Branches: nodes, conductance and flow limit. -/
  br : Fin B → Nat × Nat × Rat × Rat
  /-- Network matrix (built by the checker). -/
  K : Fin n → Fin n → Rat
  /-- Right-hand side (built by the checker). -/
  f : Fin n → Rat
  /-- Solver potentials. -/
  v : Fin n → Rat
  /-- Approximate inverse. -/
  R : Fin n → Fin n → Rat
  /-- Row sum bound. -/
  q : Rat
  /-- Residual bound. -/
  ρ : Rat
  /-- Node limits. -/
  lim : Fin n → Rat
  /-- **Proof** of the check. -/
  ok : VerifiedSolve.RowSumLeQ (MatQ.sub MatQ.one (MatQ.mul R K)) q ∧ q < 1 ∧
    (∀ i, (VerifiedSolve.residualQ K R f v i).abs ≤ ρ) ∧ 0 ≤ ρ ∧
    (∀ i, v i + ρ / (1 - q) ≤ lim i) ∧
    ∀ k, (br k).2.2.1.abs *
      ((pot v fixed (br k).1 - pot v fixed (br k).2.1).abs + 2 * (ρ / (1 - q)))
      ≤ (br k).2.2.2

/-- Validate a raw `potential-network` certificate. -/
def verifyPotentialNetwork (c : PotentialNetworkLit) :
    Except String VerifiedPotentialNetwork := do
  unless c.kind = "potential-network" do
    throw s!"kind: expected \"potential-network\", got \"{c.kind}\""
  let n := c.free
  if n = 0 then throw "free: no free node"
  let total := n + c.fixed.size
  checkVector "fixed" c.fixed c.fixed.size
  checkVector "sources" c.sources n
  checkVector "v" c.v n
  let fixed : Nat → Rat := fun k => vecEntry c.fixed k
  let mut Karr : Array (Array Rat) := Array.replicate n (Array.replicate n 0)
  let mut farr : Array Rat := (List.range n).toArray.map fun i => vecEntry c.sources i
  let mut brs : Array (Nat × Nat × Rat × Rat) := #[]
  for br in c.branches, idx in [0:c.branches.size] do
    if br.g.den = 0 then throw s!"branches[{idx}]: zero denominator"
    unless br.a < total ∧ br.b < total ∧ br.a ≠ br.b do
      throw s!"branches[{idx}]: nodes must be different and below {total}"
    let g := br.g.toRat
    let lim ← match br.limit with
      | some l => do
        if l.den = 0 then throw s!"branches[{idx}]: zero denominator"
        pure l.toRat
      | none => pure 0
    brs := brs.push (br.a, br.b, g, lim)
    for (p, o) in [(br.a, br.b), (br.b, br.a)] do
      if p < n then
        Karr := Karr.modify p fun row => row.modify p (· + g)
        if o < n then Karr := Karr.modify p fun row => row.modify o (· - g)
        else farr := farr.modify p (· + g * fixed (o - n))
  let Kf := Karr
  let ff := farr
  let K : Fin n → Fin n → Rat := fun i j => (Kf.getD i #[]).getD j 0
  let f : Fin n → Rat := fun i => ff.getD i 0
  let v : Fin n → Rat := fun i => vecEntry c.v i
  let R : Fin n → Fin n → Rat ← match c.R with
    | some r => do
      checkMatrix "R" r n n
      pure fun i j => entry r i j
    | none => do
      for i in List.finRange n do
        if K i i = 0 then throw s!"node {i.val}: no branch; send a matrix R"
      pure (MatQ.diagonal fun i => (K i i)⁻¹)
  let G := MatQ.memo (MatQ.sub MatQ.one (MatQ.mul R K))
  let q := listMax ((List.finRange n).map fun i => MatQ.sum fun j => (G i j).abs)
  let r := VerifiedSolve.residualQ K R f v
  let ρ := listMax ((List.finRange n).map fun i => (r i).abs)
  unless decide (q < 1) do
    throw s!"R is not close enough to the inverse of the network matrix: a row of |1 − R K| {
      ""}adds up to {showDecUp q 4}; it must be below 1. Send a better R"
  let ε := ρ / (1 - q)
  let lim : Fin n → Rat ← match c.nodeLimit with
    | some l => do
      checkVector "nodeLimit" l n
      pure fun i => vecEntry l i
    | none => pure fun i => v i + ε
  let B := brs.size
  let bf : Fin B → Nat × Nat × Rat × Rat := fun k => brs[k]
  -- branches without a limit get the computed bound as their limit
  let bfl : Fin B → Nat × Nat × Rat × Rat := fun k =>
    let (a, b, g, l) := bf k
    if (c.branches.getD k.val default).limit.isSome then (a, b, g, l)
    else (a, b, g, g.abs * ((pot v fixed a - pot v fixed b).abs + 2 * ε))
  if h : VerifiedSolve.RowSumLeQ (MatQ.sub MatQ.one (MatQ.mul R K)) q ∧ q < 1 ∧
      (∀ i, (r i).abs ≤ ρ) ∧ 0 ≤ ρ ∧ (∀ i, v i + ε ≤ lim i) ∧
      ∀ k, (bfl k).2.2.1.abs * ((pot v fixed (bfl k).1 - pot v fixed (bfl k).2.1).abs + 2 * ε)
        ≤ (bfl k).2.2.2 then
    pure ⟨n, B, fixed, bfl, K, f, v, R, q, ρ, lim, h⟩
  else
    for i in List.finRange n do
      unless decide (v i + ε ≤ lim i) do
        throw s!"node {i.val}: the potential can reach {showDecUp (v i + ε) 6}; the limit is {
          showDec (lim i) 6}"
    for k in List.finRange B do
      let (a, b, g, l) := bfl k
      let w := g.abs * ((pot v fixed a - pot v fixed b).abs + 2 * ε)
      unless decide (w ≤ l) do
        throw s!"branch {k.val} ({a}–{b}): the flow can reach {showDecUp w 6}; the limit is {
          showDec l 6}"
    throw "the check failed"

/-- `verifyPotentialNetwork` of a certificate's JSON value. -/
def verifyPotentialNetworkOfJson (j : Json) : Except String VerifiedPotentialNetwork := do
  let c ← fromJson? (α := PotentialNetworkLit) j
  verifyPotentialNetwork c

/-- Parse a JSON string and `verifyPotentialNetwork` it. -/
def verifyPotentialNetworkJson (s : String) : Except String VerifiedPotentialNetwork := do
  let j ← Json.parse s
  verifyPotentialNetworkOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CorePotentialNetwork

open Englib.Run Englib.Cert

/-- Checks `potential-network` certificates. -/
def checkPotentialNetwork : KindCheck := .json fun j => do
  let V ← verifyPotentialNetworkOfJson j
  pure ("network-within-limits",
    s!"  ({V.n} free nodes, {V.B} branches, error at most {showDecUp (V.ρ / (1 - V.q)) 9}; ",
    ["the network is the right model of the system", "the conductances and sources are right"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "potential-network", check := checkPotentialNetwork }]

end Englib.Cert.Kinds.CorePotentialNetwork
