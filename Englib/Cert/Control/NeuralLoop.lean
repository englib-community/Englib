/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphProof
public import Englib.Control.NeuralLoop.Defs

/-!
# A plant steered by a neural network, at every time (JSON)

A `neural-loop` certificate claims that the state of a linear plant steered by a neural network
stays in a chain of regions, at every time, whatever the disturbance, the error of the command and
the error of the measured state within their bounds (`Englib.Control.NeuralLoop`):

```json
{ "kind": "neural-loop",
  "A": [[1, 0.02], [0.4, 1]], "B": [[0], [0.02]],
  "nodes": [ { "op": "dense", ... }, { "op": "tanh" }, { "op": "dense", ... } ],
  "disturbance": [0, 0.01], "commandError": [0.05], "measurementError": [0.001, 0.01],
  "basis": [[...], [...]], "inverse": [[...], [...]],
  "regions": [ {"low": [-0.3, -0.3], "high": [0.3, 0.3]} ],
  "limits": [ {"weights": [1, 0], "bound": 0.1} ],
  "proofs": [ [ {"ranges": true}, {"backward": [{}, {}, {}, {}]} ] ] }
```

The plant is `x⁺ = A x + B (u + v) + w + c`, with `u` the output of the network `nodes` at the
measured state `x + e`. A region is `x = T z` with `z` between `low` and `high`, `T` the `basis`
(default: the identity). `proofs` has one tree of `net-graph-proof` per region: it shows that the
region goes into the next one, and the last region into itself. The checker builds the network graph
of a step, and its claims.

## Main definitions

* `Cert.VerifiedNeuralLoop`, `Cert.verifyNeuralLoopJson`.

## Main statements

* `Cert.VerifiedNeuralLoop.stays`, `limits_hold` (in `Englib.Cert.Control.NeuralLoop.Meaning`):
  **the state is in the region of each time, for ever, and every limit holds**.

## Tags

certificate, JSON, neural network controller, closed loop, invariant set
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.Control (NeuralLoop.Loop NeuralLoop.Region)
open Englib.Control

/-- A region: the ends of a box in the coordinates `z`. -/
structure LoopRegionLit where
  /-- The lower ends. -/
  low : Array RatLit
  /-- The upper ends. -/
  high : Array RatLit
  deriving FromJson, ToJson

/-- A limit `weights · x ≤ bound` on the state. -/
structure LoopLimitLit where
  /-- The weights. -/
  weights : Array RatLit
  /-- The bound. -/
  bound : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) `neural-loop` certificate. -/
structure NeuralLoopLit where
  /-- Must be `"neural-loop"`. -/
  kind : String
  /-- The state matrix, by rows. -/
  A : Array (Array RatLit)
  /-- The input matrix, by rows. -/
  B : Array (Array RatLit)
  /-- The constant term `c` (default 0). -/
  offset : Option (Array RatLit) := none
  /-- The operations of the controller; node 0 is the measured state. -/
  nodes : Array GraphOpLit
  /-- Bounds of the disturbance of each state at a step (default 0). -/
  disturbance : Option (Array RatLit) := none
  /-- Bounds of the error of each command (default 0). -/
  commandError : Option (Array RatLit) := none
  /-- Bounds of the error of each measured state (default 0). -/
  measurementError : Option (Array RatLit) := none
  /-- The coordinates `T` of the regions, by rows (default: the identity). -/
  basis : Option (Array (Array RatLit)) := none
  /-- The inverse of `basis`. -/
  inverse : Option (Array (Array RatLit)) := none
  /-- The chain of regions. -/
  regions : Array LoopRegionLit
  /-- Limits on the state, to hold at every time. -/
  limits : Option (Array LoopLimitLit) := none
  /-- For each region, the proof that it goes into the next one (the last one: into itself). -/
  proofs : Array (Array GraphStepLit)
  /-- A name for the loop (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A verified `neural-loop` certificate. -/
structure VerifiedNeuralLoop where
  /-- The loop. -/
  L : NeuralLoop.Loop
  /-- The regions. -/
  Ss : List NeuralLoop.Region
  /-- The limits. -/
  limits : List (Array Rat × Rat)
  /-- The proofs. -/
  ts : List GraphProof.Tree
  /-- **Proof**: the check passes. -/
  ok : NeuralLoop.check L Ss limits ts = true

/-- A matrix of `r` rows and `k` columns. -/
def loopMatrix (what : String) (M : Array (Array RatLit)) (r k : Nat) :
    Except String (Array (Array Rat)) := do
  unless M.size = r do throw s!"{what}: {M.size} rows, expected {r}"
  for row in M, i in [0:r] do checkVector s!"{what}[{i}]" row k
  return M.map fun row => row.map RatLit.toRat

/-- A vector of `k` bounds, at least 0 (default 0). -/
def loopBounds (what : String) (v : Option (Array RatLit)) (k : Nat) :
    Except String (Array Rat) := do
  let some v := v | return Array.replicate k 0
  checkVector what v k
  for b in v, i in [0:k] do
    unless decide (0 ≤ b.toRat) do throw s!"{what}[{i}]: a bound of a size must be at least 0"
  return v.map RatLit.toRat

/-- Validate a raw `neural-loop` certificate. -/
def verifyNeuralLoop (c : NeuralLoopLit) : Except String VerifiedNeuralLoop := do
  unless c.kind = "neural-loop" do throw s!"kind: expected \"neural-loop\", got \"{c.kind}\""
  let n := c.A.size
  unless 0 < n do throw "A: at least one state"
  let A ← loopMatrix "A" c.A n n
  unless c.B.size = n do throw s!"B: {c.B.size} rows, expected {n}"
  let m := (c.B[0]!).size
  unless 0 < m do throw "B: at least one command"
  let B ← loopMatrix "B" c.B n m
  if let some o := c.offset then checkVector "offset" o n
  unless 0 < c.nodes.size do throw "nodes: at least one operation"
  let mut sizes : Array Nat := #[n]
  let mut net : Array GOp := #[]
  for o in c.nodes, k in [0:c.nodes.size] do
    let (op, w) ← readOp k o sizes
    net := net.push op
    sizes := sizes.push w
  unless sizes.back! = m do
    throw s!"nodes: the network gives {sizes.back!} commands, and B has {m} columns"
  let W ← loopBounds "disturbance" c.disturbance n
  let V ← loopBounds "commandError" c.commandError m
  let E ← loopBounds "measurementError" c.measurementError n
  let one : Array (Array Rat) :=
    (Array.range n).map fun i => (Array.range n).map fun j => if i = j then 1 else 0
  let (T, Ti) ← match c.basis, c.inverse with
    | none, none => pure (one, one)
    | some T, some Ti => pure (← loopMatrix "basis" T n n, ← loopMatrix "inverse" Ti n n)
    | _, _ => throw "basis, inverse: give both or neither"
  let L : NeuralLoop.Loop :=
    ⟨n, m, A, B, (c.offset.map (·.map RatLit.toRat)).getD (Array.replicate n 0), T, Ti, net, W, V,
      E⟩
  unless NeuralLoop.inverseOk L do throw "inverse: basis · inverse is not the identity"
  unless 0 < c.regions.size do throw "regions: at least one region"
  let mut Ss : Array NeuralLoop.Region := #[]
  for r in c.regions, k in [0:c.regions.size] do
    checkVector s!"regions[{k}].low" r.low n
    checkVector s!"regions[{k}].high" r.high n
    for a in r.low, b in r.high, j in [0:n] do
      unless decide (a.toRat ≤ b.toRat) do throw s!"regions[{k}].high[{j}]: below low[{j}]"
    Ss := Ss.push (r.low.map RatLit.toRat, r.high.map RatLit.toRat)
  let mut limits : Array (Array Rat × Rat) := #[]
  for l in c.limits.getD #[], k in [0:(c.limits.getD #[]).size] do
    checkVector s!"limits[{k}].weights" l.weights n
    checkVector s!"limits[{k}].bound" #[l.bound] 1
    limits := limits.push (l.weights.map RatLit.toRat, l.bound.toRat)
  unless c.proofs.size = Ss.size do
    throw s!"proofs: {c.proofs.size} proofs for {Ss.size} regions (the last one goes into itself)"
  -- the nodes of a step: the input, the measured state, the controller, the plant, the command
  let nodeSizes := #[n + n + m + n] ++ sizes ++ #[n, n, n]
  let mut ts : Array GraphProof.Tree := #[]
  for p in c.proofs, k in [0:c.proofs.size] do
    match graphTree p nodeSizes (2 * n) 0 (p.size + 1) 0 with
    | .error e => throw s!"proofs[{k}]: {e}"
    | .ok (t, used) =>
      unless used = p.size do
        throw s!"proofs[{k}]: {p.size - used} steps after the end of the tree"
      ts := ts.push t
  if h : NeuralLoop.check L Ss.toList limits.toList ts.toList = true then
    return ⟨L, Ss.toList, limits.toList, ts.toList, h⟩
  else
    for S in Ss, k in [0:Ss.size] do
      for l in limits, i in [0:limits.size] do
        unless NeuralLoop.limitOk L S l do throw s!"limits[{i}]: it does not hold in region {k}"
    for q in NeuralLoop.steps Ss.toList, t in ts, k in [0:Ss.size] do
      let Q := NeuralLoop.query L q.1 q.2
      unless GraphProof.check Q t do
        let to := if k + 1 = Ss.size then "itself" else s!"region {k + 1}"
        match graphProofWhy GraphProof.exactA Q t with
        | .error e =>
          throw (notProved s!"proofs[{k}]: from region {k} into {to} (claims 2 i and 2 i + 1 are \
            the upper and the lower end of coordinate i): {e}")
        | .ok _ => pure ()
    throw "the check failed"

/-- `verifyNeuralLoop` of a certificate's JSON value. -/
def verifyNeuralLoopOfJson (j : Json) : Except String VerifiedNeuralLoop := do
  let cert ← fromJson? (α := NeuralLoopLit) j
  verifyNeuralLoop cert

/-- Parse a JSON string and `verifyNeuralLoop` it. -/
def verifyNeuralLoopJson (s : String) : Except String VerifiedNeuralLoop := do
  let j ← Json.parse s
  verifyNeuralLoopOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlNeuralLoop

open Englib.Run Englib.Cert

/-- Checks `neural-loop` certificates. -/
def checkNeuralLoop : KindCheck := .json fun j => do
  let V ← verifyNeuralLoopOfJson j
  let leaves := (V.ts.map graphLeaves).sum
  let lim := if V.limits.isEmpty then "" else s!" and meets each of the {V.limits.length} limits"
  pure ("stays",
    s!"  (from any state of the first region, the state stays in the regions at every step{lim}; \
      {V.L.n} states, {V.L.m} commands, {V.Ss.length} regions, {leaves} leaves; ",
    ["the plant follows the linear model, with a disturbance within its bounds at each step",
      "the measured state and the applied command are within their errors: commandError must cover \
        the rounding of the network's computation and the actuator",
      "the operations are those of the controller (the checker trusts them)",
      "nothing is said between two sampling times",
      "the first state is in the first region"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "neural-loop", check := checkNeuralLoop,
    help := "  kind = neural-loop: a linear plant steered by a neural network stays in a chain\n" ++
      "    of regions at every step, with bounded disturbances and errors\n" }]

end Englib.Cert.Kinds.ControlNeuralLoop
