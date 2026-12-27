/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetGraphProof
public import Englib.Control.NeuralLoop.Flow.Defs

/-!
# A plant steered by a neural network, at every time (JSON)

A `neural-loop` certificate claims that the state of a plant steered by a neural network stays in a
chain of regions, at every time, whatever the disturbance, the error of the command and the error of
the measured state within their bounds. The plant is linear (`Englib.Control.NeuralLoop`):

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

With `plant` in place of `A`, `B` and `offset`, the next state is given by the operations of a graph
that reads the state and the applied command: `x⁺ = F(x, u + v) + w`
(`Englib.Control.NeuralLoop.Plant`). With `period` too, the graph gives the speed of the state,
`x' = F(x, u + v) + w(t)`, the command being held during each period
(`Englib.Control.NeuralLoop.Flow`); then each region has a box `drift` for the change of its
coordinates during a period, and a region `during` that holds the state all along.

## Main definitions

* `Cert.VerifiedNeuralLoop`, `Cert.verifyNeuralLoopJson`: a linear plant.
* `Cert.VerifiedPlantLoop`, `Cert.verifyPlantLoopJson`: a plant given by operations.
* `Cert.VerifiedFlowLoop`, `Cert.verifyFlowLoopJson`: a differential equation.
* `Cert.verifyAnyLoopOfJson`: any of them.

## Main statements

* `Cert.VerifiedNeuralLoop.stays`, `Cert.VerifiedPlantLoop.stays`, `Cert.VerifiedFlowLoop.stays` and
  `limits_hold` for each (in `Englib.Cert.Control.NeuralLoop.Meaning`): **the state is in the region
  of each time, for ever, and every limit holds**.

## Tags

certificate, JSON, neural network controller, closed loop, invariant set
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.NeuralNet
open Englib.Control (NeuralLoop.Loop NeuralLoop.Region)
open Englib.Control

/-- A box in the coordinates `z`. -/
structure LoopBoxLit where
  /-- The lower ends. -/
  low : Array RatLit
  /-- The upper ends. -/
  high : Array RatLit
  deriving FromJson, ToJson

/-- A region: the ends of a box in the coordinates `z`. -/
structure LoopRegionLit where
  /-- The lower ends. -/
  low : Array RatLit
  /-- The upper ends. -/
  high : Array RatLit
  /-- With `period`: a box that holds the change of the coordinates since the start of a period. -/
  drift : Option LoopBoxLit := none
  /-- With `period`: a region that holds the state during a whole period. -/
  during : Option LoopBoxLit := none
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
  /-- The state matrix of a linear plant, by rows. -/
  A : Option (Array (Array RatLit)) := none
  /-- The input matrix of a linear plant, by rows. -/
  B : Option (Array (Array RatLit)) := none
  /-- The constant term `c` (default 0). -/
  offset : Option (Array RatLit) := none
  /-- The operations of a plant that is not linear; node 0 is the state, then the command. -/
  plant : Option (Array GraphOpLit) := none
  /-- The time between two samples, when `plant` gives the speed of the state. -/
  period : Option RatLit := none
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

/-- The operations of a graph with `n` inputs, and the sizes of its nodes. -/
def loopOps (nodes : Array GraphOpLit) (n : Nat) : Except String (Array GOp × Array Nat) := do
  unless 0 < nodes.size do throw "nodes: at least one operation"
  let mut sizes : Array Nat := #[n]
  let mut ops : Array GOp := #[]
  for o in nodes, k in [0:nodes.size] do
    let (op, w) ← readOp k o sizes
    ops := ops.push op
    sizes := sizes.push w
  return (ops, sizes)

/-- What the certificates of all plants share, for `n` states: the controller, the bounds of the
errors and the coordinates of the regions. -/
def loopFrame (c : NeuralLoopLit) (n : Nat) : Except String NeuralLoop.Frame := do
  let (net, sizes) ← loopOps c.nodes n
  let m := sizes.back!
  let W ← loopBounds "disturbance" c.disturbance n
  let V ← loopBounds "commandError" c.commandError m
  let E ← loopBounds "measurementError" c.measurementError n
  let one : Array (Array Rat) :=
    (Array.range n).map fun i => (Array.range n).map fun j => if i = j then 1 else 0
  let (T, Ti) ← match c.basis, c.inverse with
    | none, none => pure (one, one)
    | some T, some Ti => pure (← loopMatrix "basis" T n n, ← loopMatrix "inverse" Ti n n)
    | _, _ => throw "basis, inverse: give both or neither"
  let L : NeuralLoop.Frame := { n, m, T, Ti, net, W, V, E }
  unless NeuralLoop.inverseOk L do throw "inverse: basis · inverse is not the identity"
  return L

/-- The box `low`, `high` of `n` entries. -/
def loopBox (what : String) (low high : Array RatLit) (n : Nat) :
    Except String NeuralLoop.Region := do
  checkVector s!"{what}.low" low n
  checkVector s!"{what}.high" high n
  for a in low, b in high, j in [0:n] do
    unless decide (a.toRat ≤ b.toRat) do throw s!"{what}.high[{j}]: below low[{j}]"
  return (low.map RatLit.toRat, high.map RatLit.toRat)

/-- The regions, read one by one with `f`. -/
def loopRegions {α : Type} (c : NeuralLoopLit)
    (f : String → LoopRegionLit → Except String α) : Except String (Array α) := do
  unless 0 < c.regions.size do throw "regions: at least one region"
  let mut Ss : Array α := #[]
  for r in c.regions, k in [0:c.regions.size] do Ss := Ss.push (← f s!"regions[{k}]" r)
  return Ss

/-- A region without `drift` and `during`. -/
def loopRegion (n : Nat) (what : String) (r : LoopRegionLit) : Except String NeuralLoop.Region := do
  unless r.drift.isNone && r.during.isNone do throw s!"{what}: drift and during need a period"
  loopBox what r.low r.high n

/-- The limits on `n` states. -/
def loopLimits (c : NeuralLoopLit) (n : Nat) : Except String (Array (Array Rat × Rat)) := do
  let mut limits : Array (Array Rat × Rat) := #[]
  for l in c.limits.getD #[], k in [0:(c.limits.getD #[]).size] do
    checkVector s!"limits[{k}].weights" l.weights n
    checkVector s!"limits[{k}].bound" #[l.bound] 1
    limits := limits.push (l.weights.map RatLit.toRat, l.bound.toRat)
  return limits

/-- The number of entries of the output of an operation, from those of the nodes before it. -/
def loopSize (z : Array Nat) : GOp → Nat
  | .affine _ rows _ => rows.size
  | .maxpool _ groups => groups.size
  | .add s _ | .mul s _ | .relu s | .leaky s _ | .sigmoid s | .tanh s | .softmax s | .softrows s _
  | .square s | .exp s | .recip s | .sin s | .cos s => z.getD s 0

/-- The proofs, one for each region, for a graph `ops` with `n` inputs and `nc` claims. -/
def loopTrees (c : NeuralLoopLit) (ops : Array GOp) (n nc : Nat) :
    Except String (Array GraphProof.Tree) := do
  unless c.proofs.size = c.regions.size do
    throw s!"proofs: {c.proofs.size} proofs for {c.regions.size} regions (the last one goes into \
      itself)"
  let sizes := ops.foldl (fun z op => z.push (loopSize z op)) #[n]
  let mut ts : Array GraphProof.Tree := #[]
  for p in c.proofs, k in [0:c.proofs.size] do
    match graphTree p sizes nc 0 (p.size + 1) 0 with
    | .error e => throw s!"proofs[{k}]: {e}"
    | .ok (t, used) =>
      unless used = p.size do
        throw s!"proofs[{k}]: {p.size - used} steps after the end of the tree"
      ts := ts.push t
  return ts

/-- Say why a check fails: a limit that a region does not meet, or the first proof that fails.
`claims` says what the numbers of the claims are. -/
def loopWhy {α : Type} (L : NeuralLoop.Frame) (Ss : List α) (region : α → NeuralLoop.Region)
    (query : α → α → GraphProof.Query) (claims : String) (limits : Array (Array Rat × Rat))
    (ts : Array GraphProof.Tree) : Except String Unit := do
  for S in Ss, k in [0:Ss.length] do
    for l in limits, i in [0:limits.size] do
      unless NeuralLoop.limitOk L (region S) l do
        throw s!"limits[{i}]: it does not hold in region {k}"
  for q in NeuralLoop.steps Ss, t in ts, k in [0:Ss.length] do
    let Q := query q.1 q.2
    unless GraphFast.check Q t do
      let to := if k + 1 = Ss.length then "itself" else s!"region {k + 1}"
      match graphProofWhy GraphProof.exactA Q t with
      | .error e =>
        throw (notProved s!"proofs[{k}]: from region {k} into {to} ({claims}): {e}")
      | .ok _ => pure ()
  throw "the check failed"

/-- What the numbers of the claims of a step are. -/
def loopClaims : String :=
  "claims 2 i and 2 i + 1 are the upper and the lower end of coordinate i"

/-- Validate a raw `neural-loop` certificate with a linear plant. -/
def verifyNeuralLoop (c : NeuralLoopLit) : Except String VerifiedNeuralLoop := do
  unless c.kind = "neural-loop" do throw s!"kind: expected \"neural-loop\", got \"{c.kind}\""
  let some cA := c.A | throw "A: give A and B, or plant"
  let some cB := c.B | throw "B: give A and B, or plant"
  unless c.plant.isNone do throw "plant: it replaces A, B and offset; give one or the other"
  unless c.period.isNone do throw "period: it needs a plant given by its operations"
  let n := cA.size
  unless 0 < n do throw "A: at least one state"
  let A ← loopMatrix "A" cA n n
  unless cB.size = n do throw s!"B: {cB.size} rows, expected {n}"
  let m := (cB[0]!).size
  unless 0 < m do throw "B: at least one command"
  let B ← loopMatrix "B" cB n m
  if let some o := c.offset then checkVector "offset" o n
  let G ← loopFrame c n
  unless G.m = m do throw s!"nodes: the network gives {G.m} commands, and B has {m} columns"
  let L : NeuralLoop.Loop :=
    { G with A, B, c := (c.offset.map (·.map RatLit.toRat)).getD (Array.replicate n 0) }
  let Ss ← loopRegions c (loopRegion n)
  let limits ← loopLimits c n
  let ts ← loopTrees c (NeuralLoop.ops L) (n + n + m + n) (2 * n)
  if h : NeuralLoop.check L Ss.toList limits.toList ts.toList = true then
    return ⟨L, Ss.toList, limits.toList, ts.toList, h⟩
  else
    loopWhy L.toFrame Ss.toList id (NeuralLoop.query L) loopClaims limits ts
    throw "the check failed"

/-- `verifyNeuralLoop` of a certificate's JSON value. -/
def verifyNeuralLoopOfJson (j : Json) : Except String VerifiedNeuralLoop := do
  let cert ← fromJson? (α := NeuralLoopLit) j
  verifyNeuralLoop cert

/-- Parse a JSON string and `verifyNeuralLoop` it. -/
def verifyNeuralLoopJson (s : String) : Except String VerifiedNeuralLoop := do
  let j ← Json.parse s
  verifyNeuralLoopOfJson j

/-! ### Plants given by their operations -/

/-- A verified `neural-loop` certificate with a plant given by operations. -/
structure VerifiedPlantLoop where
  /-- The loop. -/
  L : NeuralLoop.Plant
  /-- The regions. -/
  Ss : List NeuralLoop.Region
  /-- The limits. -/
  limits : List (Array Rat × Rat)
  /-- The proofs. -/
  ts : List GraphProof.Tree
  /-- **Proof**: the check passes. -/
  ok : L.check Ss limits ts = true

/-- A verified `neural-loop` certificate with a plant that is a differential equation. -/
structure VerifiedFlowLoop where
  /-- The loop. -/
  L : NeuralLoop.Flow
  /-- The regions of each period. -/
  Ss : List NeuralLoop.Stage
  /-- The limits. -/
  limits : List (Array Rat × Rat)
  /-- The proofs. -/
  ts : List GraphProof.Tree
  /-- **Proof**: the check passes. -/
  ok : L.check Ss limits ts = true

/-- The loop of a certificate with `plant`: the controller and the plant. -/
def loopPlant (c : NeuralLoopLit) : Except String NeuralLoop.Plant := do
  unless c.kind = "neural-loop" do throw s!"kind: expected \"neural-loop\", got \"{c.kind}\""
  unless c.A.isNone && c.B.isNone && c.offset.isNone do
    throw "plant: it replaces A, B and offset; give one or the other"
  let some nodes := c.plant | throw "plant: give A and B, or plant"
  let some r := c.regions[0]? | throw "regions: at least one region"
  let n := r.low.size
  unless 0 < n do throw "regions[0].low: at least one state"
  let G ← loopFrame c n
  let (f, sizes) ← (loopOps nodes (n + G.m)).mapError ("plant: " ++ ·)
  unless sizes.back! = n do throw s!"plant: it gives {sizes.back!} numbers for {n} states"
  return { G with f }

/-- Validate a raw `neural-loop` certificate with a plant that gives the next state. -/
def verifyPlantLoop (c : NeuralLoopLit) : Except String VerifiedPlantLoop := do
  let L ← loopPlant c
  unless c.period.isNone do throw "period: the plant gives a speed, not the next state"
  let Ss ← loopRegions c (loopRegion L.n)
  let limits ← loopLimits c L.n
  let ts ← loopTrees c L.ops.toArray (L.n + L.m + L.n) (2 * L.n)
  if h : L.check Ss.toList limits.toList ts.toList = true then
    return ⟨L, Ss.toList, limits.toList, ts.toList, h⟩
  else
    loopWhy L.toFrame Ss.toList id L.query loopClaims limits ts
    throw "the check failed"

/-- Validate a raw `neural-loop` certificate with a plant that is a differential equation. -/
def verifyFlowLoop (c : NeuralLoopLit) : Except String VerifiedFlowLoop := do
  let P ← loopPlant c
  let some h := c.period | throw "period: give the time between two samples"
  checkVector "period" #[h] 1
  unless decide (0 < h.toRat) do throw "period: it must be above 0"
  let L : NeuralLoop.Flow := { P with period := h.toRat }
  unless Tangent.smooth L.f do
    throw "plant: with a period, use dense, sparse, conv2d, scale, add, mul, square, exp, \
      reciprocal, sin and cos only (the others have no slope here)"
  let n := L.n
  let Ss ← loopRegions c fun what r => do
    let start ← loopBox what r.low r.high n
    let some d := r.drift | throw s!"{what}.drift: with a period, give the drift"
    let some e := r.during | throw s!"{what}.during: with a period, give the region of the period"
    let drift ← loopBox s!"{what}.drift" d.low d.high n
    let during ← loopBox s!"{what}.during" e.low e.high n
    for i in [0:n] do
      unless decide (at0 drift.1 i < 0) && decide (0 < at0 drift.2 i) do
        throw s!"{what}.drift: entry {i} must be below 0 in low and above 0 in high"
    return (⟨start, drift, during⟩ : NeuralLoop.Stage)
  let limits ← loopLimits c n
  let ts ← loopTrees c L.ops.toArray (4 * n + L.m) (6 * n)
  if h : L.check Ss.toList limits.toList ts.toList = true then
    return ⟨L, Ss.toList, limits.toList, ts.toList, h⟩
  else
    for q in NeuralLoop.steps Ss.toList, k in [0:Ss.size] do
      unless L.stageOk q.1 q.2.start do
        throw s!"regions[{k}].during: it must hold the region itself and the next one"
    for S in Ss, k in [0:Ss.size] do
      unless L.recipOk S do
        throw (notProved s!"regions[{k}]: the plant may take the reciprocal of 0 there, as far as \
          intervals tell")
    loopWhy L.toFrame Ss.toList (·.during) (fun S S' => L.query S S'.start) (loopClaims ++
      s!"; coordinates 0 to {n - 1} are the drift, {n} to {2 * n - 1} the Euler step, in the \
        region during, {2 * n} to {3 * n - 1} the state at the next sample") limits ts
    throw "the check failed"

/-- Parse a JSON string and `verifyPlantLoop` it. -/
def verifyPlantLoopJson (s : String) : Except String VerifiedPlantLoop := do
  verifyPlantLoop (← fromJson? (α := NeuralLoopLit) (← Json.parse s))

/-- Parse a JSON string and `verifyFlowLoop` it. -/
def verifyFlowLoopJson (s : String) : Except String VerifiedFlowLoop := do
  verifyFlowLoop (← fromJson? (α := NeuralLoopLit) (← Json.parse s))

/-- A verified `neural-loop` certificate, by the form of its plant. -/
inductive VerifiedAnyLoop where
  /-- `A` and `B`: a linear plant. -/
  | linear (V : VerifiedNeuralLoop)
  /-- `plant`: the next state is given by operations. -/
  | plant (V : VerifiedPlantLoop)
  /-- `plant` and `period`: a differential equation. -/
  | flow (V : VerifiedFlowLoop)

/-- Validate a `neural-loop` certificate's JSON value, whatever the form of its plant. -/
def verifyAnyLoopOfJson (j : Json) : Except String VerifiedAnyLoop := do
  let c ← fromJson? (α := NeuralLoopLit) j
  match c.plant, c.period with
  | none, _ => return .linear (← verifyNeuralLoop c)
  | some _, none => return .plant (← verifyPlantLoop c)
  | some _, some _ => return .flow (← verifyFlowLoop c)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlNeuralLoop

open Englib.Run Englib.Cert

/-- What is said of a verified loop: its size, when the claim holds, and what is trusted about the
plant and between the samples. -/
def loopVerdict (L : Control.NeuralLoop.Frame) (Ss limits : Nat)
    (ts : List NeuralNet.GraphProof.Tree)
    (when_ plant : String) (more : List String) : Verdict × String × List String :=
  let leaves := (ts.map graphLeaves).sum
  let lim := if limits = 0 then "" else s!" and meets each of the {limits} limits"
  ("stays",
    s!"  (from any state of the first region, the state stays in the regions at every \
      {when_}{lim}; {L.n} states, {L.m} commands, {Ss} regions, {leaves} leaves; ",
    [plant,
      "the measured state and the applied command are within their errors: commandError must cover \
        the rounding of the network's computation and the actuator",
      "the operations are those of the controller (the checker trusts them)"] ++ more ++
      ["the first state is in the first region"])

/-- Checks `neural-loop` certificates. -/
def checkNeuralLoop : KindCheck := .json fun j => do
  let between := "nothing is said between two sampling times"
  match ← verifyAnyLoopOfJson j with
  | .linear V =>
    pure (loopVerdict V.L.toFrame V.Ss.length V.limits.length V.ts "step"
      "the plant follows the linear model, with a disturbance within its bounds at each step"
      [between])
  | .plant V =>
    pure (loopVerdict V.L.toFrame V.Ss.length V.limits.length V.ts "step"
      "the next state is that of the formula of the plant, with a disturbance within its bounds at \
        each step (when the formula is a step of a solver, its error must be in the disturbance)"
      [between])
  | .flow V =>
    pure (loopVerdict V.L.toFrame V.Ss.length V.limits.length V.ts "instant"
      "the state follows the differential equation of the plant, with a disturbance within its \
        bounds at each instant"
      ["the samples are exactly one period apart, and the command changes at once and is held \
        between them (no delay, no jitter)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "neural-loop", check := checkNeuralLoop,
    help := "  kind = neural-loop: a plant steered by a neural network stays in a chain of\n" ++
      "    regions at every step, or at every instant for a differential equation\n" }]

end Englib.Cert.Kinds.ControlNeuralLoop
