/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FlowNetwork.Defs

/-!
# DC power flow: definitions

The definitions of `Englib.Electrical.Power.DCPowerFlow` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

namespace Englib

namespace DCGrid

/-- A generator: bus, output, participation factor for redispatch, capacity. -/
structure Generator (n : Nat) (K : Type) where
  /-- Bus of the generator. -/
  bus : Fin n
  /-- Output in the base case (p.u.). -/
  output : K
  /-- Participation factor `α ≥ 0` in redispatch. -/
  participation : K
  /-- Maximum output (p.u.). -/
  capacity : K

variable {gens}

end DCGrid

end Englib

namespace Englib

/-- A transmission grid in the DC approximation (see the module docstring). -/
structure DCGrid (n : Nat) (K : Type) [Zero K] [LT K] where
  /-- Lines; `e = (u, v)` with flow positive from `u` to `v`. -/
  graph : FinGraph n
  /-- Line susceptances (p.u.). -/
  susceptance : Fin graph.numEdges → K
  /-- Susceptances are positive. -/
  susceptance_pos : ∀ j, 0 < susceptance j
  /-- Thermal limit of each line (p.u.). -/
  limit : Fin graph.numEdges → K
  /-- The slack (reference) bus. -/
  slack : Fin n
  /-- Injection (generation minus load) at every bus; ignored at the slack. -/
  injection : Fin n → K

end Englib

namespace Englib

namespace DCGrid

variable {n : Nat}
variable {G : DCGrid n Rat}

/-- A DC power flow state: the bus voltage angles (radians). -/
structure State {n : Nat} {K : Type} [Zero K] [LT K] (G : DCGrid n K) where
  /-- Voltage angle at each bus. -/
  angle : Fin n → K

variable {g : Nat} (gens : Fin g → Generator n Rat)

variable {gens}

end DCGrid

end Englib

namespace Englib

namespace DCGrid

variable {n : Nat}
variable {G : DCGrid n Rat}

namespace State

/-- Active power on line `j`: `b (θ u − θ v)`. Over `Rat`, the model's `flow` (`flowQ_eq`). -/
def flowQ (S : G.State) (j : Fin G.graph.numEdges) : Rat :=
  G.susceptance j * (S.angle (G.graph.edge j).u - S.angle (G.graph.edge j).v)

/-- Power injected at the slack bus: what leaves it through its lines.
Over `Rat`, the model's `slackInjection` (`slackInjectionQ_eq`). -/
def slackInjectionQ (S : G.State) : Rat := G.graph.netOutflowQ (fun j => S.flowQ j) G.slack

/-- Injections with the slack bus taking `slackInjection`.
Over `Rat`, the model's `injections` (`injectionsQ_eq`). -/
def injectionsQ (S : G.State) (i : Fin n) : Rat :=
  if i = G.slack then S.slackInjectionQ else G.injection i

/-- A DC power flow solution: slack angle `0` and Kirchhoff's current law at
every other bus. Over `Rat`, the model's `Valid` (`ValidQ_eq`). -/
def ValidQ (S : G.State) : Prop :=
  S.angle G.slack = 0 ∧
    ∀ i, i ≠ G.slack → G.graph.netOutflowQ (fun j => S.flowQ j) i = G.injection i

/-- Every line within its thermal limit.
Over `Rat`, the model's `WithinLimits` (`WithinLimitsQ_eq`). -/
def WithinLimitsQ (S : G.State) : Prop := ∀ j, (S.flowQ j).abs ≤ G.limit j

/-- The power on line `j`, reading the line from the array `E` (one step each; fast on large
grids). With `E` the grid's lines, it is `flow` (`flowFast_eq`).
Over `Rat`, the model's `flowFast` (`flowFastQ_eq`). -/
def flowFastQ (S : G.State) (E : Array (Edge n)) (j : Fin G.graph.numEdges) : Rat :=
  match E[j.val]? with
  | some e => G.susceptance j * (S.angle e.u - S.angle e.v)
  | none => 0

end State

/-- Kirchhoff's law at every bus but the slack, for flows `q` and injections `P`, checked in
one pass over the lines and one over the buses (fast on large grids).
Over `Rat`, the model's `kclB` (`kclBQ_eq`). -/
def kclBQ (G : DCGrid n Rat) (q : Fin G.graph.numEdges → Rat) (P : Fin n → Rat) :
    Bool :=
  let A := G.graph.outflowArrQ q
  (List.finRange n).all fun i => decide (i = G.slack) || decide (A[i.val]?.getD 0 = P i)

namespace State

/-- Whether a state is valid, in one pass (fast on large grids): the slack angle is `0`, then
`kclB` on the flows. It means `S.Valid` (`validB_iff`).
Over `Rat`, the model's `validB` (`validBQ_eq`). -/
def validBQ (S : G.State) : Bool :=
  decide (S.angle G.slack = 0) && G.kclBQ (fun j => S.flowFastQ G.graph.edges.toArray j) G.injection

instance (S : G.State) : Decidable S.WithinLimitsQ := by
  unfold WithinLimitsQ; infer_instance

variable {S : G.State}

/-- Line flows with line `k` out of service.
Over `Rat`, the model's `flowWithout` (`flowWithoutQ_eq`). -/
def flowWithoutQ (S : G.State) (k j : Fin G.graph.numEdges) : Rat :=
  if j = k then 0 else S.flowQ j

/-- A post-contingency DC power flow solution with line `k` out of service.
Over `Rat`, the model's `ValidWithout` (`ValidWithoutQ_eq`). -/
def ValidWithoutQ (S : G.State) (k : Fin G.graph.numEdges) : Prop :=
  S.angle G.slack = 0 ∧
    ∀ i, i ≠ G.slack → G.graph.netOutflowQ (fun j => S.flowWithoutQ k j) i = G.injection i

/-- After the outage of line `k`, every remaining line is within `F`.
Over `Rat`, the model's `WithinLimitsWithout` (`WithinLimitsWithoutQ_eq`). -/
def WithinLimitsWithoutQ (S : G.State) (k : Fin G.graph.numEdges)
    (F : Fin G.graph.numEdges → Rat) : Prop :=
  ∀ j, j ≠ k → (S.flowQ j).abs ≤ F j

/-- Whether a state is valid after the outage of line `k`, in one pass. It means
`S.ValidWithout k` (`validWithoutB_iff`).
Over `Rat`, the model's `validWithoutB` (`validWithoutBQ_eq`). -/
def validWithoutBQ (S : G.State) (k : Fin G.graph.numEdges) : Bool :=
  decide (S.angle G.slack = 0) && G.kclBQ (fun j => if j = k then 0 else
      S.flowFastQ G.graph.edges.toArray j) G.injection

instance (S : G.State) (k : Fin G.graph.numEdges) (F : Fin G.graph.numEdges → Rat) :
    Decidable (S.WithinLimitsWithoutQ k F) := by
  unfold WithinLimitsWithoutQ; infer_instance

end State

/-- **N−1 security** with emergency limits `F`: the base case is a valid power
flow within the normal limits, and for every single line outage `k` the
state `post k` is a valid post-contingency power flow within `F`.
Over `Rat`, the model's `N1Secure` (`N1SecureQ_eq`). -/
def N1SecureQ (G : DCGrid n Rat) (base : G.State) (post : Fin G.graph.numEdges → G.State)
    (F : Fin G.graph.numEdges → Rat) : Prop :=
  base.ValidQ ∧ base.WithinLimitsQ ∧
    ∀ k, (post k).ValidWithoutQ k ∧ (post k).WithinLimitsWithoutQ k F

/-- N−1 security checked in one pass per state (`validB`, `validWithoutB`). It means
`G.N1Secure base post F` (`n1SecureB_iff`).
Over `Rat`, the model's `n1SecureB` (`n1SecureBQ_eq`). -/
def n1SecureBQ (G : DCGrid n Rat) (base : G.State)
    (post : Fin G.graph.numEdges → G.State) (F : Fin G.graph.numEdges → Rat) : Bool :=
  base.validBQ && decide base.WithinLimitsQ && (List.finRange G.graph.numEdges).all fun k =>
    (post k).validWithoutBQ k && decide ((post k).WithinLimitsWithoutQ k F)

variable {g : Nat} (gens : Fin g → Generator n Rat)

/-- Sum of the participation factors of the generators other than `k`.
Over `Rat`, the model's `shareDen` (`shareDenQ_eq`). -/
def shareDenQ (k : Fin g) : Rat :=
  (List.ofFn fun j => if j = k then 0 else (gens j).participation).sum

/-- Output of generator `j` after generator `k` trips: `0` for `k`; otherwise
the base output plus its share `α j / Σ_{l ≠ k} α l` of the lost output.
Over `Rat`, the model's `postOutput` (`postOutputQ_eq`). -/
def postOutputQ (k j : Fin g) : Rat :=
  if j = k then 0
  else (gens j).output + (gens j).participation * ((gens k).output / shareDenQ gens k)

/-- Injections after the outage of generator `k`: each bus changes by the
change of output of its generators. Over `Rat`, the model's `redispatch` (`redispatchQ_eq`). -/
def redispatchQ (G : DCGrid n Rat) (k : Fin g) (i : Fin n) : Rat :=
  G.injection i + (List.ofFn fun j => if (gens j).bus = i then postOutputQ gens k j -
      (gens j).output else 0).sum

namespace State

/-- A power flow solution for the injections `P` (slack angle `0`, Kirchhoff's
law at every other bus). Over `Rat`, the model's `ValidFor` (`ValidForQ_eq`). -/
def ValidForQ (S : G.State) (P : Fin n → Rat) : Prop :=
  S.angle G.slack = 0 ∧ ∀ i, i ≠ G.slack → G.graph.netOutflowQ (fun j => S.flowQ j) i = P i

/-- Whether a state is valid for the injections `P`, in one pass. It means `S.ValidFor P`
(`validForB_iff`). Over `Rat`, the model's `validForB` (`validForBQ_eq`). -/
def validForBQ (S : G.State) (P : Fin n → Rat) : Bool :=
  decide (S.angle G.slack = 0) && G.kclBQ (fun j => S.flowFastQ G.graph.edges.toArray j) P

end State

/-- **Generator N−1 security**: after the outage of any generator `k`, the
state `post k` is a valid power flow for the redispatched injections, every
line is within its emergency limit `F`, and every remaining generator is
within its capacity. Over `Rat`, the model's `GenSecure` (`GenSecureQ_eq`). -/
def GenSecureQ (G : DCGrid n Rat) (post : Fin g → G.State) (F : Fin G.graph.numEdges → Rat) :
    Prop :=
  ∀ k, (post k).ValidForQ (fun i => redispatchQ gens G k i) ∧ (∀ j, ((post k).flowQ j).abs ≤ F j) ∧
    ∀ j, j ≠ k → postOutputQ gens k j ≤ (gens j).capacity

/-- Generator N−1 security checked in one pass per state (`validForB`). It means
`G.GenSecure gens post F` (`genSecureB_iff`).
Over `Rat`, the model's `genSecureB` (`genSecureBQ_eq`). -/
def genSecureBQ (G : DCGrid n Rat) (post : Fin g → G.State)
    (F : Fin G.graph.numEdges → Rat) : Bool :=
  (List.finRange g).all fun k =>
    (post k).validForBQ (fun i => redispatchQ gens G k i) &&
      decide (∀ j, ((post k).flowQ j).abs ≤ F j) &&
      decide (∀ j, j ≠ k → postOutputQ gens k j ≤ (gens j).capacity)

variable {gens}

end DCGrid

end Englib
