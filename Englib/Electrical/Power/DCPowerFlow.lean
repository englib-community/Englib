/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Power.DCPowerFlow.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Core.Elementary.RatAbs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Englib.Core.FlowNetwork

/-!
# DC power flow

The DC approximation of AC power flow, used in transmission planning,
security analysis and electricity markets: voltage magnitudes are taken as
`1` p.u., resistances and angle differences as small, so the active power on
line `e = (u, v)` with susceptance `b e > 0` is

`f e = b e · (θ u − θ v)`,

and Kirchhoff's current law holds at every bus: the net power leaving a bus
through its lines equals its injection (generation minus load). One **slack**
bus has angle `0` and takes whatever injection balances the system.

The model is linear, so states are checked **exactly** over `ℚ`.

## Main definitions

* `DCGrid n K`: lines, susceptances, thermal limits, slack bus, injections.
* `DCGrid.State`: bus angles; `State.flow`, `State.slackInjection`.
* `DCGrid.State.Valid` (power flow solution) and `State.WithinLimits`
  (every line within its thermal limit), both decidable over `ℚ`.
* Contingencies: `State.flowWithout k` (line `k` out of service),
  `State.ValidWithout k`, `State.WithinLimitsWithout k F`, and
  `DCGrid.N1Secure`: the base case is valid and within normal limits, and
  for **every** single line outage there is a valid post-contingency state
  within the emergency limits (decidable over `ℚ`).
* Generator outages: `DCGrid.Generator` (bus, output, participation factor,
  capacity); `DCGrid.postOutput` and `DCGrid.redispatch`: when generator `k`
  trips, the others pick up its output in proportion to their participation
  factors; `State.ValidFor P` (power flow with injections `P`);
  `DCGrid.GenSecure`: after every single generator outage, a valid power
  flow with the redispatched injections, every line within its emergency
  limit and every remaining generator within its capacity.

## Main statements

* `State.Valid.slack_balance`: the slack injection is minus the sum of the
  other injections (generation equals load in the lossless model).
* `State.Valid.angle_power`: `Σᵢ θ i · P i = Σₑ (f e)² / b e`, hence `≥ 0`
  (`State.Valid.angle_power_nonneg`), Tellegen's theorem for the DC model.
* `slack_balance_of`: the same balance for any flow pattern satisfying
  Kirchhoff's law at the other buses; hence
  `State.ValidWithout.slack_balance` after an outage.
* `N1Secure.post_within_limits`: after the outage of any line `k`, every
  remaining line carries at most its emergency limit.
* `sum_redispatch`: redispatch preserves the total injection (the lost
  output is exactly replaced); `GenSecure.within_limits`,
  `GenSecure.within_capacity`.

## Implementation notes

Scope: the DC approximation itself (no losses, no reactive power, no voltage
magnitudes, no AC feasibility), steady state. Contingencies are single line
outages with unchanged injections, and single generator outages with
redispatch by participation factors (no N−2, no ramping limits, no
protection or dynamic behaviour). The base injections are taken as given;
their consistency with the generator outputs is the producer's responsibility
(the redispatch is defined relative to them). An outage that islands part of the grid has no valid
post-contingency state, so such a grid is never certified N−1 secure.
Per-unit values must be coherent.

## References

* [B. Stott, J. Jardim and O. Alsaç, *DC power flow revisited*][stott2009dc]

## Tags

power flow, DC approximation, transmission grid, Kirchhoff, line limits

## Summary

- Contents: transmission grids in the DC approximation: susceptances, line limits, slack bus, line
  and generator outages, redispatch
- Results: **slack balance**, `Σ θ P = Σ f²/b ≥ 0`; exact checking of flows and line limits; **N−1
  security** for line and generator outages

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

open Finset

namespace Englib

namespace DCGrid

variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {G : DCGrid n K}

namespace State

/-- Active power on line `j`: `b (θ u − θ v)`. -/
def flow (S : G.State) (j : Fin G.graph.numEdges) : K :=
  G.susceptance j * (S.angle (G.graph.edge j).u - S.angle (G.graph.edge j).v)

/-- The checker's `flowQ` (over `ℚ`, in `Defs`) is `flow`. -/
theorem flowQ_eq {G : DCGrid n ℚ} (S : G.State) (j : Fin G.graph.numEdges) :
    flowQ S j = flow S j := rfl

/-- Power injected at the slack bus: what leaves it through its lines. -/
def slackInjection (S : G.State) : K := G.graph.netOutflow (fun j => S.flow j) G.slack

/-- The checker's `slackInjectionQ` (over `ℚ`, in `Defs`) is `slackInjection`. -/
theorem slackInjectionQ_eq {G : DCGrid n ℚ} (S : G.State) :
    slackInjectionQ S = slackInjection S := by
  simp only [slackInjectionQ, slackInjection, Englib.DCGrid.State.flowQ_eq,
      Englib.FinGraph.netOutflowQ_eq]

/-- Injections with the slack bus taking `slackInjection`. -/
def injections (S : G.State) (i : Fin n) : K :=
  if i = G.slack then S.slackInjection else G.injection i

/-- The checker's `injectionsQ` (over `ℚ`, in `Defs`) is `injections`. -/
theorem injectionsQ_eq {G : DCGrid n ℚ} (S : G.State) (i : Fin n) :
    injectionsQ S i = injections S i :=
  by simp only [injectionsQ, injections, Englib.DCGrid.State.slackInjectionQ_eq]

/-- A DC power flow solution: slack angle `0` and Kirchhoff's current law at
every other bus. -/
def Valid (S : G.State) : Prop :=
  S.angle G.slack = 0 ∧ ∀ i, i ≠ G.slack → G.graph.netOutflow (fun j => S.flow j) i = G.injection i

/-- The checker's `ValidQ` (over `ℚ`, in `Defs`) is `Valid`. -/
theorem ValidQ_eq {G : DCGrid n ℚ} (S : G.State) :
    ValidQ S = Valid S :=
  by simp only [ValidQ, Valid, Englib.DCGrid.State.flowQ_eq, Englib.FinGraph.netOutflowQ_eq]

/-- Every line within its thermal limit. -/
def WithinLimits (S : G.State) : Prop := ∀ j, |S.flow j| ≤ G.limit j

/-- The checker's `WithinLimitsQ` (over `ℚ`, in `Defs`) is `WithinLimits`. -/
theorem WithinLimitsQ_eq {G : DCGrid n ℚ} (S : G.State) :
    WithinLimitsQ S = WithinLimits S :=
  by simp only [WithinLimitsQ, WithinLimits, Englib.DCGrid.State.flowQ_eq, Rat.abs_eq_abs]

/-- The power on line `j`, reading the line from the array `E` (one step each; fast on large
grids). With `E` the grid's lines, it is `flow` (`flowFast_eq`). -/
def flowFast (S : G.State) (E : Array (Edge n)) (j : Fin G.graph.numEdges) : K :=
  match E[j.val]? with
  | some e => G.susceptance j * (S.angle e.u - S.angle e.v)
  | none => 0

/-- The checker's `flowFastQ` (over `ℚ`, in `Defs`) is `flowFast`. -/
theorem flowFastQ_eq {G : DCGrid n ℚ} (S : G.State) (E : Array (Edge n))
    (j : Fin G.graph.numEdges) :
    flowFastQ S E j = flowFast S E j := rfl

omit [IsStrictOrderedRing K] in
/-- Reading the lines from their array gives the same flows. -/
theorem flowFast_eq (S : G.State) : S.flowFast G.graph.edges.toArray = S.flow := by
  funext j; simp [flowFast, flow, FinGraph.edge]

end State

/-- Kirchhoff's law at every bus but the slack, for flows `q` and injections `P`, checked in
one pass over the lines and one over the buses (fast on large grids). -/
def kclB [DecidableEq K] (G : DCGrid n K) (q : Fin G.graph.numEdges → K) (P : Fin n → K) :
    Bool :=
  let A := G.graph.outflowArr q
  (List.finRange n).all fun i => decide (i = G.slack) || decide (A[i.val]?.getD 0 = P i)

/-- The checker's `kclBQ` (over `ℚ`, in `Defs`) is `kclB`. -/
theorem kclBQ_eq (G : DCGrid n ℚ) (q : Fin G.graph.numEdges → ℚ) (P : Fin n → ℚ) :
    kclBQ G q P = kclB G q P := by simp only [kclBQ, kclB, Englib.FinGraph.outflowArrQ_eq]

omit [IsStrictOrderedRing K] in
/-- **The one-pass check is exact.** -/
theorem kclB_iff [DecidableEq K] (q : Fin G.graph.numEdges → K) (P : Fin n → K) :
    G.kclB q P = true ↔ ∀ i, i ≠ G.slack → G.graph.netOutflow q i = P i := by
  simp only [kclB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    decide_eq_true_eq, FinGraph.outflowArr_eq]
  exact forall_congr' fun i => by tauto

namespace State

/-- Whether a state is valid, in one pass (fast on large grids): the slack angle is `0`, then
`kclB` on the flows. It means `S.Valid` (`validB_iff`). -/
def validB [DecidableEq K] (S : G.State) : Bool :=
  decide (S.angle G.slack = 0) && G.kclB (fun j => S.flowFast G.graph.edges.toArray j) G.injection

/-- The checker's `validBQ` (over `ℚ`, in `Defs`) is `validB`. -/
theorem validBQ_eq {G : DCGrid n ℚ} (S : G.State) :
    validBQ S = validB S :=
  by simp only [validBQ, validB, Englib.DCGrid.State.flowFastQ_eq, Englib.DCGrid.kclBQ_eq]

omit [IsStrictOrderedRing K] in
/-- **The one-pass validity check is exact.** -/
theorem validB_iff [DecidableEq K] (S : G.State) : S.validB = true ↔ S.Valid := by
  rw [validB, Bool.and_eq_true, decide_eq_true_eq, kclB_iff, flowFast_eq]; rfl

/-- Whether a state is valid is decided in one pass (fast on large grids). -/
instance [DecidableEq K] (S : G.State) : Decidable S.Valid :=
  decidable_of_iff _ (validB_iff S)

instance (S : G.State) : Decidable S.WithinLimits := by
  unfold WithinLimits; infer_instance

variable {S : G.State}

omit [IsStrictOrderedRing K] in
/-- A valid state conserves power at every bus. -/
theorem Valid.conserves (h : S.Valid) : G.graph.Conserves S.flow S.injections := by
  intro i
  unfold injections
  by_cases hi : i = G.slack
  · subst hi; simp [slackInjection]
  · simp [hi, h.2 i hi]

/-- **Balance**: the slack injection is minus the sum of all other
injections (generation equals load in the lossless model). -/
theorem Valid.slack_balance (h : S.Valid) :
    S.slackInjection = -∑ i ∈ univ.erase G.slack, G.injection i := by
  have hs := h.conserves.sum_eq_zero
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.slack)] at hs
  have : ∑ i ∈ univ.erase G.slack, S.injections i = ∑ i ∈ univ.erase G.slack, G.injection i :=
    Finset.sum_congr rfl fun i hi => by simp [injections, Finset.ne_of_mem_erase hi]
  rw [this] at hs
  have h0 : S.injections G.slack = S.slackInjection := by simp [injections]
  rw [h0] at hs
  linarith

omit [IsStrictOrderedRing K] in
/-- **Tellegen for the DC model**: `Σᵢ θ i · P i = Σₑ (f e)² / b e`. -/
theorem Valid.angle_power (h : S.Valid) :
    ∑ i, S.angle i * S.injections i = ∑ j, S.flow j ^ 2 / G.susceptance j := by
  rw [← h.conserves.tellegen S.angle]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb := (G.susceptance_pos j).ne'
  unfold flow
  field_simp

/-- The angle-weighted injections are nonnegative. -/
theorem Valid.angle_power_nonneg (h : S.Valid) : 0 ≤ ∑ i, S.angle i * S.injections i := by
  rw [h.angle_power]
  exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (G.susceptance_pos j).le

/-- **Balance for any flow pattern**: if `q` satisfies Kirchhoff's law at
every bus except the slack, the slack injection is minus the sum of the
others. -/
theorem slack_balance_of {q : Fin G.graph.numEdges → K}
    (h : ∀ i, i ≠ G.slack → G.graph.netOutflow q i = G.injection i) :
    G.graph.netOutflow q G.slack = -∑ i ∈ univ.erase G.slack, G.injection i := by
  have hs := G.graph.sum_netOutflow q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.slack)] at hs
  have : ∑ i ∈ univ.erase G.slack, G.graph.netOutflow q i =
      ∑ i ∈ univ.erase G.slack, G.injection i :=
    Finset.sum_congr rfl fun i hi => h i (Finset.ne_of_mem_erase hi)
  rw [this] at hs
  linarith

/-- Line flows with line `k` out of service. -/
def flowWithout (S : G.State) (k j : Fin G.graph.numEdges) : K :=
  if j = k then 0 else S.flow j

/-- The checker's `flowWithoutQ` (over `ℚ`, in `Defs`) is `flowWithout`. -/
theorem flowWithoutQ_eq {G : DCGrid n ℚ} (S : G.State) (k j : Fin G.graph.numEdges) :
    flowWithoutQ S k j = flowWithout S k j :=
  by simp only [flowWithoutQ, flowWithout, Englib.DCGrid.State.flowQ_eq]

/-- A post-contingency DC power flow solution with line `k` out of service. -/
def ValidWithout (S : G.State) (k : Fin G.graph.numEdges) : Prop :=
  S.angle G.slack = 0 ∧
    ∀ i, i ≠ G.slack → G.graph.netOutflow (fun j => S.flowWithout k j) i = G.injection i

/-- The checker's `ValidWithoutQ` (over `ℚ`, in `Defs`) is `ValidWithout`. -/
theorem ValidWithoutQ_eq {G : DCGrid n ℚ} (S : G.State) (k : Fin G.graph.numEdges) :
    ValidWithoutQ S k = ValidWithout S k := by
  simp only [ValidWithoutQ, ValidWithout, Englib.DCGrid.State.flowWithoutQ_eq,
      Englib.FinGraph.netOutflowQ_eq]

/-- After the outage of line `k`, every remaining line is within `F`. -/
def WithinLimitsWithout (S : G.State) (k : Fin G.graph.numEdges)
    (F : Fin G.graph.numEdges → K) : Prop :=
  ∀ j, j ≠ k → |S.flow j| ≤ F j

/-- The checker's `WithinLimitsWithoutQ` (over `ℚ`, in `Defs`) is `WithinLimitsWithout`. -/
theorem WithinLimitsWithoutQ_eq {G : DCGrid n ℚ} (S : G.State) (k : Fin G.graph.numEdges)
    (F : Fin G.graph.numEdges → ℚ) :
    WithinLimitsWithoutQ S k F = WithinLimitsWithout S k F := by
  simp only [WithinLimitsWithoutQ, WithinLimitsWithout, Englib.DCGrid.State.flowQ_eq,
      Rat.abs_eq_abs]

/-- Whether a state is valid after the outage of line `k`, in one pass. It means
`S.ValidWithout k` (`validWithoutB_iff`). -/
def validWithoutB [DecidableEq K] (S : G.State) (k : Fin G.graph.numEdges) : Bool :=
  decide (S.angle G.slack = 0) && G.kclB (fun j => if j = k then 0 else
      S.flowFast G.graph.edges.toArray j) G.injection

/-- The checker's `validWithoutBQ` (over `ℚ`, in `Defs`) is `validWithoutB`. -/
theorem validWithoutBQ_eq {G : DCGrid n ℚ} (S : G.State) (k : Fin G.graph.numEdges) :
    validWithoutBQ S k = validWithoutB S k := by
  simp only [validWithoutBQ, validWithoutB, Englib.DCGrid.State.flowFastQ_eq,
      Englib.DCGrid.kclBQ_eq]

omit [IsStrictOrderedRing K] in
/-- **The one-pass check after an outage is exact.** -/
theorem validWithoutB_iff [DecidableEq K] (S : G.State) (k : Fin G.graph.numEdges) :
    S.validWithoutB k = true ↔ S.ValidWithout k := by
  rw [validWithoutB, Bool.and_eq_true, decide_eq_true_eq, kclB_iff, flowFast_eq]; rfl

/-- Whether a state is valid after the outage of line `k` is decided in one pass. -/
instance [DecidableEq K] (S : G.State) (k : Fin G.graph.numEdges) :
    Decidable (S.ValidWithout k) :=
  decidable_of_iff _ (validWithoutB_iff S k)

instance (S : G.State) (k : Fin G.graph.numEdges) (F : Fin G.graph.numEdges → K) :
    Decidable (S.WithinLimitsWithout k F) := by
  unfold WithinLimitsWithout; infer_instance

/-- After an outage the slack generator still balances the other injections. -/
theorem ValidWithout.slack_balance {k : Fin G.graph.numEdges} (h : S.ValidWithout k) :
    G.graph.netOutflow (S.flowWithout k) G.slack =
      -∑ i ∈ univ.erase G.slack, G.injection i :=
  slack_balance_of h.2

end State

/-- **N−1 security** with emergency limits `F`: the base case is a valid power
flow within the normal limits, and for every single line outage `k` the
state `post k` is a valid post-contingency power flow within `F`. -/
def N1Secure (G : DCGrid n K) (base : G.State) (post : Fin G.graph.numEdges → G.State)
    (F : Fin G.graph.numEdges → K) : Prop :=
  base.Valid ∧ base.WithinLimits ∧
    ∀ k, (post k).ValidWithout k ∧ (post k).WithinLimitsWithout k F

/-- The checker's `N1SecureQ` (over `ℚ`, in `Defs`) is `N1Secure`. -/
theorem N1SecureQ_eq (G : DCGrid n ℚ) (base : G.State) (post : Fin G.graph.numEdges → G.State)
    (F : Fin G.graph.numEdges → ℚ) :
    N1SecureQ G base post F = N1Secure G base post F := by
  simp only [N1SecureQ, N1Secure, Englib.DCGrid.State.ValidQ_eq,
      Englib.DCGrid.State.WithinLimitsQ_eq, Englib.DCGrid.State.ValidWithoutQ_eq,
      Englib.DCGrid.State.WithinLimitsWithoutQ_eq]

/-- N−1 security checked in one pass per state (`validB`, `validWithoutB`). It means
`G.N1Secure base post F` (`n1SecureB_iff`). -/
def n1SecureB [DecidableEq K] (G : DCGrid n K) (base : G.State)
    (post : Fin G.graph.numEdges → G.State) (F : Fin G.graph.numEdges → K) : Bool :=
  base.validB && decide base.WithinLimits && (List.finRange G.graph.numEdges).all fun k =>
    (post k).validWithoutB k && decide ((post k).WithinLimitsWithout k F)

/-- The checker's `n1SecureBQ` (over `ℚ`, in `Defs`) is `n1SecureB`. -/
theorem n1SecureBQ_eq (G : DCGrid n ℚ) (base : G.State) (post : Fin G.graph.numEdges → G.State)
    (F : Fin G.graph.numEdges → ℚ) :
    n1SecureBQ G base post F = n1SecureB G base post F := by
  simp only [n1SecureBQ, n1SecureB, Englib.DCGrid.State.WithinLimitsQ_eq,
      Englib.DCGrid.State.validBQ_eq, Englib.DCGrid.State.WithinLimitsWithoutQ_eq,
      Englib.DCGrid.State.validWithoutBQ_eq]

omit [IsStrictOrderedRing K] in
/-- **The N−1 check is exact.** -/
theorem n1SecureB_iff [DecidableEq K] (G : DCGrid n K) (base : G.State)
    (post : Fin G.graph.numEdges → G.State) (F : Fin G.graph.numEdges → K) :
    G.n1SecureB base post F = true ↔ G.N1Secure base post F := by
  simp only [n1SecureB, N1Secure, Bool.and_eq_true, decide_eq_true_eq, State.validB_iff,
    State.validWithoutB_iff, List.all_eq_true, List.mem_finRange, true_implies, and_assoc]

instance [DecidableEq K] (G : DCGrid n K) (base : G.State) (post : Fin G.graph.numEdges → G.State)
    (F : Fin G.graph.numEdges → K) : Decidable (G.N1Secure base post F) :=
  decidable_of_iff _ (n1SecureB_iff G base post F)

omit [IsStrictOrderedRing K] in
/-- In an N−1 secure grid, after the outage of any line `k`, every remaining
line carries at most its emergency limit. -/
theorem N1Secure.post_within_limits {base : G.State} {post : Fin G.graph.numEdges → G.State}
    {F : Fin G.graph.numEdges → K} (h : G.N1Secure base post F) (k j : Fin G.graph.numEdges)
    (hj : j ≠ k) : |(post k).flow j| ≤ F j :=
  (h.2.2 k).2 j hj

/-! ### Generator outages and redispatch -/

variable {g : ℕ} (gens : Fin g → Generator n K)

/-- Sum of the participation factors of the generators other than `k`. -/
def shareDen (k : Fin g) : K := ∑ j, if j = k then 0 else (gens j).participation

/-- The checker's `shareDenQ` (over `ℚ`, in `Defs`) is `shareDen`. -/
theorem shareDenQ_eq (gens : Fin g → Generator n ℚ) (k : Fin g) :
    shareDenQ gens k = shareDen gens k := by simp only [shareDenQ, shareDen, Fin.sum_ofFn]

/-- Output of generator `j` after generator `k` trips: `0` for `k`; otherwise
the base output plus its share `α j / Σ_{l ≠ k} α l` of the lost output. -/
def postOutput (k j : Fin g) : K :=
  if j = k then 0
  else (gens j).output + (gens j).participation * ((gens k).output / shareDen gens k)

/-- The checker's `postOutputQ` (over `ℚ`, in `Defs`) is `postOutput`. -/
theorem postOutputQ_eq (gens : Fin g → Generator n ℚ) (k j : Fin g) :
    postOutputQ gens k j = postOutput gens k j :=
  by simp only [postOutputQ, postOutput, Englib.DCGrid.shareDenQ_eq]

/-- Injections after the outage of generator `k`: each bus changes by the
change of output of its generators. -/
def redispatch (G : DCGrid n K) (k : Fin g) (i : Fin n) : K :=
  G.injection i + ∑ j, if (gens j).bus = i then postOutput gens k j - (gens j).output else 0

/-- The checker's `redispatchQ` (over `ℚ`, in `Defs`) is `redispatch`. -/
theorem redispatchQ_eq (gens : Fin g → Generator n ℚ) (G : DCGrid n ℚ) (k : Fin g) (i : Fin n) :
    redispatchQ gens G k i = redispatch gens G k i :=
  by simp only [redispatchQ, redispatch, Englib.DCGrid.postOutputQ_eq, Fin.sum_ofFn]

/-- **The lost output is exactly replaced**: if the other generators have
positive total participation, redispatch preserves the total injection. -/
theorem sum_redispatch (G : DCGrid n K) (k : Fin g) (hk : shareDen gens k ≠ 0) :
    ∑ i, redispatch gens G k i = ∑ i, G.injection i := by
  simp only [redispatch, Finset.sum_add_distrib, add_eq_left]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  set c := (gens k).output / shareDen gens k
  have hpt : ∀ j, postOutput gens k j - (gens j).output =
      (if j = k then -(gens k).output else 0) +
        (if j = k then 0 else (gens j).participation * c) := by
    intro j
    by_cases h : j = k
    · subst h; simp [postOutput]
    · simp [postOutput, h, c]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hsum : ∑ j, (if j = k then (0 : K) else (gens j).participation * c) = (gens k).output := by
    have : ∑ j, (if j = k then (0 : K) else (gens j).participation * c) = shareDen gens k * c := by
      rw [shareDen, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [this]
    simp only [c]
    field_simp
  simp only [Finset.mem_univ, ite_true, hsum]
  ring

namespace State

/-- A power flow solution for the injections `P` (slack angle `0`, Kirchhoff's
law at every other bus). -/
def ValidFor (S : G.State) (P : Fin n → K) : Prop :=
  S.angle G.slack = 0 ∧ ∀ i, i ≠ G.slack → G.graph.netOutflow (fun j => S.flow j) i = P i

/-- The checker's `ValidForQ` (over `ℚ`, in `Defs`) is `ValidFor`. -/
theorem ValidForQ_eq {G : DCGrid n ℚ} (S : G.State) (P : Fin n → ℚ) :
    ValidForQ S P = ValidFor S P :=
  by simp only [ValidForQ, ValidFor, Englib.DCGrid.State.flowQ_eq, Englib.FinGraph.netOutflowQ_eq]

/-- Whether a state is valid for the injections `P`, in one pass. It means `S.ValidFor P`
(`validForB_iff`). -/
def validForB [DecidableEq K] (S : G.State) (P : Fin n → K) : Bool :=
  decide (S.angle G.slack = 0) && G.kclB (fun j => S.flowFast G.graph.edges.toArray j) P

/-- The checker's `validForBQ` (over `ℚ`, in `Defs`) is `validForB`. -/
theorem validForBQ_eq {G : DCGrid n ℚ} (S : G.State) (P : Fin n → ℚ) :
    validForBQ S P = validForB S P :=
  by simp only [validForBQ, validForB, Englib.DCGrid.State.flowFastQ_eq, Englib.DCGrid.kclBQ_eq]

omit [IsStrictOrderedRing K] in
/-- **The one-pass check for given injections is exact.** -/
theorem validForB_iff [DecidableEq K] (S : G.State) (P : Fin n → K) :
    S.validForB P = true ↔ S.ValidFor P := by
  rw [validForB, Bool.and_eq_true, decide_eq_true_eq, kclB_iff, flowFast_eq]; rfl

/-- Whether a state is valid for the injections `P` is decided in one pass. -/
instance [DecidableEq K] (S : G.State) (P : Fin n → K) : Decidable (S.ValidFor P) :=
  decidable_of_iff _ (validForB_iff S P)

end State

/-- **Generator N−1 security**: after the outage of any generator `k`, the
state `post k` is a valid power flow for the redispatched injections, every
line is within its emergency limit `F`, and every remaining generator is
within its capacity. -/
def GenSecure (G : DCGrid n K) (post : Fin g → G.State) (F : Fin G.graph.numEdges → K) :
    Prop :=
  ∀ k, (post k).ValidFor (fun i => redispatch gens G k i) ∧ (∀ j, |(post k).flow j| ≤ F j) ∧
    ∀ j, j ≠ k → postOutput gens k j ≤ (gens j).capacity

/-- The checker's `GenSecureQ` (over `ℚ`, in `Defs`) is `GenSecure`. -/
theorem GenSecureQ_eq (gens : Fin g → Generator n ℚ) (G : DCGrid n ℚ) (post : Fin g → G.State)
    (F : Fin G.graph.numEdges → ℚ) :
    GenSecureQ gens G post F = GenSecure gens G post F := by
  simp only [GenSecureQ, GenSecure, Englib.DCGrid.State.flowQ_eq, Englib.DCGrid.postOutputQ_eq,
      Englib.DCGrid.redispatchQ_eq, Englib.DCGrid.State.ValidForQ_eq, Rat.abs_eq_abs]

/-- Generator N−1 security checked in one pass per state (`validForB`). It means
`G.GenSecure gens post F` (`genSecureB_iff`). -/
def genSecureB [DecidableEq K] (G : DCGrid n K) (post : Fin g → G.State)
    (F : Fin G.graph.numEdges → K) : Bool :=
  (List.finRange g).all fun k =>
    (post k).validForB (fun i => redispatch gens G k i) &&
      decide (∀ j, |(post k).flow j| ≤ F j) &&
      decide (∀ j, j ≠ k → postOutput gens k j ≤ (gens j).capacity)

/-- The checker's `genSecureBQ` (over `ℚ`, in `Defs`) is `genSecureB`. -/
theorem genSecureBQ_eq (gens : Fin g → Generator n ℚ) (G : DCGrid n ℚ) (post : Fin g → G.State)
    (F : Fin G.graph.numEdges → ℚ) :
    genSecureBQ gens G post F = genSecureB gens G post F := by
  simp only [genSecureBQ, genSecureB, Englib.DCGrid.State.flowQ_eq, Englib.DCGrid.postOutputQ_eq,
      Englib.DCGrid.redispatchQ_eq, Englib.DCGrid.State.validForBQ_eq, Rat.abs_eq_abs]

omit [IsStrictOrderedRing K] in
/-- **The generator N−1 check is exact.** -/
theorem genSecureB_iff [DecidableEq K] (G : DCGrid n K) (post : Fin g → G.State)
    (F : Fin G.graph.numEdges → K) :
    genSecureB gens G post F = true ↔ G.GenSecure gens post F := by
  simp only [genSecureB, GenSecure, Bool.and_eq_true, decide_eq_true_eq, State.validForB_iff,
    List.all_eq_true, List.mem_finRange, true_implies, and_assoc]

instance [DecidableEq K] (post : Fin g → G.State) (F : Fin G.graph.numEdges → K) :
    Decidable (G.GenSecure gens post F) :=
  decidable_of_iff _ (genSecureB_iff gens G post F)

variable {gens}

omit [IsStrictOrderedRing K] in
/-- After any generator outage, every line is within its emergency limit. -/
theorem GenSecure.within_limits {post : Fin g → G.State} {F : Fin G.graph.numEdges → K}
    (h : G.GenSecure gens post F) (k : Fin g) (j : Fin G.graph.numEdges) :
    |(post k).flow j| ≤ F j :=
  (h k).2.1 j

omit [IsStrictOrderedRing K] in
/-- After any generator outage, every remaining generator is within capacity. -/
theorem GenSecure.within_capacity {post : Fin g → G.State} {F : Fin G.graph.numEdges → K}
    (h : G.GenSecure gens post F) (k j : Fin g) (hj : j ≠ k) :
    postOutput gens k j ≤ (gens j).capacity :=
  (h k).2.2 j hj

end DCGrid

end Englib
