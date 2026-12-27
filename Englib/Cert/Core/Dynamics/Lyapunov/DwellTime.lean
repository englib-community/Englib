/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Dynamics.Lyapunov.DwellTime.Defs

/-!
# Dwell-time certificates (JSON)

A `dlti-dwell-time` certificate claims that `x[k+1] = A_{s(k)} x[k]` decays whenever any two
switches are at least `dwell` steps apart (`Englib.Core.Dynamics.Lyapunov.DwellTime`):

```json
{ "kind": "dlti-dwell-time",
  "epsilon": {...}, "lambda": {...}, "jump": {...}, "dwell": 6,
  "modes": [ { "A": [[...]], "P": [[...]], "L1": [[...]], "D1": [...],
               "L2": [[...]], "D2": [...] } ],
  "switches": [ { "from": 0, "to": 1, "L": [[...]], "D": [...] } ] }
```

with `P_m − ε I = L1·diag(D1)·L1ᵀ`, `λ P_m − A_mᵀ P_m A_m = L2·diag(D2)·L2ᵀ` for each mode,
and `jump · P_a − P_b = L·diag(D)·Lᵀ` for every ordered pair `a ≠ b` of modes, all diagonals
`≥ 0`; `0 ≤ λ ≤ 1 ≤ jump`, `dwell > 0` and `jump · λ^dwell < 1`.

## Main definitions

* `Cert.DwellTimeLit`, `Cert.DwellModeLit`, `Cert.DwellSwitchLit`: the raw, untrusted schema.
* `Cert.VerifiedDwellTime`, `Cert.verifyDwellTime`, `Cert.verifyDwellTimeJson`.

## Main statements

* `Cert.VerifiedDwellTime.decay_of_dwell`: for every switching sequence with dwell time
  `dwell`, `V(x[k]) ≤ jump θ^{⌊k/dwell⌋} V(x[0])` with `θ = jump λ^dwell < 1`.

## Tags

certificate, dwell time, switched system, multiple Lyapunov functions, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One mode: its matrix, its Lyapunov matrix and the two factorisations. -/
structure DwellModeLit where
  /-- The mode's matrix `A_m`. -/
  A : Array (Array RatLit)
  /-- The mode's Lyapunov matrix `P_m`. -/
  P : Array (Array RatLit)
  /-- Factor of `P_m − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Its diagonal. -/
  D1 : Array RatLit
  /-- Factor of `λ P_m − A_mᵀ P_m A_m`. -/
  L2 : Array (Array RatLit)
  /-- Its diagonal. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- One switch from mode `from` to mode `to`: the factorisation of `jump · P_from − P_to`. -/
structure DwellSwitchLit where
  /-- The mode left. -/
  «from» : Nat
  /-- The mode entered. -/
  «to» : Nat
  /-- Factor of `jump · P_from − P_to`. -/
  L : Array (Array RatLit)
  /-- Its diagonal. -/
  D : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) dwell-time certificate. -/
structure DwellTimeLit where
  /-- Must be `"dlti-dwell-time"`. -/
  kind : String
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- Decay per step in every mode, `0 ≤ λ ≤ 1`. -/
  lambda : RatLit
  /-- Cost of a switch, `jump ≥ 1`. -/
  jump : RatLit
  /-- The dwell time in steps, `> 0`. -/
  dwell : Nat
  /-- The modes, at least two. -/
  modes : Array DwellModeLit
  /-- Every ordered pair of distinct modes. -/
  switches : Array DwellSwitchLit
  deriving FromJson, ToJson, Repr

/-- A verified dwell-time certificate. -/
structure VerifiedDwellTime where
  /-- State dimension. -/
  n : Nat
  /-- Number of modes. -/
  m : Nat
  /-- The modes' matrices. -/
  A : Fin m → Fin n → Fin n → Rat
  /-- The witness. -/
  cert : StateSpace.DwellTimeCertQ m n
  /-- **Proof** of validity. -/
  valid : cert.Valid A

section Parse

/-- The bound on the search for the shortest dwell time named in a message. -/
def dwellSearchLimit : Nat := 1000

/-- The shortest `τ ≤ dwellSearchLimit` with `jump · λ^τ < 1`, for messages. -/
def shortestDwell (lam jump : Rat) : Option Nat :=
  (List.range (dwellSearchLimit + 1)).find? fun t => 0 < t ∧ jump * lam ^ t < 1

/-- Validate a raw dwell-time certificate. -/
def verifyDwellTime (c : DwellTimeLit) : Except String VerifiedDwellTime := do
  unless c.kind = "dlti-dwell-time" do
    throw s!"kind: expected \"dlti-dwell-time\", got \"{c.kind}\""
  let m := c.modes.size
  if m < 2 then throw "modes: a dwell time needs at least two modes"
  let n := (c.modes.getD 0 default).A.size
  needSome "modes[0].A" "state" n
  for j in [0:m] do
    let md := c.modes[j]!
    for (nm, a) in [("A", md.A), ("P", md.P), ("L1", md.L1), ("L2", md.L2)] do
      checkMatrix s!"modes[{j}].{nm}" a n n
    checkVector s!"modes[{j}].D1" md.D1 n
    checkVector s!"modes[{j}].D2" md.D2 n
  for sw in c.switches do
    unless sw.«from» < m ∧ sw.«to» < m ∧ sw.«from» ≠ sw.«to» do
      throw s!"switches: from = {sw.«from»}, to = {sw.«to»} must be two different modes \
        below {m}"
    checkMatrix s!"switch {sw.«from»} → {sw.«to»}: L" sw.L n n
    checkVector s!"switch {sw.«from»} → {sw.«to»}: D" sw.D n
  for a in List.range m do
    for b in List.range m do
      unless a = b ∨ c.switches.any (fun sw => sw.«from» = a ∧ sw.«to» = b) do
        throw s!"switches: the switch from mode {a} to mode {b} is missing (every ordered \
          pair of modes needs one)"
  for (nm, r) in [("epsilon", c.epsilon), ("lambda", c.lambda), ("jump", c.jump)] do
    if r.den = 0 then throw s!"{nm}: zero denominator"
  let mat (a : Array (Array RatLit)) : Fin n → Fin n → Rat := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → Rat := fun i => vecEntry a i
  let md (j : Fin m) : DwellModeLit := c.modes.getD j default
  let sw (a b : Fin m) : DwellSwitchLit :=
    (c.switches.find? fun s => s.«from» = a.val ∧ s.«to» = b.val).getD default
  let A : Fin m → Fin n → Fin n → Rat := fun j => mat (md j).A
  let cert : StateSpace.DwellTimeCertQ m n :=
    { P := fun j => mat (md j).P, eps := c.epsilon.toRat, lam := c.lambda.toRat,
      jump := c.jump.toRat, dwell := c.dwell,
      L₁ := fun j => mat (md j).L1, D₁ := fun j => vec (md j).D1,
      L₂ := fun j => mat (md j).L2, D₂ := fun j => vec (md j).D2,
      L₃ := fun a b => mat (sw a b).L, D₃ := fun a b => vec (sw a b).D }
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.lam ∧ cert.lam ≤ 1) do throw "lambda must satisfy 0 ≤ lambda ≤ 1"
  unless decide (1 ≤ cert.jump) do throw "jump must be at least 1"
  unless 0 < cert.dwell do throw "dwell must be at least 1 step"
  unless decide (cert.jump * cert.lam ^ cert.dwell < 1) do
    let hint := match shortestDwell cert.lam cert.jump with
      | some t => s!"; with this lambda and jump the shortest dwell time is {t} steps"
      | none => s!"; with this lambda and jump no dwell time up to {dwellSearchLimit} steps \
          works"
    let v := cert.jump * cert.lam ^ cert.dwell
    throw s!"jump·lambda^dwell = {v} ≈ {Float.ofInt v.num / Float.ofNat v.den} ≥ 1: in \
      {cert.dwell} steps a mode does not win back what a switch costs{hint}"
  for j in List.finRange m do
    if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ j i < 0)) then
      throw s!"modes[{j}].D1[{i}] is negative"
    if let some i := (List.finRange n).find? (fun i => decide (cert.D₂ j i < 0)) then
      throw s!"modes[{j}].D2[{i}] is negative"
    unless decide (MatQ.Same (MatQ.sub (cert.P j) (MatQ.smul cert.eps MatQ.one))
        (MatQ.ldl (cert.L₁ j) (cert.D₁ j))) do
      throw s!"mode {j}: P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
    unless decide (MatQ.Same (StateSpace.DwellTimeCertQ.decayMatrix (A j) (cert.P j) cert.lam)
        (MatQ.ldl (cert.L₂ j) (cert.D₂ j))) do
      throw s!"mode {j}: lambda·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ (mode {j} does not decay at \
        lambda = {cert.lam} with its P)"
  for a in List.finRange m do
    for b in List.finRange m do
      if a ≠ b then
        if let some i := (List.finRange n).find? (fun i => decide (cert.D₃ a b i < 0)) then
          throw s!"switch {a} → {b}: D[{i}] is negative"
        unless decide (MatQ.Same (MatQ.sub (MatQ.smul cert.jump (cert.P a)) (cert.P b))
            (MatQ.ldl (cert.L₃ a b) (cert.D₃ a b))) do
          throw s!"switch {a} → {b}: jump·P_{a} - P_{b} ≠ L·diag(D)·Lᵀ (a switch from mode \
            {a} to mode {b} may cost more than jump = {cert.jump})"
  if h : cert.Valid A then pure ⟨n, m, A, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyDwellTime` it. -/
def verifyDwellTimeJson (s : String) : Except String VerifiedDwellTime := do
  verifyDwellTime (← fromJson? (α := DwellTimeLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsLyapunovDwellTime

open Englib.Run Englib.Cert

/-- Checks `dlti-dwell-time` certificates. -/
def checkDltiDwellTime : KindCheck := .custom fun kind contents report => do
  match verifyDwellTimeJson contents with
  | .ok V =>
    let c := V.cert
    let theta := c.jump * c.lam ^ c.dwell
    let approx (r : Rat) : Float := Float.ofInt r.num / Float.ofNat r.den
    report true [("kind", kind), ("verdict", "stable-with-dwell-time"), ("states", V.n),
      ("modes", V.m), ("dwell", c.dwell), ("lambda", toString c.lam),
      ("jump", toString c.jump), ("theta", toString theta),
      ("thetaApprox", toJson (approx theta))]
      (s!"  (stable when any two switches are at least {c.dwell} steps apart: " ++
        s!"V(x_k) ≤ jump · theta^(k/{c.dwell}) V(x_0), theta = jump·lambda^{c.dwell} ≈ " ++
        s!"{approx theta}, lambda = {c.lam}, jump = {c.jump}; modes = {V.m}, " ++
        s!"states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-dwell-time", check := checkDltiDwellTime,
    help :=
      "  kind = dlti-dwell-time: x[k+1] = A_s(k) x[k] decays whenever any two switches are at\n" ++
      "                          least dwell steps apart (one Lyapunov matrix per mode)\n" }]

end Englib.Cert.Kinds.CoreDynamicsLyapunovDwellTime
