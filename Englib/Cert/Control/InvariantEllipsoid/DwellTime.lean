/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.InvariantEllipsoid
public import Englib.Control.InvariantEllipsoid.DwellTime

/-!
# Dwell-time certificates with disturbances (JSON)

A `dlti-dwell-time-disturbance` certificate claims that `x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]`
stays bounded, `V(x[k]) ≤ jump · level`, for every switching sequence whose switches are at
least `dwell` steps apart and every disturbance with `|w[k]|² ≤ mu`, from `V(x[0]) ≤ level`
(`Englib.Control.InvariantEllipsoid.DwellTime`):

```json
{ "kind": "dlti-dwell-time-disturbance",
  "epsilon": {...}, "lambda": {...}, "kappa": {...}, "mu": {...}, "jump": {...},
  "level": {...}, "dwell": 8,
  "modes": [ { "A": [[...]], "B": [[...]], "P": [[...]], "L1": [[...]], "D1": [...],
               "LM": [[...]], "DM": [...] } ],
  "switches": [ { "from": 0, "to": 1, "L": [[...]], "D": [...] } ] }
```

with, for each mode, `P − ε I = L1·diag(D1)·L1ᵀ` and the invariance matrix
`[[λP − AᵀPA, −AᵀPB], [·, κI − BᵀPB]] = LM·diag(DM)·LMᵀ`, and for every ordered pair `a ≠ b`,
`jump · P_a − P_b = L·diag(D)·Lᵀ`, all diagonals `≥ 0`; `0 ≤ λ < 1 ≤ jump`, `jump λ^dwell ≤ 1`
and `κ μ ≤ (1 − λ)(1 − jump λ^dwell) level`.

## Main definitions

* `Cert.DisturbedDwellLit`, `Cert.DisturbedDwellModeLit`, `Cert.DisturbedDwellSwitchLit`: the
  raw, untrusted schema.
* `Cert.VerifiedDisturbedDwell`, `Cert.verifyDisturbedDwellJson`.

## Main statements

* `Cert.VerifiedDisturbedDwell.sq_le`: every state obeys
  `x[k]ᵢ² ≤ (P_{s(k)}⁻¹)ᵢᵢ · jump · level`.

## Tags

certificate, dwell time, bounded disturbance, switched system, JSON
-/

@[expose] public section

open Englib.Run Matrix Englib.StateSpace

namespace Englib.Cert

/-- One mode: its matrices, its Lyapunov matrix and the two factorisations. -/
structure DisturbedDwellModeLit where
  /-- The mode's closed-loop matrix `A_m`, `n × n`. -/
  A : Array (Array RatLit)
  /-- The mode's disturbance input `B_m`, `n × m` (the same `m` in every mode). -/
  B : Array (Array RatLit)
  /-- The mode's Lyapunov matrix `P_m`. -/
  P : Array (Array RatLit)
  /-- Factor of `P_m − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Its diagonal. -/
  D1 : Array RatLit
  /-- Factor of the mode's invariance matrix. -/
  LM : Array (Array RatLit)
  /-- Its diagonal. -/
  DM : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- One switch: the factorisation of `jump · P_from − P_to`. -/
structure DisturbedDwellSwitchLit where
  /-- The mode left. -/
  «from» : Nat
  /-- The mode entered. -/
  «to» : Nat
  /-- Factor of `jump · P_from − P_to`. -/
  L : Array (Array RatLit)
  /-- Its diagonal. -/
  D : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) dwell-time certificate with disturbances. -/
structure DisturbedDwellLit where
  /-- Must be `"dlti-dwell-time-disturbance"`. -/
  kind : String
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- Decay per step in every mode, `0 ≤ λ < 1`. -/
  lambda : RatLit
  /-- Weight of the disturbance. -/
  kappa : RatLit
  /-- Bound on `|w|²` at each step. -/
  mu : RatLit
  /-- Cost of a switch, `jump ≥ 1`. -/
  jump : RatLit
  /-- The level `ℓ` of the start; the bound is `jump · ℓ`. -/
  level : RatLit
  /-- The dwell time in steps. -/
  dwell : Nat
  /-- The modes, at least two. -/
  modes : Array DisturbedDwellModeLit
  /-- Every ordered pair of different modes. -/
  switches : Array DisturbedDwellSwitchLit
  deriving FromJson, ToJson, Repr

/-- A verified dwell-time certificate with disturbances, with the inverse of each `P_m`. -/
structure VerifiedDisturbedDwell where
  /-- State dimension. -/
  n : ℕ
  /-- Number of disturbance inputs. -/
  m : ℕ
  /-- Number of modes. -/
  r : ℕ
  /-- The modes (`C` and `D` unused). -/
  G : Fin r → StateSpace ℚ (Fin n) (Fin m) (Fin m)
  /-- The witness. -/
  cert : DisturbedDwellCert (Fin r) (Fin n) (Fin m) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid G
  /-- `P_m⁻¹`, computed by the checker. -/
  Q : Fin r → Matrix (Fin n) (Fin n) ℚ
  /-- **Proof** that each `Q m` is the inverse: `P_m · Q_m = 1`. -/
  hQ : ∀ j, cert.P j * Q j = 1

/-- From `V_{s(0)}(x[0]) ≤ level`, for every switching sequence with dwell time `dwell` and
every disturbance with `|w[k]|² ≤ mu`, `x[k]ᵢ² ≤ (P_{s(k)}⁻¹)ᵢᵢ · jump · level`. -/
theorem VerifiedDisturbedDwell.sq_le (V : VerifiedDisturbedDwell) {s : ℕ → Fin V.r}
    {x : ℕ → Fin V.n → ℚ} {w : ℕ → Fin V.m → ℚ}
    (hx : ∀ k, x (k + 1) = (V.G (s k)).step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ V.cert.mu)
    (hs : HasDwellTime s V.cert.dwell) (h0 : quadForm (V.cert.P (s 0)) (x 0) ≤ V.cert.level)
    (k : ℕ) (i : Fin V.n) : x k i ^ 2 ≤ V.Q (s k) i i * (V.cert.jump * V.cert.level) :=
  V.valid.sq_le_inv V.hQ hx hw hs h0 k i

section Parse

/-- The bound on the search for the shortest dwell time named in a message. -/
def disturbedDwellSearchLimit : ℕ := 1000

/-- Validate a raw dwell-time certificate with disturbances. -/
def verifyDisturbedDwell (c : DisturbedDwellLit) : Except String VerifiedDisturbedDwell := do
  unless c.kind = "dlti-dwell-time-disturbance" do
    throw s!"kind: expected \"dlti-dwell-time-disturbance\", got \"{c.kind}\""
  let r := c.modes.size
  if r < 2 then throw "modes: a dwell time needs at least two modes"
  let n := (c.modes.getD 0 default).A.size
  let m := ((c.modes.getD 0 default).B.getD 0 #[]).size
  for j in [0:r] do
    let md := c.modes[j]!
    for (nm, a) in [("A", md.A), ("P", md.P), ("L1", md.L1)] do
      checkMatrix s!"modes[{j}].{nm}" a n n
    checkMatrix s!"modes[{j}].B" md.B n m
    checkVector s!"modes[{j}].D1" md.D1 n
    checkMatrix s!"modes[{j}].LM" md.LM (n + m) (n + m)
    checkVector s!"modes[{j}].DM" md.DM (n + m)
  for sw in c.switches do
    unless sw.«from» < r ∧ sw.«to» < r ∧ sw.«from» ≠ sw.«to» do
      throw s!"switches: from = {sw.«from»}, to = {sw.«to»} must be two different modes \
        below {r}"
    checkMatrix s!"switch {sw.«from»} → {sw.«to»}: L" sw.L n n
    checkVector s!"switch {sw.«from»} → {sw.«to»}: D" sw.D n
  for a in List.range r do
    for b in List.range r do
      unless a = b ∨ c.switches.any (fun sw => sw.«from» = a ∧ sw.«to» = b) do
        throw s!"switches: the switch from mode {a} to mode {b} is missing (every ordered \
          pair of modes needs one)"
  for (nm, x) in [("epsilon", c.epsilon), ("lambda", c.lambda), ("kappa", c.kappa),
      ("mu", c.mu), ("jump", c.jump), ("level", c.level)] do
    if x.den = 0 then throw s!"{nm}: zero denominator"
  let mat {a b : ℕ} (x : Array (Array RatLit)) : Matrix (Fin a) (Fin b) ℚ :=
    fun i k => entry x i k
  let vec {a : ℕ} (x : Array RatLit) : Fin a → ℚ := fun i => vecEntry x i
  let idx : Fin n ⊕ Fin m → ℕ := Sum.elim (·.val) (n + ·.val)
  let md (j : Fin r) : DisturbedDwellModeLit := c.modes.getD j default
  let sw (a b : Fin r) : DisturbedDwellSwitchLit :=
    (c.switches.find? fun s => s.«from» = a.val ∧ s.«to» = b.val).getD default
  let G : Fin r → StateSpace ℚ (Fin n) (Fin m) (Fin m) :=
    fun j => ⟨mat (md j).A, mat (md j).B, 0, 0⟩
  let cert : DisturbedDwellCert (Fin r) (Fin n) (Fin m) ℚ :=
    { P := fun j => mat (md j).P, eps := c.epsilon.toRat, lam := c.lambda.toRat,
      kappa := c.kappa.toRat, mu := c.mu.toRat, jump := c.jump.toRat,
      level := c.level.toRat, dwell := c.dwell,
      L₁ := fun j => mat (md j).L1, D₁ := fun j => vec (md j).D1,
      L := fun j a b => entry (md j).LM (idx a) (idx b), D := fun j a => vecEntry (md j).DM (idx a),
      L₃ := fun a b => mat (sw a b).L, D₃ := fun a b => vec (sw a b).D }
  let approx (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.lam ∧ cert.lam < 1) do throw "lambda must satisfy 0 ≤ lambda < 1"
  unless decide (1 ≤ cert.jump) do throw "jump must be at least 1"
  unless 0 < cert.dwell do throw "dwell must be at least 1 step"
  unless decide (0 ≤ cert.kappa ∧ 0 ≤ cert.mu) do throw "kappa and mu must be nonnegative"
  unless decide (0 < cert.level) do throw "level must be > 0"
  let θ := cert.jump * cert.lam ^ cert.dwell
  unless decide (θ ≤ 1) do
    let hint := match (List.range (disturbedDwellSearchLimit + 1)).find?
        (fun t => 0 < t ∧ cert.jump * cert.lam ^ t < 1) with
      | some t => s!"; with this lambda and jump the shortest dwell time is {t} steps"
      | none => s!"; with this lambda and jump no dwell time up to \
          {disturbedDwellSearchLimit} steps works"
    throw s!"jump·lambda^dwell = {θ} ≈ {approx θ} > 1: in {cert.dwell} steps a mode does \
      not win back what a switch costs{hint}"
  let room := (1 - cert.lam) * (1 - θ) * cert.level
  unless decide (cert.kappa * cert.mu ≤ room) do
    let need := if θ < 1 then s!"; the smallest level these allow is \
        kappa·mu/((1 − lambda)(1 − jump·lambda^dwell)) ≈ \
        {approx (cert.kappa * cert.mu / ((1 - cert.lam) * (1 - θ)))}" else ""
    throw s!"kappa·mu = {cert.kappa * cert.mu} ≈ {approx (cert.kappa * cert.mu)} > \
      (1 − lambda)(1 − jump·lambda^dwell)·level ≈ {approx room}: between two switches the \
      disturbance may push V above level{need}"
  for j in List.finRange r do
    if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ j i < 0)) then
      throw s!"modes[{j}].D1[{i}] is negative"
    unless decide (cert.P j - cert.eps • 1 =
        cert.L₁ j * Matrix.diagonal (cert.D₁ j) * (cert.L₁ j)ᵀ) do
      throw s!"mode {j}: P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
    let M := invMatrix (G j) (cert.P j) cert.lam cert.kappa
    if let some d := ellipsoidDiagnostic M "lambda" then throw s!"mode {j}: {d}"
    if let some a := (List.range (n + m)).find? (fun a => decide (vecEntry (md j).DM a < 0))
    then throw s!"modes[{j}].DM[{a}] is negative"
    unless decide (M = cert.L j * Matrix.diagonal (cert.D j) * (cert.L j)ᵀ) do
      throw s!"mode {j}: the invariance matrix of P, lambda and kappa ≠ LM·diag(DM)·LMᵀ \
        (mode {j} is not shown to decay at lambda under the disturbance with its P)"
  for a in List.finRange r do
    for b in List.finRange r do
      if a ≠ b then
        if let some i := (List.finRange n).find? (fun i => decide (cert.D₃ a b i < 0)) then
          throw s!"switch {a} → {b}: D[{i}] is negative"
        unless decide (cert.jump • cert.P a - cert.P b =
            cert.L₃ a b * Matrix.diagonal (cert.D₃ a b) * (cert.L₃ a b)ᵀ) do
          throw s!"switch {a} → {b}: jump·P_{a} - P_{b} ≠ L·diag(D)·Lᵀ (a switch from mode \
            {a} to mode {b} may cost more than jump = {cert.jump})"
  let inv (j : Fin r) : Matrix (Fin n) (Fin n) ℚ :=
    match invertQ? (Array.ofFn fun i => Array.ofFn fun k => cert.P j i k) with
    | some g => fun i k => (g.getD i #[]).getD k 0
    | none => 0
  if hQ : ∀ j, cert.P j * inv j = 1 then
    if h : cert.Valid G then pure ⟨n, m, r, G, cert, h, inv, hQ⟩
    else throw "certificate invalid"
  else throw "some P_m is not invertible (internal: the inverse found does not check)"

/-- Parse a JSON string and `verifyDisturbedDwell` it. -/
def verifyDisturbedDwellJson (s : String) : Except String VerifiedDisturbedDwell := do
  verifyDisturbedDwell (← fromJson? (α := DisturbedDwellLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlInvariantEllipsoidDwellTime

open Englib.Run Englib.Cert

/-- Checks `dlti-dwell-time-disturbance` certificates. -/
def checkDltiDwellTimeDisturbance : KindCheck := .custom fun kind contents report => do
  match verifyDisturbedDwellJson contents with
  | .ok V =>
    let c := V.cert
    let bound := c.jump * c.level
    let factor : Fin V.n → ℚ := fun i =>
      ((List.finRange V.r).map fun j => V.Q j i i).foldl max 0 * bound
    let sq (r : ℚ) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
    let stateText := ", ".intercalate ((List.finRange V.n).map fun i =>
      s!"|x_{i}| ≤ {sq (factor i)}")
    report true [("kind", kind), ("verdict", "bounded-with-dwell-time"), ("states", V.n),
      ("disturbances", V.m), ("modes", V.r), ("dwell", c.dwell),
      ("lambda", toString c.lam), ("jump", toString c.jump), ("mu", toString c.mu),
      ("level", toString c.level), ("bound", toString bound),
      ("stateBounds2", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
      (s!"  (bounded when any two switches are at least {c.dwell} steps apart and " ++
        s!"|w|² ≤ mu = {c.mu} at each step: from V(x_0) ≤ level = {c.level}, " ++
        s!"V(x_k) ≤ jump·level ≈ {sq bound ^ 2} at every step, so {stateText}; " ++
        s!"modes = {V.r}, states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-dwell-time-disturbance", check := checkDltiDwellTimeDisturbance,
    help :=
      "  kind = dlti-dwell-time-disturbance: x[k+1] = A_s(k) x + B_s(k) w stays bounded when\n" ++
      "                          switches are at least dwell steps apart and |w|^2 <= mu\n" }]

end Englib.Cert.Kinds.ControlInvariantEllipsoidDwellTime
