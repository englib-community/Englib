/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.InvariantEllipsoid.Continuous.Defs
public import Englib.Control.InvariantEllipsoid.Switched.Defs

/-!
# Invariant-ellipsoid certificates (JSON)

A `dlti-invariant-ellipsoid` certificate claims that the ellipsoid `xᵀ P x ≤ 1` is invariant
for the closed loop `x[k+1] = A x[k] + B w[k]` under every disturbance with `|w[k]|² ≤ μ`,
and that every named limit `(h · x)² ≤ b²` holds in it (`Englib.Control.InvariantEllipsoid`).
A `ctlti-invariant-ellipsoid` certificate claims the same for `ẋ = A x + B w`
(`Englib.Control.InvariantEllipsoid.Continuous`). A `dlti-switched-invariant-ellipsoid`
certificate claims it for `x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]` under every switching
sequence, with one invariance factorisation per mode (`Englib.Control.InvariantEllipsoid.Switched`):

```json
{ "kind": "dlti-invariant-ellipsoid",
  "A": [[...]], "B": [[...]], "P": [[...]],
  "lambda": {...}, "kappa": {...}, "mu": {...},
  "LM": [[...]], "DM": [...],
  "limits": [ { "name": "motor command", "h": [...], "b2": {...},
                "L": [[...]], "D": [...] } ],
  "starts": [[...], [...]] }
```

The optional `starts` lists states that must lie in the ellipsoid
(`sᵀPs ≤ 1`, checked exactly), for instance the corners of a box of operating states: the
limits then hold from every state in their convex hull.

(`"alpha"` instead of `"lambda"` in continuous time). `A` is the closed-loop matrix (for a
state feedback `u = K x`, `A = A_plant + B_u K`, and the rows of `K` are the limits on the
commands); `B` is the disturbance input (zero columns for none). `M = LM·diag(DM)·LMᵀ`
(states first, then disturbances) and, for each limit,
`[[b², hᵀ], [h, P]] = L·diag(D)·Lᵀ` (the bound first, then the states), all diagonals `≥ 0`.

## Main definitions

* `Cert.InvariantEllipsoidLit`, `Cert.CTInvariantEllipsoidLit`, `Cert.EllipsoidLimitLit`: the raw,
  untrusted schemas.
* `Cert.VerifiedInvariantEllipsoid`, `Cert.verifyInvariantEllipsoidJson` (discrete).
* `Cert.VerifiedCTInvariantEllipsoid`, `Cert.verifyCTInvariantEllipsoidJson` (continuous).
* `Cert.SwitchedEllipsoidLit`, `Cert.VerifiedSwitchedEllipsoid`,
  `Cert.verifySwitchedEllipsoidJson` (switched, discrete).

## Main statements

In `Englib.Cert.Control.InvariantEllipsoid.Meaning`, with Mathlib:

* `Cert.VerifiedInvariantEllipsoid.limit_le`: from `xᵀPx ≤ 1`, with `|w[k]|² ≤ μ` at every
  step, `(h_j · x[k])² ≤ b_j²` for every limit and every step.
* `Cert.VerifiedCTInvariantEllipsoid.limit_le`: over `ℝ`, the same for every `t ≥ 0`.
* `Cert.VerifiedSwitchedEllipsoid.limit_le`: the same at every step, for every switching
  sequence.
* `Cert.VerifiedInvariantEllipsoid.hull_limit_le`, `Cert.VerifiedSwitchedEllipsoid.hull_limit_le`,
  `Cert.VerifiedCTInvariantEllipsoid.hull_limit_le`: the same from every state in the convex
  hull of the `starts`.
* `Cert.VerifiedSwitchedEllipsoid.robust_limit_le`: the same for every time-varying closed
  loop in the convex hull of the modes (uncertain parameters within bounds).

## Tags

certificate, invariant ellipsoid, actuator saturation, input bounds, JSON
-/

@[expose] public section

open Englib.Run Englib.MatQ

namespace Englib.Cert

/-- Raw (untrusted) limit `(h · x)² ≤ b²` with the factorisation of its matrix. -/
structure EllipsoidLimitLit where
  /-- What is limited, for the messages (for instance `"motor command"`). -/
  name : String
  /-- The row `h`, length `n`. -/
  h : Array RatLit
  /-- The bound `b²` on `(h · x)²`. -/
  b2 : RatLit
  /-- Factor of `[[b², hᵀ], [h, P]]`, `(1 + n) × (1 + n)`. -/
  L : Array (Array RatLit)
  /-- Its diagonal. -/
  D : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) discrete-time invariant-ellipsoid certificate. -/
structure InvariantEllipsoidLit where
  /-- `"dlti-invariant-ellipsoid"`. -/
  kind : String
  /-- Closed-loop matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Disturbance input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- Ellipsoid matrix, `n × n`. -/
  P : Array (Array RatLit)
  /-- Decay factor per step. -/
  lambda : RatLit
  /-- Weight of the disturbance. -/
  kappa : RatLit
  /-- Bound on `|w|²`. -/
  mu : RatLit
  /-- Factor of the invariance matrix, `(n + m) × (n + m)`. -/
  LM : Array (Array RatLit)
  /-- Its diagonal. -/
  DM : Array RatLit
  /-- The limits. -/
  limits : Array EllipsoidLimitLit
  /-- Optional states that must lie in the ellipsoid, each of length `n`. -/
  starts : Option (Array (Array RatLit)) := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) continuous-time invariant-ellipsoid certificate. -/
structure CTInvariantEllipsoidLit where
  /-- `"ctlti-invariant-ellipsoid"`. -/
  kind : String
  /-- Closed-loop matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Disturbance input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- Ellipsoid matrix, `n × n`. -/
  P : Array (Array RatLit)
  /-- Decay rate. -/
  alpha : RatLit
  /-- Weight of the disturbance. -/
  kappa : RatLit
  /-- Bound on `|w|²`. -/
  mu : RatLit
  /-- Factor of the invariance matrix, `(n + m) × (n + m)`. -/
  LM : Array (Array RatLit)
  /-- Its diagonal. -/
  DM : Array RatLit
  /-- The limits. -/
  limits : Array EllipsoidLimitLit
  /-- Optional states that must lie in the ellipsoid, each of length `n`. -/
  starts : Option (Array (Array RatLit)) := none
    deriving FromJson, ToJson, Repr, Inhabited

/-- The continuous certificate in the discrete reader's form (the rate in `lambda`), to share
the shape checks. -/
def CTInvariantEllipsoidLit.toCommon (c : CTInvariantEllipsoidLit) : InvariantEllipsoidLit :=
  ⟨c.kind, c.A, c.B, c.P, c.alpha, c.kappa, c.mu, c.LM, c.DM, c.limits, c.starts⟩

/-- One mode of a switched closed loop: its matrices and its invariance factorisation. -/
structure EllipsoidModeLit where
  /-- The mode's closed-loop matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- The mode's disturbance input, `n × m` (the same `m` in every mode). -/
  B : Array (Array RatLit)
  /-- Factor of the mode's invariance matrix. -/
  LM : Array (Array RatLit)
  /-- Its diagonal. -/
  DM : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) invariant-ellipsoid certificate for a switched closed loop. -/
structure SwitchedEllipsoidLit where
  /-- `"dlti-switched-invariant-ellipsoid"`. -/
  kind : String
  /-- Ellipsoid matrix, common to every mode. -/
  P : Array (Array RatLit)
  /-- Decay factor per step, in every mode. -/
  lambda : RatLit
  /-- Weight of the disturbance. -/
  kappa : RatLit
  /-- Bound on `|w|²`. -/
  mu : RatLit
  /-- The modes, at least one. -/
  modes : Array EllipsoidModeLit
  /-- The limits. -/
  limits : Array EllipsoidLimitLit
  /-- Optional states that must lie in the ellipsoid, each of length `n`. -/
  starts : Option (Array (Array RatLit)) := none
  deriving FromJson, ToJson, Repr

/-- A verified discrete-time invariant-ellipsoid certificate. -/
structure VerifiedInvariantEllipsoid where
  /-- Number of states. -/
  n : Nat
  /-- Number of disturbance inputs. -/
  m : Nat
  /-- Number of limits. -/
  q : Nat
  /-- Names of the limits. -/
  names : Fin q → String
  /-- The closed loop (`C` and `D` unused). -/
  G : DLTIQ n m m
  /-- The witness. -/
  cert : InvariantEllipsoidCertQ n m q
  /-- **Proof** of validity. -/
  valid : cert.Valid G
  /-- The given starting states. -/
  starts : List (Fin n → Rat)
  /-- **Proof** that each is in the ellipsoid. -/
  hstarts : ∀ s ∈ starts, quad cert.P s ≤ 1

/-- A verified continuous-time invariant-ellipsoid certificate. -/
structure VerifiedCTInvariantEllipsoid where
  /-- Number of states. -/
  n : Nat
  /-- Number of disturbance inputs. -/
  m : Nat
  /-- Number of limits. -/
  q : Nat
  /-- Names of the limits. -/
  names : Fin q → String
  /-- The closed loop (`C` and `D` unused). -/
  G : DLTIQ n m m
  /-- The witness. -/
  cert : CTInvariantEllipsoidCertQ n m q
  /-- **Proof** of validity. -/
  valid : cert.Valid G
  /-- The given starting states. -/
  starts : List (Fin n → Rat)
  /-- **Proof** that each is in the ellipsoid. -/
  hstarts : ∀ s ∈ starts, quad cert.P s ≤ 1

/-- A verified invariant-ellipsoid certificate for a switched closed loop. -/
structure VerifiedSwitchedEllipsoid where
  /-- Number of states. -/
  n : Nat
  /-- Number of disturbance inputs. -/
  m : Nat
  /-- Number of modes. -/
  r : Nat
  /-- Number of limits. -/
  q : Nat
  /-- Names of the limits. -/
  names : Fin q → String
  /-- The modes (`C` and `D` unused). -/
  G : Fin r → DLTIQ n m m
  /-- The witness. -/
  cert : SwitchedInvariantEllipsoidCertQ r n m q
  /-- **Proof** of validity. -/
  valid : cert.Valid G
  /-- The given starting states. -/
  starts : List (Fin n → Rat)
  /-- **Proof** that each is in the ellipsoid. -/
  hstarts : ∀ s ∈ starts, quad cert.P s ≤ 1

section Parse

/-- The parts shared by both kinds, checked for shape: the closed loop, `P`, the factor and
diagonal of the invariance matrix (states first, then disturbances), and the limits. -/
structure EllipsoidParts where
  /-- Number of states. -/
  n : Nat
  /-- Number of disturbance inputs. -/
  m : Nat
  /-- Number of limits. -/
  q : Nat
  /-- The closed loop. -/
  G : DLTIQ n m m
  /-- The ellipsoid matrix. -/
  P : (Fin n → Fin n → Rat)
  /-- Factor of the invariance matrix. -/
  L : (Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat)
  /-- Its diagonal. -/
  D : Fin n ⊕ Fin m → Rat
  /-- Names of the limits. -/
  names : Fin q → String
  /-- Rows of the limits. -/
  H : Fin q → Fin n → Rat
  /-- Bounds of the limits. -/
  b2 : Fin q → Rat
  /-- Factors of the limit matrices. -/
  Lb : Fin q → Unit ⊕ Fin n → Unit ⊕ Fin n → Rat
  /-- Their diagonals. -/
  Db : Fin q → Unit ⊕ Fin n → Rat

/-- How far the ellipsoid `xᵀPx ≤ 1` reaches along `h`: `hᵀ P⁻¹ h` (the largest `(h · x)²`
in it), computed by an untrusted inverse; for messages only. -/
def ellipsoidReach {n : Nat} (P : (Fin n → Fin n → Rat)) (h : Fin n → Rat) : Option Rat := do
  let inv ← invertQ? ((Array.finRange n).map fun i => (Array.finRange n).map fun j => P i j)
  let hv := (Array.finRange n).map h
  pure <| (List.range n).foldl (fun s i => (List.range n).foldl (fun s k =>
    s + hv[i]! * (inv[i]!)[k]! * hv[k]!) s) 0

/-- A decimal approximation of `r`, for messages only. -/
def ellipsoidApprox (r : Rat) : String :=
  toString (Float.ofInt r.num / Float.ofNat r.den)

/-- Read and shape-check the parts shared by both kinds. -/
def ellipsoidParts (c : InvariantEllipsoidLit) : Except String EllipsoidParts := do
  let n := c.A.size
  needSome "A" "state" n
  let m := (c.B.getD 0 #[]).size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "P" c.P n n
  checkMatrix "LM" c.LM (n + m) (n + m)
  checkVector "DM" c.DM (n + m)
  if c.kappa.den = 0 then throw "kappa: zero denominator"
  if c.mu.den = 0 then throw "mu: zero denominator"
  if c.mu.toRat < 0 then throw "mu: negative, so no disturbance has this size"
  let q := c.limits.size
  for l in c.limits do
    checkVector s!"limit \"{l.name}\": h" l.h n
    checkMatrix s!"limit \"{l.name}\": L" l.L (1 + n) (1 + n)
    checkVector s!"limit \"{l.name}\": D" l.D (1 + n)
    if l.b2.den = 0 then throw s!"limit \"{l.name}\": b2: zero denominator"
  if let some i := (List.range (n + m)).find? (fun i => decide ((vecEntry c.DM i) < 0)) then
    throw s!"DM[{i}] is negative"
  let mat {r s : Nat} (a : Array (Array RatLit)) : (Fin r → Fin s → Rat) :=
    fun i j => entry a i j
  let idx : Fin n ⊕ Fin m → Nat := Sum.elim (·.val) (n + ·.val)
  let lidx : Unit ⊕ Fin n → Nat := Sum.elim (fun _ => 0) (1 + ·.val)
  let lim (j : Fin q) : EllipsoidLimitLit := c.limits.getD j default
  let G : DLTIQ n m m := ⟨mat c.A, mat c.B, fun _ _ => 0, fun _ _ => 0⟩
  pure ⟨n, m, q, G, mat c.P, fun i j => entry c.LM (idx i) (idx j),
    fun i => vecEntry c.DM (idx i), fun j => (lim j).name, fun j i => vecEntry (lim j).h i,
    fun j => (lim j).b2.toRat, fun j a b => entry (lim j).L (lidx a) (lidx b),
    fun j a => vecEntry (lim j).D (lidx a)⟩

/-- Check the limits and name the first one that fails, with how far the ellipsoid reaches
along it when that can be computed. -/
def checkEllipsoidLimits (e : EllipsoidParts) : Except String Unit := do
  for j in List.finRange e.q do
    let name := e.names j
    unless 0 < e.b2 j do
      throw s!"limit \"{name}\": b2 = {e.b2 j} must be positive"
    let slots : List (Unit ⊕ Fin e.n) := .inl () :: (List.finRange e.n).map .inr
    if let some a := slots.find? (fun a => decide (e.Db j a < 0)) then
      throw s!"limit \"{name}\": D[{Sum.elim (fun _ => 0) (1 + ·.val) a}] is negative"
    let N := InvariantEllipsoidCertQ.limitMatrix e.P (e.H j) (e.b2 j)
    unless decide (Same N (ldl (e.Lb j) (e.Db j))) do
      let reach := match ellipsoidReach e.P (e.H j) with
        | some r => s!": the ellipsoid reaches (h · x)² = {r} ≈ {ellipsoidApprox r} along \
            it, {if e.b2 j < r then "beyond" else "within"} b2 = {e.b2 j}"
        | none => ""
      throw s!"limit \"{name}\": [[b2, hᵀ], [h, P]] ≠ L·diag(D)·Lᵀ{reach} (shrink the \
        ellipsoid by scaling P up, or check the factorisation)"

/-- A precise reason when the invariance matrix has a negative diagonal entry. -/
def ellipsoidDiagnostic {n m : Nat} (M : (Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat))
    (rate : String) : Option String :=
  match (List.finRange m).find? (fun j => decide (M (.inr j) (.inr j) < 0)) with
  | some j => some s!"the invariance matrix has M[disturbance {j}, disturbance {j}] = \
      {M (.inr j) (.inr j)} ≈ {ellipsoidApprox (M (.inr j) (.inr j))} < 0: kappa is too small \
      for the effect of disturbance {j} on P"
  | none =>
    match (List.finRange n).find? (fun i => decide (M (.inl i) (.inl i) < 0)) with
    | some i => some s!"the invariance matrix has M[state {i}, state {i}] = \
        {M (.inl i) (.inl i)} ≈ {ellipsoidApprox (M (.inl i) (.inl i))} < 0: along state {i}, \
        xᵀPx does not decay at {rate} \
        (try a slower {rate}, or another P)"
    | none => none

/-- Read the optional starting states and check that each lies in the ellipsoid of `P`; the
refusal names the first that does not. -/
def checkStarts (n : Nat) (P : (Fin n → Fin n → Rat))
    (starts : Option (Array (Array RatLit))) : Except String (List (Fin n → Rat)) := do
  let rows := starts.getD #[]
  for j in [0:rows.size] do
    checkVector s!"starts[{j}]" rows[j]! n
  let pts : List (Fin n → Rat) := rows.toList.map fun row i => vecEntry row i
  for (x, j) in pts.zip (List.range pts.length) do
    let v := quad P x
    unless v ≤ 1 do
      let shown := ", ".intercalate ((List.finRange n).map fun i => ellipsoidApprox (x i))
      throw s!"starts[{j}] = ({shown}) is outside the ellipsoid: xᵀPx = {v} ≈ \
        {ellipsoidApprox v} > 1, so nothing is proved from it (a larger region, a smaller \
        disturbance or looser limits may include it)"
  pure pts

/-- Validate a raw discrete-time invariant-ellipsoid certificate. -/
def verifyInvariantEllipsoid (c : InvariantEllipsoidLit) :
    Except String VerifiedInvariantEllipsoid := do
  unless c.kind = "dlti-invariant-ellipsoid" do
    throw s!"kind: expected \"dlti-invariant-ellipsoid\", got \"{c.kind}\""
  if c.lambda.den = 0 then throw "lambda: zero denominator"
  let e ← ellipsoidParts c
  let lam := c.lambda.toRat
  let kappa := c.kappa.toRat
  let mu := c.mu.toRat
  unless 0 ≤ lam do throw s!"lambda = {lam} must be nonnegative"
  unless 0 ≤ kappa do throw s!"kappa = {kappa} must be nonnegative"
  unless lam + kappa * mu ≤ 1 do
    throw s!"lambda + kappa·mu = {lam + kappa * mu} ≈ {ellipsoidApprox (lam + kappa * mu)} \
      > 1: a disturbance of size mu = {mu} \
      could push the state out of the ellipsoid"
  let M := InvariantEllipsoidCertQ.invMatrix e.G e.P lam kappa
  if let some d := ellipsoidDiagnostic M "lambda" then throw d
  unless decide (Same M (ldl e.L e.D)) do
    throw "the invariance matrix of P, lambda and kappa ≠ LM·diag(DM)·LMᵀ (P is not shown \
      invariant for this closed loop: another A or B, or a wrong factorisation)"
  checkEllipsoidLimits e
  let cert : InvariantEllipsoidCertQ e.n e.m e.q :=
    ⟨e.P, lam, kappa, mu, e.L, e.D, e.H, e.b2, e.Lb, e.Db⟩
  let ss ← checkStarts e.n e.P c.starts
  if h : cert.Valid e.G then
    if hs : ∀ s ∈ ss, quad cert.P s ≤ 1 then
      pure ⟨e.n, e.m, e.q, e.names, e.G, cert, h, ss, hs⟩
    else throw "a start is outside the ellipsoid (internal)"
  else throw "certificate invalid"

/-- Validate a raw continuous-time invariant-ellipsoid certificate. -/
def verifyCTInvariantEllipsoid (c : CTInvariantEllipsoidLit) :
    Except String VerifiedCTInvariantEllipsoid := do
  unless c.kind = "ctlti-invariant-ellipsoid" do
    throw s!"kind: expected \"ctlti-invariant-ellipsoid\", got \"{c.kind}\""
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  let e ← ellipsoidParts c.toCommon
  let alpha := c.alpha.toRat
  let kappa := c.kappa.toRat
  let mu := c.mu.toRat
  unless 0 ≤ kappa do throw s!"kappa = {kappa} must be nonnegative"
  unless kappa * mu ≤ alpha do
    throw s!"kappa·mu = {kappa * mu} ≈ {ellipsoidApprox (kappa * mu)} > alpha = {alpha}: on the \
      boundary of the ellipsoid, a \
      disturbance of size mu = {mu} could push the state out"
  let M := CTInvariantEllipsoidCertQ.ctInvMatrix e.G e.P alpha kappa
  if let some d := ellipsoidDiagnostic M "alpha" then throw d
  unless decide (Same M (ldl e.L e.D)) do
    throw "the invariance matrix of P, alpha and kappa ≠ LM·diag(DM)·LMᵀ (P is not shown \
      invariant for this closed loop: another A or B, or a wrong factorisation)"
  checkEllipsoidLimits e
  let cert : CTInvariantEllipsoidCertQ e.n e.m e.q :=
    ⟨e.P, alpha, kappa, mu, e.L, e.D, e.H, e.b2, e.Lb, e.Db⟩
  let ss ← checkStarts e.n e.P c.starts
  if h : cert.Valid e.G then
    if hs : ∀ s ∈ ss, quad cert.P s ≤ 1 then
      pure ⟨e.n, e.m, e.q, e.names, e.G, cert, h, ss, hs⟩
    else throw "a start is outside the ellipsoid (internal)"
  else throw "certificate invalid"

/-- Validate a raw switched invariant-ellipsoid certificate: each mode is checked as a
one-mode certificate first (for a message naming the mode), then the whole. -/
def verifySwitchedEllipsoid (c : SwitchedEllipsoidLit) :
    Except String VerifiedSwitchedEllipsoid := do
  unless c.kind = "dlti-switched-invariant-ellipsoid" do
    throw s!"kind: expected \"dlti-switched-invariant-ellipsoid\", got \"{c.kind}\""
  let r := c.modes.size
  if r = 0 then throw "modes: at least one mode is needed"
  let lit (md : EllipsoidModeLit) : InvariantEllipsoidLit :=
    ⟨"dlti-invariant-ellipsoid", md.A, md.B, c.P, c.lambda, c.kappa, c.mu, md.LM, md.DM,
      c.limits, none⟩
  for j in [0:r] do
    match verifyInvariantEllipsoid (lit c.modes[j]!) with
    | .ok _ => pure ()
    | .error e => throw s!"mode {j}: {e}"
  let e ← ellipsoidParts (lit (c.modes.getD 0 default))
  let n := e.n
  let m := e.m
  for j in [0:r] do
    let md := c.modes[j]!
    unless md.A.size = n ∧ (md.B.getD 0 #[]).size = m do
      throw s!"mode {j}: {md.A.size} states and {(md.B.getD 0 #[]).size} disturbances, \
        but mode 0 has {n} and {m}"
  let mat {a b : Nat} (x : Array (Array RatLit)) : (Fin a → Fin b → Rat) :=
    fun i k => entry x i k
  let idx : Fin n ⊕ Fin m → Nat := Sum.elim (·.val) (n + ·.val)
  let md (j : Fin r) : EllipsoidModeLit := c.modes.getD j default
  let G : Fin r → DLTIQ n m m :=
    fun j => ⟨mat (md j).A, mat (md j).B, fun _ _ => 0, fun _ _ => 0⟩
  let cert : SwitchedInvariantEllipsoidCertQ r n m e.q :=
    ⟨e.P, c.lambda.toRat, c.kappa.toRat, c.mu.toRat,
      fun j a b => entry (md j).LM (idx a) (idx b), fun j a => vecEntry (md j).DM (idx a),
      e.H, e.b2, e.Lb, e.Db⟩
  let ss ← checkStarts n e.P c.starts
  if h : cert.Valid G then
    if hs : ∀ s ∈ ss, quad cert.P s ≤ 1 then
      pure ⟨n, m, r, e.q, e.names, G, cert, h, ss, hs⟩
    else throw "a start is outside the ellipsoid (internal)"
  else throw "certificate invalid"

/-- Parse a JSON string and `verifySwitchedEllipsoid` it. -/
def verifySwitchedEllipsoidJson (s : String) : Except String VerifiedSwitchedEllipsoid := do
  verifySwitchedEllipsoid (← fromJson? (α := SwitchedEllipsoidLit) (← Json.parse s))

/-- Parse a JSON string and `verifyInvariantEllipsoid` it. -/
def verifyInvariantEllipsoidJson (s : String) : Except String VerifiedInvariantEllipsoid := do
  verifyInvariantEllipsoid (← fromJson? (α := InvariantEllipsoidLit) (← Json.parse s))

/-- Parse a JSON string and `verifyCTInvariantEllipsoid` it. -/
def verifyCTInvariantEllipsoidJson (s : String) :
    Except String VerifiedCTInvariantEllipsoid := do
  verifyCTInvariantEllipsoid (← fromJson? (α := CTInvariantEllipsoidLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlInvariantEllipsoid

open Englib.Run Englib.Cert

/-- Checks `dlti-invariant-ellipsoid` and `ctlti-invariant-ellipsoid` certificates. -/
def checkDltiInvariantEllipsoid : KindCheck := .custom fun kind contents report => do
  let res : Except String (Rat × Rat × Nat × Nat × List (String × Rat) × Nat) :=
    if kind == "dlti-invariant-ellipsoid" then
      (verifyInvariantEllipsoidJson contents).map fun V => (V.cert.lam, V.cert.mu, V.n, V.m,
        (List.finRange V.q).map (fun j => (V.names j, V.cert.b2 j)), V.starts.length)
    else (verifyCTInvariantEllipsoidJson contents).map fun V => (V.cert.alpha, V.cert.mu,
        V.n, V.m, (List.finRange V.q).map (fun j => (V.names j, V.cert.b2 j)),
        V.starts.length)
  match res with
  | .ok (rate, mu, n, m, lims, ns) =>
    let sq (r : Rat) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
    let (when, rname) := if kind == "dlti-invariant-ellipsoid" then
        ("at every step", "lambda") else ("at every time", "alpha")
    let limText := ", ".intercalate (lims.map fun (nm, b2) => s!"|{nm}| ≤ {sq b2}")
    report true [("kind", kind), ("verdict", "invariant"), ("states", n),
      ("disturbances", m), (rname, toString rate), ("mu", toString mu), ("starts", ns),
      ("limits", toJson (lims.map fun (nm, b2) =>
        Json.mkObj [("name", nm), ("b2", toString b2), ("bApprox", toJson (sq b2))]))]
      (s!"  (invariant: a state that starts in x'Px ≤ 1 stays in it {when}, for every " ++
        s!"disturbance with |w|² ≤ mu = {mu}, and there " ++
        (if lims.isEmpty then "no limit was given" else limText) ++
        (if ns = 0 then "" else s!"; the {ns} given starts lie in it, so these limits " ++
          "hold from every state in their convex hull") ++
        s!"; {rname} = {rate}, states = {n}, disturbances = {m})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- Checks `dlti-switched-invariant-ellipsoid` certificates. -/
def checkDltiSwitchedInvariantEllipsoid : KindCheck := .custom fun kind contents report => do
  match verifySwitchedEllipsoidJson contents with
  | .ok V =>
    let lims := (List.finRange V.q).map fun j => (V.names j, V.cert.b2 j)
    let sq (r : Rat) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
    let limText := ", ".intercalate (lims.map fun (nm, b2) => s!"|{nm}| ≤ {sq b2}")
    let ns := V.starts.length
    report true [("kind", kind), ("verdict", "invariant-under-switching"),
      ("states", V.n), ("disturbances", V.m), ("modes", V.r), ("starts", ns),
      ("lambda", toString V.cert.lam), ("mu", toString V.cert.mu),
      ("limits", toJson (lims.map fun (nm, b2) =>
        Json.mkObj [("name", nm), ("b2", toString b2), ("bApprox", toJson (sq b2))]))]
      (s!"  (invariant under every switching sequence, and for every closed loop in the " ++
        s!"convex hull of the modes: a state that starts in " ++
        s!"x'Px ≤ 1 stays in it at every step, whatever the mode, for every " ++
        s!"disturbance with |w|² ≤ mu = {V.cert.mu}, and there " ++
        (if lims.isEmpty then "no limit was given" else limText) ++
        (if ns = 0 then "" else s!"; the {ns} given starts lie in it, so these limits " ++
          "hold from every state in their convex hull") ++
        s!"; lambda = {V.cert.lam}, modes = {V.r}, states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-invariant-ellipsoid", check := checkDltiInvariantEllipsoid,
    help :=
      "  kind = dlti-invariant-ellipsoid / ctlti-invariant-ellipsoid: a state that starts in" ++
      " the\n" ++
      "                          ellipsoid x' P x <= 1 stays in it under bounded" ++
      " disturbances, and\n" ++
      "                          every named limit |h . x| <= b (commands, states) holds there\n" },
  { kind := "ctlti-invariant-ellipsoid", check := checkDltiInvariantEllipsoid },
  { kind := "dlti-switched-invariant-ellipsoid", check := checkDltiSwitchedInvariantEllipsoid,
    help :=
      "  kind = dlti-switched-invariant-ellipsoid: an invariant ellipsoid and its limits for\n" ++
      "                          x[k+1] = A_s(k) x + B_s(k) w, whatever the mode at each step\n" }]

end Englib.Cert.Kinds.ControlInvariantEllipsoid
