/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.InvariantEllipsoid
public import Englib.Control.FixedPoint

/-!
# Fixed-point controller certificates (JSON)

A `fixed-point-controller` certificate claims that a state feedback computed with integers keeps
the plant `x[k+1] = A x[k] + B u[k]` in an ellipsoid, every state within a bound, and every
integer (readings and accumulators) within its type, at every step
(`Englib.Control.FixedPoint`):

```json
{ "kind": "fixed-point-controller",
  "A": [[...]], "B": [[...]],
  "gain": [[12, -3], ...], "scale": {...}, "step": [...],
  "measurementError": [...], "commandError": {...},
  "stateBound": [...], "measurementBits": 16, "accumulatorBits": 32,
  "P": [[...]], "lambda": {...}, "kappa": {...}, "mu": {...},
  "LM": [[...]], "DM": [...],
  "stateLimits": [ { "L": [[...]], "D": [...] } ] }
```

`gain` (`m × n` integers) are the gains as stored; reading `j` is an integer `y_j` with
`|step_j y_j − x_j| ≤ measurementError_j`; command `i` is within `commandError` of
`scale · Σ_j gain_ij y_j`. The checker forms the exact loop `A + B K_q` (`K_q = scale · gain_ij /
step_j`) itself and checks the invariant ellipsoid of `P` for it, with `μ` at least the
square of the largest error of the commands, and one limit `|x_j| ≤ stateBound_j` per state
(`stateLimits[j]` factors `[[X_j², e_jᵀ], [e_j, P]]`). From those bounds it checks that every
reading fits in a signed integer of `measurementBits` bits and every accumulator in one of
`accumulatorBits` bits.

## Main definitions

* `Cert.FixedPointLit`, `Cert.VerifiedFixedPoint`, `Cert.verifyFixedPointJson`.

## Main statements

* `Cert.VerifiedFixedPoint.safe`: for every real motion of the plant that starts in the
  ellipsoid, with every command computed within the bounds, at every step: each state is within
  its bound, and each reading and each accumulator fits in its integer type.

## Tags

certificate, JSON, fixed point, overflow, digital controller
-/

@[expose] public section

open Englib.Run Matrix Finset

namespace Englib.Cert

/-- The factorisation of one state limit (raw). -/
structure FixedPointLimitLit where
  /-- Factor of `[[X_j², e_jᵀ], [e_j, P]]`, `(1 + n) × (1 + n)`. -/
  L : Array (Array RatLit)
  /-- Its diagonal. -/
  D : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) fixed-point controller certificate. -/
structure FixedPointLit where
  /-- `"fixed-point-controller"`. -/
  kind : String
  /-- Plant state matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Plant input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- Integer gains, `m × n`. -/
  gain : Array (Array Int)
  /-- Scale of the commands. -/
  scale : RatLit
  /-- Step of each reading, length `n`. -/
  step : Array RatLit
  /-- Bound on the error of each reading, length `n`. -/
  measurementError : Array RatLit
  /-- Bound on the error of each command. -/
  commandError : RatLit
  /-- Bound on each state in the ellipsoid, length `n`. -/
  stateBound : Array RatLit
  /-- Width of the signed integer of the readings. -/
  measurementBits : Nat
  /-- Width of the signed integer of the accumulators. -/
  accumulatorBits : Nat
  /-- Ellipsoid matrix, `n × n`. -/
  P : Array (Array RatLit)
  /-- Decay factor per step. -/
  lambda : RatLit
  /-- Weight of the error of the commands. -/
  kappa : RatLit
  /-- Bound on the squared error of the commands. -/
  mu : RatLit
  /-- Factor of the invariance matrix, `(n + m) × (n + m)`. -/
  LM : Array (Array RatLit)
  /-- Its diagonal. -/
  DM : Array RatLit
  /-- One limit per state. -/
  stateLimits : Array FixedPointLimitLit
  deriving FromJson, ToJson, Repr

/-- The largest value of a signed integer of `bits` bits: `2^(bits − 1) − 1`. -/
def intMax (bits : ℕ) : ℚ := 2 ^ (bits - 1) - 1

/-- A verified fixed-point controller certificate. -/
structure VerifiedFixedPoint where
  /-- Number of states. -/
  n : ℕ
  /-- Number of commands. -/
  m : ℕ
  /-- Plant state matrix. -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- Plant input matrix. -/
  B : Matrix (Fin n) (Fin m) ℚ
  /-- The controller. -/
  F : FixedPoint.Controller (Fin n) (Fin m) ℚ
  /-- Bound on each state. -/
  X : Fin n → ℚ
  /-- Width of the readings. -/
  measBits : ℕ
  /-- Width of the accumulators. -/
  accBits : ℕ
  /-- The ellipsoid, with one limit per state. -/
  cert : StateSpace.InvariantEllipsoidCert (Fin n) (Fin m) (Fin n) ℚ
  /-- **Proof** that it is valid for the exact loop. -/
  valid : cert.Valid (FixedPoint.loop A B F)
  /-- **Proof** that `μ` covers the error of the commands. -/
  hmu : ∑ i, F.errBound i ^ 2 ≤ cert.mu
  /-- **Proof** that no step is zero. -/
  hs : ∀ j, F.step j ≠ 0
  /-- **Proof** that limit `j` is state `j`. -/
  hH : ∀ j, cert.H j = Pi.single j 1
  /-- **Proof** that its bound is `X_j²`. -/
  hb : ∀ j, cert.b2 j = X j ^ 2
  /-- **Proof** that the bounds are nonnegative. -/
  hX : ∀ j, 0 ≤ X j
  /-- **Proof** that every reading fits. -/
  hmeas : ∀ j, (X j + F.measErr j) / |F.step j| ≤ intMax measBits
  /-- **Proof** that every accumulator fits. -/
  hacc : ∀ i, ∑ j, |(F.gain i j : ℚ)| * ((X j + F.measErr j) / |F.step j|) ≤ intMax accBits

/-- The controller read in `ℝ`. -/
def VerifiedFixedPoint.Fr (V : VerifiedFixedPoint) : FixedPoint.Controller (Fin V.n) (Fin V.m) ℝ :=
  ⟨V.F.gain, V.F.scale, fun j => V.F.step j, fun j => V.F.measErr j, V.F.cmdErr⟩

/-- **Safe at every step**: for every real motion `x[k+1] = A x[k] + B u[k]` that starts in the
ellipsoid, with every command computed by the controller within its error bounds from integer
readings `y[k]`: at every step `k`, each state is within its bound, each reading fits in a
signed integer of `measBits` bits and each accumulator in one of `accBits` bits. -/
theorem VerifiedFixedPoint.safe (V : VerifiedFixedPoint) {x : ℕ → Fin V.n → ℝ}
    {y : ℕ → Fin V.n → ℤ} {u : ℕ → Fin V.m → ℝ}
    (hx : ∀ k, x (k + 1) = V.A.map (Rat.cast : ℚ → ℝ) *ᵥ x k + V.B.map Rat.cast *ᵥ u k)
    (hu : ∀ k, V.Fr.Computes (x k) (y k) (u k))
    (h0 : quadForm (V.cert.P.map (Rat.cast : ℚ → ℝ)) (x 0) ≤ 1) (k : ℕ) :
    (∀ j, |x k j| ≤ V.X j) ∧ (∀ j, |(y k j : ℝ)| ≤ intMax V.measBits) ∧
      ∀ i, |(V.Fr.acc (y k) i : ℝ)| ≤ intMax V.accBits := by
  have eL : FixedPoint.loop (V.A.map Rat.cast) (V.B.map Rat.cast) V.Fr =
      StateSpace.InvariantEllipsoidCert.mapSys ℝ (FixedPoint.loop V.A V.B V.F) := by
    simp only [FixedPoint.loop, StateSpace.InvariantEllipsoidCert.mapSys, Matrix.map_zero,
      Rat.cast_zero, StateSpace.mk.injEq, and_true]
    ext a b
    simp [Matrix.mul_apply, FixedPoint.Controller.gainQ, Fr]
  have hv := V.valid.map_rat (L := ℝ)
  rw [← eL] at hv
  have hmu : ∑ i, V.Fr.errBound i ^ 2 ≤ (V.cert.mapRat ℝ).mu := by
    have := V.hmu
    have e : ∑ i, V.Fr.errBound i ^ 2 = ((∑ i, V.F.errBound i ^ 2 : ℚ) : ℝ) := by
      simp [FixedPoint.Controller.errBound, FixedPoint.Controller.gainQ, Fr]
    rw [e]
    simpa [StateSpace.InvariantEllipsoidCert.mapRat] using (by exact_mod_cast this :
      ((∑ i, V.F.errBound i ^ 2 : ℚ) : ℝ) ≤ (V.cert.mu : ℝ))
  have hs : ∀ j, V.Fr.step j ≠ 0 := fun j => by simpa [Fr] using V.hs j
  have hxk : ∀ j, |x k j| ≤ V.X j := fun j => by
    have h := FixedPoint.limit_le hv hmu hs hx hu
      (by simpa [StateSpace.InvariantEllipsoidCert.mapRat] using h0) j k
    have hH : (V.cert.mapRat ℝ).H j = Pi.single j 1 := by
      ext i
      simp only [StateSpace.InvariantEllipsoidCert.mapRat, V.hH j]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hH] at h
    have hb : (V.cert.mapRat ℝ).b2 j = (V.X j : ℝ) ^ 2 := by
      simp [StateSpace.InvariantEllipsoidCert.mapRat, V.hb j]
    rw [hb] at h
    exact FixedPoint.abs_le_of_single_sq_le (by exact_mod_cast V.hX j) h
  refine ⟨hxk, fun j => ?_, fun i => ?_⟩
  · refine (FixedPoint.Controller.reading_le hs (hu k) (X := fun j => (V.X j : ℝ)) hxk j).trans ?_
    have := V.hmeas j
    have e : ((V.X j : ℝ) + V.Fr.measErr j) / |V.Fr.step j| =
        (((V.X j + V.F.measErr j) / |V.F.step j| : ℚ) : ℝ) := by simp [Fr]
    rw [e]
    exact_mod_cast this
  · refine (FixedPoint.Controller.acc_le hs (hu k) (X := fun j => (V.X j : ℝ)) hxk i).trans ?_
    have := V.hacc i
    have e : ∑ j, |(V.Fr.gain i j : ℝ)| * (((V.X j : ℝ) + V.Fr.measErr j) / |V.Fr.step j|) =
        ((∑ j, |(V.F.gain i j : ℚ)| * ((V.X j + V.F.measErr j) / |V.F.step j|) : ℚ) : ℝ) := by
      simp [Fr]
    rw [e]
    exact_mod_cast this

/-- The largest contribution to accumulator `i`, for messages: its state and its bound. -/
def fixedPointWorst {n : ℕ} (c : Fin n → ℚ) : Option (Fin n × ℚ) :=
  (List.finRange n).foldl (fun b j => match b with
    | some (_, v) => if v < c j then some (j, c j) else b
    | none => some (j, c j)) none

/-- Validate a raw fixed-point controller certificate. -/
def verifyFixedPoint (c : FixedPointLit) : Except String VerifiedFixedPoint := do
  unless c.kind = "fixed-point-controller" do
    throw s!"kind: expected \"fixed-point-controller\", got \"{c.kind}\""
  let n := c.A.size
  let m := c.gain.size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  for row in c.gain, i in [0:m] do
    unless row.size = n do throw s!"gain[{i}]: expected {n} entries, got {row.size}"
  checkVector "step" c.step n
  checkVector "measurementError" c.measurementError n
  checkVector "stateBound" c.stateBound n
  checkVector "scale, commandError, lambda, kappa, mu"
    #[c.scale, c.commandError, c.lambda, c.kappa, c.mu] 5
  checkMatrix "P" c.P n n
  checkMatrix "LM" c.LM (n + m) (n + m)
  checkVector "DM" c.DM (n + m)
  unless c.stateLimits.size = n do
    throw s!"stateLimits: expected one per state ({n}), got {c.stateLimits.size}"
  for l in c.stateLimits, j in [0:n] do
    checkMatrix s!"stateLimits[{j}].L" l.L (1 + n) (1 + n)
    checkVector s!"stateLimits[{j}].D" l.D (1 + n)
  unless 1 ≤ c.measurementBits ∧ 1 ≤ c.accumulatorBits do
    throw "measurementBits and accumulatorBits must be at least 1"
  let mat {r s : ℕ} (a : Array (Array RatLit)) : Matrix (Fin r) (Fin s) ℚ :=
    fun i j => entry a i j
  let A : Matrix (Fin n) (Fin n) ℚ := mat c.A
  let B : Matrix (Fin n) (Fin m) ℚ := mat c.B
  let F : FixedPoint.Controller (Fin n) (Fin m) ℚ :=
    ⟨fun i j => (c.gain.getD i #[]).getD j 0, c.scale.toRat, fun j => vecEntry c.step j,
      fun j => vecEntry c.measurementError j, c.commandError.toRat⟩
  let X : Fin n → ℚ := fun j => vecEntry c.stateBound j
  if let some j := (List.finRange n).find? (fun j => F.step j = 0) then
    throw s!"step[{j}] is zero: a reading needs a nonzero step"
  if let some j := (List.finRange n).find? (fun j => F.measErr j < 0) then
    throw s!"measurementError[{j}] = {F.measErr j} is negative"
  unless 0 ≤ F.cmdErr do throw s!"commandError = {F.cmdErr} is negative"
  if let some j := (List.finRange n).find? (fun j => X j ≤ 0) then
    throw s!"stateBound[{j}] = {X j} must be positive"
  let lam := c.lambda.toRat
  let kappa := c.kappa.toRat
  let mu := c.mu.toRat
  let need := ∑ i, F.errBound i ^ 2
  unless need ≤ mu do
    throw s!"mu = {showShort mu} is below the squared error of the commands, \
      {showShort need} ≈ {ellipsoidApprox need}: the rounding can push the state by more \
      than the ellipsoid allows (raise mu and find a new ellipsoid, or use finer steps)"
  unless 0 ≤ lam do throw s!"lambda = {lam} must be nonnegative"
  unless 0 ≤ kappa do throw s!"kappa = {kappa} must be nonnegative"
  unless lam + kappa * mu ≤ 1 do
    throw s!"lambda + kappa·mu = {showShort (lam + kappa * mu)} > 1: an error of the commands \
      as large as allowed could push the state out of the ellipsoid"
  let G := FixedPoint.loop A B F
  let P : Matrix (Fin n) (Fin n) ℚ := mat c.P
  let idx : Fin n ⊕ Fin m → ℕ := Sum.elim (·.val) (n + ·.val)
  let LM : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℚ := fun i j => entry c.LM (idx i) (idx j)
  let DM : Fin n ⊕ Fin m → ℚ := fun i => vecEntry c.DM (idx i)
  if let some i := (List.range (n + m)).find? (fun i => decide (vecEntry c.DM i < 0)) then
    throw s!"DM[{i}] is negative"
  let M := StateSpace.invMatrix G P lam kappa
  if let some d := ellipsoidDiagnostic M "lambda" then throw d
  unless decide (M = LM * Matrix.diagonal DM * LMᵀ) do
    throw "the invariance matrix of P, lambda and kappa for the loop A + B·K_q ≠ \
      LM·diag(DM)·LMᵀ (P is not shown invariant: other gains, steps or scale than those the \
      ellipsoid was made for, or a wrong factorisation)"
  let lidx : Unit ⊕ Fin n → ℕ := Sum.elim (fun _ => 0) (1 + ·.val)
  let Lb : Fin n → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) ℚ :=
    fun j a b => entry (c.stateLimits.getD j default).L (lidx a) (lidx b)
  let Db : Fin n → Unit ⊕ Fin n → ℚ := fun j a => vecEntry (c.stateLimits.getD j default).D (lidx a)
  for j in List.finRange n do
    let slots : List (Unit ⊕ Fin n) := .inl () :: (List.finRange n).map .inr
    if let some a := slots.find? (fun a => decide (Db j a < 0)) then
      throw s!"stateLimits[{j}].D[{lidx a}] is negative"
    let N := StateSpace.limitMatrix P (Pi.single j 1) (X j ^ 2)
    unless decide (N = Lb j * Matrix.diagonal (Db j) * (Lb j)ᵀ) do
      let reach := match ellipsoidReach P (Pi.single j 1) with
        | some r => s!": the ellipsoid reaches x_{j}² = {showShort r} ≈ {ellipsoidApprox r}, \
            {if X j ^ 2 < r then "beyond" else "within"} stateBound² = {showShort (X j ^ 2)}"
        | none => ""
      throw s!"stateLimits[{j}]: [[X², eᵀ], [e, P]] ≠ L·diag(D)·Lᵀ{reach}"
  let reading (j : Fin n) : ℚ := (X j + F.measErr j) / |F.step j|
  if let some j := (List.finRange n).find? (fun j => intMax c.measurementBits < reading j) then
    throw s!"reading {j} can reach {showShort (reading j)} ≈ {ellipsoidApprox (reading j)} \
      (state bound {showShort (X j)} over step {showShort (F.step j)}), beyond \
      {intMax c.measurementBits}, the largest signed integer of {c.measurementBits} bits: \
      it would overflow (use a coarser step or a wider type)"
  let part (i : Fin m) (j : Fin n) : ℚ := |(F.gain i j : ℚ)| * reading j
  if let some i := (List.finRange m).find? (fun i => intMax c.accumulatorBits < ∑ j, part i j)
  then
    let worst := match fixedPointWorst (part i) with
      | some (j, v) => s!"; the largest term is gain[{i}][{j}] = {F.gain i j} times reading \
          {j}, up to {showShort v}"
      | none => ""
    throw s!"accumulator {i} can reach {showShort (∑ j, part i j)} ≈ \
      {ellipsoidApprox (∑ j, part i j)}, beyond {intMax c.accumulatorBits}, the largest signed \
      integer of {c.accumulatorBits} bits: it would overflow{worst} (use a wider accumulator, \
      or smaller gains with a larger scale)"
  let cert : StateSpace.InvariantEllipsoidCert (Fin n) (Fin m) (Fin n) ℚ :=
    ⟨P, lam, kappa, mu, LM, DM, fun j => Pi.single j 1, fun j => X j ^ 2, Lb, Db⟩
  if h : cert.Valid G ∧ need ≤ cert.mu ∧ (∀ j, F.step j ≠ 0) ∧ (∀ j, 0 ≤ X j) ∧
      (∀ j, reading j ≤ intMax c.measurementBits) ∧
      ∀ i, ∑ j, part i j ≤ intMax c.accumulatorBits then
    pure ⟨n, m, A, B, F, X, c.measurementBits, c.accumulatorBits, cert, h.1, h.2.1, h.2.2.1,
      fun _ => rfl, fun _ => rfl, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyFixedPoint` it. -/
def verifyFixedPointJson (s : String) : Except String VerifiedFixedPoint := do
  let j ← Json.parse s
  let c ← fromJson? (α := FixedPointLit) j
  verifyFixedPoint c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlFixedPoint

open Englib.Run Englib.Cert

/-- Checks `fixed-point-controller` certificates. -/
def checkFixedPoint : KindCheck := .custom fun kind contents report => do
  match verifyFixedPointJson contents with
  | .ok V =>
    let evidence := ["the plant model A, B", "each reading within its error of the state",
      "each command within its error of scale × accumulator (the code's rounding)",
      "the starting state in the ellipsoid"]
    let bounds := ", ".intercalate ((List.finRange V.n).map fun j =>
      s!"|x{j}| ≤ {showShort (V.X j)}")
    report true [("kind", kind), ("verdict", "no-overflow"), ("states", V.n),
      ("commands", V.m), ("measurementBits", V.measBits), ("accumulatorBits", V.accBits),
      ("stateBound", toJson ((List.finRange V.n).map fun j => toString (V.X j))),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (from every start in x'Px ≤ 1, at every step: {bounds}; every reading fits in " ++
        s!"{V.measBits} bits and every accumulator in {V.accBits} bits; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fixed-point-controller", check := checkFixedPoint,
    help :=
      "  kind = fixed-point-controller: a state feedback computed with integers keeps the\n" ++
      "                          states within bounds and its integers from overflowing\n" }]

end Englib.Cert.Kinds.ControlFixedPoint
