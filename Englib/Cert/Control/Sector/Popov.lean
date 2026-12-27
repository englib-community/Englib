/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Sector
public import Englib.Control.Sector.Popov.Defs

/-!
# Certificates: the Popov criterion (`ctlti-popov`)

Parses an untrusted JSON certificate for `ẋ = A x + B f(C x)`, with each `fᵢ` continuous,
memoryless, time-invariant and in the sector `[0, kᵢ]` (`Englib.Control.Sector.Popov`), and
checks it exactly. A verified certificate comes with a **proof** that every real motion
obeys `x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} x(0)ᵀ Q x(0)` and goes to `0`, whatever such `f`.

## Main definitions

* `Cert.PopovLit`: the raw, untrusted schema.
* `Cert.VerifiedPopov`: the parsed system and certificate, with a **proof** of validity and
  the checked inverse of `P`.
* `Cert.verifyPopov`, `Cert.verifyPopovJson`.

## Main statements

* `Cert.VerifiedPopov.sq_le_inv`, `Cert.VerifiedPopov.tendsto_zero`.

## Tags

certificate, Lur'e system, Popov criterion, sector nonlinearity, continuous time
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) Popov certificate. -/
structure PopovLit where
  /-- Must be `"ctlti-popov"`. -/
  kind : String
  /-- State matrix `A` (`n × n`). -/
  A : Array (Array RatLit)
  /-- Input matrix `B` of the nonlinearities' outputs (`n × m`). -/
  B : Array (Array RatLit)
  /-- Output matrix `C`: the nonlinearities' inputs are `y = C x` (`m × n`). -/
  C : Array (Array RatLit)
  /-- Slopes `kᵢ ≥ 0`: channel `i` is in the sector `[0, kᵢ]` (length `m`). -/
  k : Array RatLit
  /-- The quadratic part of the Lur'e–Postnikov function. -/
  P : Array (Array RatLit)
  /-- `ε > 0` with `P ≽ ε I`. -/
  epsilon : RatLit
  /-- `α > 0`, the decay rate: `V̇ ≤ −2α V`. -/
  alpha : RatLit
  /-- The weights `ηᵢ ≥ 0` of the integral terms (length `m`). -/
  eta : Array RatLit
  /-- The multipliers `τᵢ ≥ 0` (length `m`). -/
  tau : Array RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D1 : Array RatLit
  /-- Factor of the Popov matrix (`(n + m) × (n + m)`, states first). -/
  L2 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified Popov certificate: system, witness, validity proof and `P⁻¹`. -/
structure VerifiedPopov where
  /-- State dimension. -/
  n : Nat
  /-- Number of nonlinear channels. -/
  m : Nat
  /-- The linear part. -/
  G : LureQ n m
  /-- The witness. -/
  cert : PopovCertQ n m
  /-- **Proof** of validity. -/
  valid : cert.Valid G
  /-- `P⁻¹`, computed by the checker. -/
  Pinv : Fin n → Fin n → Rat
  /-- **Proof** that `Pinv` is the inverse. -/
  Pinv_spec : MatQ.Same (MatQ.mul cert.P Pinv) MatQ.one

section Parse

/-- Validate a raw Popov certificate, naming the first condition that fails. -/
def verifyPopov (c : PopovLit) : Except String VerifiedPopov := do
  unless c.kind = "ctlti-popov" do
    throw s!"kind: expected \"ctlti-popov\", got \"{c.kind}\""
  let n := c.A.size
  needSome "A" "state" n
  let m := c.k.size
  if m = 0 then throw "k: at least one nonlinear channel is needed"
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "C" c.C m n
  checkVector "eta" c.eta m
  checkVector "tau" c.tau m
  checkMatrix "P" c.P n n
  checkMatrix "L1" c.L1 n n
  checkVector "D1" c.D1 n
  checkMatrix "L2" c.L2 (n + m) (n + m)
  checkVector "D2" c.D2 (n + m)
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  let mat {r s : Nat} (x : Array (Array RatLit)) : Fin r → Fin s → Rat :=
    fun i j => entry x i j
  let vec {r : Nat} (x : Array RatLit) : Fin r → Rat := fun i => vecEntry x i
  let idx : Fin n ⊕ Fin m → Nat := Sum.elim (·.val) (n + ·.val)
  let G : LureQ n m := ⟨mat c.A, mat c.B, mat c.C⟩
  let cert : PopovCertQ n m :=
    { P := mat c.P, eps := c.epsilon.toRat, alpha := c.alpha.toRat, eta := vec c.eta,
      tau := vec c.tau, k := vec c.k, L₁ := mat c.L1, D₁ := vec c.D1,
      L₂ := fun i j => entry c.L2 (idx i) (idx j), D₂ := fun i => vecEntry c.D2 (idx i) }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 < cert.alpha) do throw s!"alpha = {cert.alpha} must be > 0"
  if let some i := (List.finRange m).find? (fun i => decide (cert.k i < 0)) then
    throw s!"k[{i}] = {cert.k i} is negative: the Popov sectors are [0, k] with k ≥ 0"
  if let some i := (List.finRange m).find? (fun i => decide (cert.eta i < 0)) then
    throw s!"eta[{i}] = {cert.eta i} is negative: the weights of the integral terms must \
      be ≥ 0"
  if let some i := (List.finRange m).find? (fun i => decide (cert.tau i < 0)) then
    throw s!"tau[{i}] = {cert.tau i} is negative: the multipliers must be ≥ 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  unless decide (MatQ.Same (MatQ.sub cert.P (MatQ.smul cert.eps MatQ.one))
      (MatQ.ldl cert.L₁ cert.D₁)) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  let slots : List (Fin n ⊕ Fin m) :=
    (List.finRange n).map .inl ++ (List.finRange m).map .inr
  let rate := sectorApprox (2 * cert.alpha)
  if let some s := slots.find? (fun s => decide (cert.D₂ s < 0)) then
    throw s!"D2[{idx s}] is negative: the Popov matrix is not positive semidefinite, so V \
      may not decay at rate 2·alpha ≈ {rate} for some nonlinearity in the sectors (alpha \
      too large, a sector too wide, or another P, eta or tau)"
  let M := G.popovMatrix cert.P cert.alpha cert.eta cert.tau cert.k
  if let some msg := sectorDiagnostic M s!"the decay at rate 2·alpha ≈ {rate}" then
    throw ((msg.replace "sector matrix" "Popov matrix").replace "P and tau" "P, eta and tau")
  unless decide (MatQ.Same M (MatQ.ldl cert.L₂ cert.D₂)) do
    throw "the Popov matrix [[−(AᵀP + PA) − 2·alpha·(P + Cᵀ·diag(eta·k)·C), \
      −PB − AᵀCᵀ·diag(eta) − Cᵀ·diag(tau·k)/2], [·, diag(tau) − diag(eta)·CB − \
      BᵀCᵀ·diag(eta)]] ≠ L2·diag(D2)·L2ᵀ (the factorisation does not fit this system, \
      these sectors, this alpha or this P, eta, tau)"
  let Pinv : Fin n → Fin n → Rat ←
    match invertQ? (Array.ofFn fun i => Array.ofFn fun j => cert.P i j) with
    | some g => pure fun i j => (g.getD i #[]).getD j 0
    | none => throw "P is singular, so it is not positive definite"
  if hG : MatQ.Same (MatQ.mul cert.P Pinv) MatQ.one then
    if h : cert.Valid G then pure ⟨n, m, G, cert, h, Pinv, hG⟩
    else throw "certificate invalid"
  else throw "P is not invertible (internal: the inverse found does not check)"

/-- `verifyPopov` of a certificate's JSON value. -/
def verifyPopovOfJson (j : Json) : Except String VerifiedPopov := do
  let c ← fromJson? (α := PopovLit) j
  verifyPopov c

/-- Parse a JSON string and `verifyPopov` it. -/
def verifyPopovJson (s : String) : Except String VerifiedPopov := do
  let j ← Json.parse s
  verifyPopovOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlSectorPopov

open Englib.Run Englib.Cert

/-- Checks `ctlti-popov` certificates. -/
def checkCtltiPopov : KindCheck := .custom fun kind contents report => do
  match verifyPopovJson contents with
  | .ok V =>
    let alpha := toString V.cert.alpha
    let factor : Fin V.n → Rat := fun i => V.Pinv i i
    report true [("kind", kind), ("verdict", "stable-for-every-fixed-sector-nonlinearity"),
      ("states", V.n), ("channels", V.m), ("alpha", alpha),
      ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
      (s!"  (exponentially stable for every continuous nonlinearity f(y) in the sectors " ++
        s!"[0, k] that does not change with time: each state " ++
        s!"x_i(t)^2 ≤ c_i e^(-2 alpha t) x(0)ᵀQx(0), " ++
        s!"alpha = {alpha} ≈ {Float.ofInt V.cert.alpha.num / Float.ofNat V.cert.alpha.den}; " ++
        s!"c = {perStateText factor}; channels = {V.m}, states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ctlti-popov", check := checkCtltiPopov,
    help :=
      "  kind = ctlti-popov: dx/dt = A x + B f(C x) is stable for every continuous, fixed\n" ++
      "                          nonlinearity f in the sectors [0, k] (Popov criterion)\n" }]

end Englib.Cert.Kinds.ControlSectorPopov
