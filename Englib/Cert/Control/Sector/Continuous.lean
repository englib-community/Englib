/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Sector
public import Englib.Control.Sector.Continuous.Defs

/-!
# Certificates: the circle criterion in continuous time (`ctlti-sector`)

Parses an untrusted JSON certificate for the Lur'e system `ẋ = A x + B φ(t)`, `y = C x`,
with each `φᵢ(t)` in the sector `[aᵢ, bᵢ]` at `yᵢ(t)` (`Englib.Control.Sector.Continuous`),
and checks it exactly. A verified certificate comes with a **proof** that
`V(x(t)) ≤ e^{−2αt} V(x(0))` along every real motion whose nonlinearities stay in their
sectors, even when they change with time.

## Main definitions

* `Cert.CTSectorLit`: the raw, untrusted schema.
* `Cert.VerifiedCTSector`: the parsed system and certificate, with a **proof** of validity
  and the checked inverse of `P`.
* `Cert.verifyCTSector`, `Cert.verifyCTSectorJson`.

## Main statements

* `Cert.VerifiedCTSector.sq_le_inv`: `x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))` for every such
  motion and `t ≥ 0`.
* `Cert.VerifiedCTSector.tendsto_zero`: every such motion goes to `0`.

## Tags

certificate, Lur'e system, circle criterion, sector nonlinearity, saturation, continuous time
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) continuous-time sector certificate. -/
structure CTSectorLit where
  /-- Must be `"ctlti-sector"`. -/
  kind : String
  /-- State matrix `A` (`n × n`). -/
  A : Array (Array RatLit)
  /-- Input matrix `B` of the nonlinearities' outputs (`n × m`). -/
  B : Array (Array RatLit)
  /-- Output matrix `C`: the nonlinearities' inputs are `y = C x` (`m × n`). -/
  C : Array (Array RatLit)
  /-- Lower slopes `aᵢ` of the sectors (length `m`). -/
  a : Array RatLit
  /-- Upper slopes `bᵢ` of the sectors (length `m`). -/
  b : Array RatLit
  /-- The Lyapunov matrix. -/
  P : Array (Array RatLit)
  /-- `ε > 0` with `P ≽ ε I`. -/
  epsilon : RatLit
  /-- `α > 0`, the decay rate: `V̇ ≤ −2α V`. -/
  alpha : RatLit
  /-- The multipliers `τᵢ ≥ 0` (length `m`). -/
  tau : Array RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D1 : Array RatLit
  /-- Factor of the continuous sector matrix (`(n + m) × (n + m)`, states first). -/
  L2 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified continuous sector certificate: system, witness, validity proof and `P⁻¹`. -/
structure VerifiedCTSector where
  /-- State dimension. -/
  n : Nat
  /-- Number of nonlinear channels. -/
  m : Nat
  /-- The linear part. -/
  G : LureQ n m
  /-- The witness. -/
  cert : CTSectorCertQ n m
  /-- **Proof** of validity. -/
  valid : cert.Valid G
  /-- `P⁻¹`, computed by the checker. -/
  Pinv : Fin n → Fin n → Rat
  /-- **Proof** that `Pinv` is the inverse. -/
  Pinv_spec : MatQ.Same (MatQ.mul cert.P Pinv) MatQ.one

section Parse

/-- Validate a raw continuous sector certificate, naming the first condition that fails. -/
def verifyCTSector (c : CTSectorLit) : Except String VerifiedCTSector := do
  unless c.kind = "ctlti-sector" do
    throw s!"kind: expected \"ctlti-sector\", got \"{c.kind}\""
  let n := c.A.size
  needSome "A" "state" n
  let m := c.a.size
  if m = 0 then throw "a: at least one nonlinear channel is needed"
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "C" c.C m n
  checkVector "b" c.b m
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
  let cert : CTSectorCertQ n m :=
    { P := mat c.P, eps := c.epsilon.toRat, alpha := c.alpha.toRat, tau := vec c.tau,
      a := vec c.a, b := vec c.b, L₁ := mat c.L1, D₁ := vec c.D1,
      L₂ := fun i j => entry c.L2 (idx i) (idx j), D₂ := fun i => vecEntry c.D2 (idx i) }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 < cert.alpha) do throw s!"alpha = {cert.alpha} must be > 0"
  if let some i := (List.finRange m).find? (fun i => decide (cert.tau i < 0)) then
    throw s!"tau[{i}] = {cert.tau i} is negative: the multipliers must be ≥ 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  unless decide (MatQ.Same (MatQ.sub cert.P (MatQ.smul cert.eps MatQ.one))
      (MatQ.ldl cert.L₁ cert.D₁)) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  let slots : List (Fin n ⊕ Fin m) :=
    (List.finRange n).map .inl ++ (List.finRange m).map .inr
  if let some s := slots.find? (fun s => decide (cert.D₂ s < 0)) then
    throw s!"D2[{idx s}] is negative: the sector matrix is not positive semidefinite, so V \
      may not decay at rate 2·alpha = {2 * cert.alpha} ≈ {sectorApprox (2 * cert.alpha)} \
      for some nonlinearity in the sectors (alpha too large, a sector too wide, or another \
      P or tau)"
  let M := G.ctSectorMatrix cert.P cert.alpha cert.tau cert.a cert.b
  let rate := sectorApprox (2 * cert.alpha)
  if let some msg := sectorDiagnostic M s!"the decay at rate 2·alpha ≈ {rate}" then
    throw msg
  unless decide (MatQ.Same M (MatQ.ldl cert.L₂ cert.D₂)) do
    throw "the sector matrix [[−(AᵀP + PA) − 2·alpha·P + Cᵀ·diag(tau·a·b)·C, \
      −PB − Cᵀ·diag(tau·(a+b))/2], [·, diag(tau)]] ≠ L2·diag(D2)·L2ᵀ (the factorisation \
      does not fit this system, these sectors, this alpha or this P)"
  let Pinv : Fin n → Fin n → Rat ←
    match invertQ? (Array.ofFn fun i => Array.ofFn fun j => cert.P i j) with
    | some g => pure fun i j => (g.getD i #[]).getD j 0
    | none => throw "P is singular, so it is not positive definite"
  if hG : MatQ.Same (MatQ.mul cert.P Pinv) MatQ.one then
    if h : cert.Valid G then pure ⟨n, m, G, cert, h, Pinv, hG⟩
    else throw "certificate invalid"
  else throw "P is not invertible (internal: the inverse found does not check)"

/-- `verifyCTSector` of a certificate's JSON value. -/
def verifyCTSectorOfJson (j : Json) : Except String VerifiedCTSector := do
  let c ← fromJson? (α := CTSectorLit) j
  verifyCTSector c

/-- Parse a JSON string and `verifyCTSector` it. -/
def verifyCTSectorJson (s : String) : Except String VerifiedCTSector := do
  let j ← Json.parse s
  verifyCTSectorOfJson j

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlSectorContinuous

open Englib.Run Englib.Cert

/-- Checks `ctlti-sector` certificates. -/
def checkCtltiSector : KindCheck := .custom fun kind contents report => do
  match verifyCTSectorJson contents with
  | .ok V =>
    let alpha := toString V.cert.alpha
    let factor : Fin V.n → Rat := fun i => V.Pinv i i
    report true [("kind", kind), ("verdict", "stable-for-every-sector-nonlinearity"),
      ("states", V.n), ("channels", V.m), ("alpha", alpha),
      ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
      (s!"  (exponentially stable for every nonlinearity in the sectors, even one that " ++
        s!"changes with time: V(x(t)) ≤ e^(-2 alpha t) V(x(0)), " ++
        s!"alpha = {alpha} ≈ {Float.ofInt V.cert.alpha.num / Float.ofNat V.cert.alpha.den}; " ++
        s!"each state x_i(t)^2 ≤ c_i e^(-2 alpha t) V(x(0)), c = {perStateText factor}; " ++
        s!"channels = {V.m}, states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ctlti-sector", check := checkCtltiSector,
    help :=
      "  kind = ctlti-sector: dx/dt = A x + B phi(t), y = C x, is stable for every\n" ++
      "                          nonlinearity phi in the sectors [a, b] (circle criterion)\n" }]

end Englib.Cert.Kinds.ControlSectorContinuous
