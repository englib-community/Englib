/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.Sector

/-!
# Certificates: stability for every nonlinearity in a sector (`dlti-sector`)

Parses an untrusted JSON certificate for the Lur'e system `x[k+1] = A x + B φ`, `y = C x`,
with each `φᵢ` in the sector `[aᵢ, bᵢ]` at `yᵢ` (`Englib.Control.Sector`), and checks it
exactly. A verified certificate comes with a **proof** that `V(x[k]) ≤ ρᵏ V(x[0])` along every
rational motion whose nonlinearities stay in their sectors, even when they change with time.

## Main definitions

* `Cert.SectorLit`: the raw, untrusted schema.
* `Cert.VerifiedSector`: the parsed system and certificate, with a **proof** of validity and
  the checked inverse of `P`.
* `Cert.verifySector`, `Cert.verifySectorJson`.

## Main statements

* `Cert.VerifiedSector.sq_le_inv`: `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])` for every such motion.
* `Cert.VerifiedSector.tendsto_zero`: every such motion goes to `0`.

## Tags

certificate, Lur'e system, circle criterion, sector nonlinearity, saturation
-/

@[expose] public section

open Englib.Run Matrix

namespace Englib.Cert

/-- Raw (untrusted) sector certificate. -/
structure SectorLit where
  /-- Must be `"dlti-sector"`. -/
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
  /-- `0 ≤ ρ < 1`, the decay factor of `V` per step. -/
  rho : RatLit
  /-- The multipliers `τᵢ ≥ 0` (length `m`). -/
  tau : Array RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D1 : Array RatLit
  /-- Factor of the sector matrix (`(n + m) × (n + m)`, states first). -/
  L2 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified sector certificate: system, witness, validity proof and `P⁻¹`. -/
structure VerifiedSector where
  /-- State dimension. -/
  n : ℕ
  /-- Number of nonlinear channels. -/
  m : ℕ
  /-- The linear part. -/
  G : Lure ℚ (Fin n) (Fin m)
  /-- The witness. -/
  cert : Lure.SectorCert (Fin n) (Fin m) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid G
  /-- `P⁻¹`, computed by the checker. -/
  Pinv : Matrix (Fin n) (Fin n) ℚ
  /-- **Proof** that `Pinv` is the inverse. -/
  Pinv_spec : cert.P * Pinv = 1

/-- Every motion `x[k+1] = A x[k] + B φ[k]` whose nonlinearities stay in their sectors obeys
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`, whatever the nonlinearity (it may change with time). -/
theorem VerifiedSector.sq_le_inv (V : VerifiedSector) {x : ℕ → Fin V.n → ℚ}
    {φ : ℕ → Fin V.m → ℚ} (hx : ∀ k, x (k + 1) = V.G.step (x k) (φ k))
    (hφ : ∀ k i, InSector (V.cert.a i) (V.cert.b i) ((V.G.C *ᵥ x k) i) (φ k i)) (k : ℕ)
    (i : Fin V.n) : x k i ^ 2 ≤ V.Pinv i i * (V.cert.rho ^ k * quadForm V.cert.P (x 0)) :=
  V.valid.sq_le_inv V.Pinv_spec hx hφ k i

/-- Every such motion goes to `0`. -/
theorem VerifiedSector.tendsto_zero (V : VerifiedSector) {x : ℕ → Fin V.n → ℚ}
    {φ : ℕ → Fin V.m → ℚ} (hx : ∀ k, x (k + 1) = V.G.step (x k) (φ k))
    (hφ : ∀ k i, InSector (V.cert.a i) (V.cert.b i) ((V.G.C *ᵥ x k) i) (φ k i))
    (i : Fin V.n) : Filter.Tendsto (fun k => x k i) Filter.atTop (nhds 0) :=
  V.valid.tendsto_zero hx hφ i

section Parse

/-- A decimal approximation of `r`, for messages only. -/
def sectorApprox (r : ℚ) : String := toString (Float.ofInt r.num / Float.ofNat r.den)

/-- A precise reason when a sector matrix (states first, then channels) has a negative
diagonal entry: then it is not positive semidefinite, whatever the factorisation. `what`
names the claim that fails (for instance the decay). -/
def sectorDiagnostic {n m : ℕ} (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℚ)
    (what : String) : Option String :=
  match (List.finRange n).find? (fun i => decide (M (.inl i) (.inl i) < 0)) with
  | some i => some s!"the sector matrix has M[state {i}, state {i}] = \
      {M (.inl i) (.inl i)} ≈ {sectorApprox (M (.inl i) (.inl i))} < 0, so it is not \
      positive semidefinite: along state {i}, this P and tau do not prove {what} (a \
      slower decay, a narrower sector, or another P or tau)"
  | none =>
    match (List.finRange m).find? (fun j => decide (M (.inr j) (.inr j) < 0)) with
    | some j => some s!"the sector matrix has M[channel {j}, channel {j}] = \
        {M (.inr j) (.inr j)} ≈ {sectorApprox (M (.inr j) (.inr j))} < 0: tau[{j}] is too \
        small for the effect of channel {j} on P"
    | none => none

/-- Validate a raw sector certificate, naming the first condition that fails. -/
def verifySector (c : SectorLit) : Except String VerifiedSector := do
  unless c.kind = "dlti-sector" do
    throw s!"kind: expected \"dlti-sector\", got \"{c.kind}\""
  let n := c.A.size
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
  if c.rho.den = 0 then throw "rho: zero denominator"
  let mat {r s : ℕ} (x : Array (Array RatLit)) : Matrix (Fin r) (Fin s) ℚ :=
    fun i j => entry x i j
  let vec {r : ℕ} (x : Array RatLit) : Fin r → ℚ := fun i => vecEntry x i
  let idx : Fin n ⊕ Fin m → ℕ := Sum.elim (·.val) (n + ·.val)
  let G : Lure ℚ (Fin n) (Fin m) := ⟨mat c.A, mat c.B, mat c.C⟩
  let cert : Lure.SectorCert (Fin n) (Fin m) ℚ :=
    { P := mat c.P, eps := c.epsilon.toRat, rho := c.rho.toRat, tau := vec c.tau,
      a := vec c.a, b := vec c.b, L₁ := mat c.L1, D₁ := vec c.D1,
      L₂ := fun i j => entry c.L2 (idx i) (idx j), D₂ := fun i => vecEntry c.D2 (idx i) }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.rho ∧ cert.rho < 1) do
    throw s!"rho = {cert.rho} must satisfy 0 ≤ rho < 1"
  if let some i := (List.finRange m).find? (fun i => decide (cert.tau i < 0)) then
    throw s!"tau[{i}] = {cert.tau i} is negative: the multipliers must be ≥ 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  unless decide (cert.P - cert.eps • 1 = cert.L₁ * diagonal cert.D₁ * cert.L₁ᵀ) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  let slots : List (Fin n ⊕ Fin m) :=
    (List.finRange n).map .inl ++ (List.finRange m).map .inr
  if let some s := slots.find? (fun s => decide (cert.D₂ s < 0)) then
    throw s!"D2[{idx s}] is negative: the sector matrix is not positive semidefinite, so V \
      may not shrink by rho = {cert.rho} ≈ {sectorApprox cert.rho} for some nonlinearity in \
      the sectors (rho too small, a sector too wide, or another P or tau)"
  let M := Lure.sectorMatrix G cert.P cert.rho cert.tau cert.a cert.b
  if let some msg := sectorDiagnostic M s!"the decay by rho ≈ {sectorApprox cert.rho} per step" then
    throw msg
  unless decide (M = cert.L₂ * diagonal cert.D₂ * cert.L₂ᵀ) do
    throw "the sector matrix [[rho·P − AᵀPA + Cᵀ·diag(tau·a·b)·C, −AᵀPB − Cᵀ·diag(tau·(a+b))/2], \
      [·, diag(tau) − BᵀPB]] ≠ L2·diag(D2)·L2ᵀ (the factorisation does not fit this system, \
      these sectors or this P)"
  let Pinv : Matrix (Fin n) (Fin n) ℚ ←
    match invertQ? (Array.ofFn fun i => Array.ofFn fun j => cert.P i j) with
    | some g => pure fun i j => (g.getD i #[]).getD j 0
    | none => throw "P is singular, so it is not positive definite"
  if hG : cert.P * Pinv = 1 then
    if h : cert.Valid G then pure ⟨n, m, G, cert, h, Pinv, hG⟩
    else throw "certificate invalid"
  else throw "P is not invertible (internal: the inverse found does not check)"

/-- Parse a JSON string and `verifySector` it. -/
def verifySectorJson (s : String) : Except String VerifiedSector := do
  let j ← Json.parse s
  let c ← fromJson? (α := SectorLit) j
  verifySector c

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlSector

open Englib.Run Englib.Cert

/-- Checks `dlti-sector` certificates. -/
def checkDltiSector : KindCheck := .custom fun kind contents report => do
  match verifySectorJson contents with
  | .ok V =>
    let rho := toString V.cert.rho
    let factor : Fin V.n → ℚ := fun i => V.Pinv i i
    report true [("kind", kind), ("verdict", "stable-for-every-sector-nonlinearity"),
      ("states", V.n), ("channels", V.m), ("rho", rho),
      ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
      (s!"  (exponentially stable for every nonlinearity in the sectors, even one that " ++
        s!"changes with time: V(x_k) ≤ rho^k V(x_0), " ++
        s!"rho = {rho} ≈ {Float.ofInt V.cert.rho.num / Float.ofNat V.cert.rho.den}; " ++
        s!"each state x_k,i^2 ≤ c_i rho^k V(x_0), c = {perStateText factor}; " ++
        s!"channels = {V.m}, states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-sector", check := checkDltiSector,
    help :=
      "  kind = dlti-sector: x[k+1] = A x + B phi, y = C x, is stable for every nonlinearity\n" ++
      "                          phi in the sectors [a, b] (saturation, dead zone; circle" ++
      " crit.)\n" }]

end Englib.Cert.Kinds.ControlSector
