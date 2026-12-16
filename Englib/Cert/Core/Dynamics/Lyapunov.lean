/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Dynamics.Lyapunov.Continuous
public import Englib.Core.Dynamics.Lyapunov.Discrete
public import Englib.Core.Dynamics.Lyapunov.Disturbance
public import Englib.Core.Dynamics.Lyapunov.Switched
public import Englib.Core.Dynamics.Lyapunov.Polytopic

/-!
# Lyapunov certificates for linear systems (JSON)

A `dlti-lyapunov` certificate claims that `x_{k+1} = A x_k` is exponentially
stable, with the witness of `Englib.Core.Dynamics.Lyapunov.Discrete`:

```json
{ "kind": "dlti-lyapunov",
  "A": [[...]], "P": [[...]], "epsilon": {...}, "rho": {...},
  "L1": [[...]], "D1": [...], "L2": [[...]], "D2": [...] }
```

all `n × n` matrices or length-`n` vectors of exact rationals, with
`P − εI = L1·diag(D1)·L1ᵀ`, `ρP − AᵀPA = L2·diag(D2)·L2ᵀ`, `D1, D2 ≥ 0`,
`ε > 0`, `0 ≤ ρ < 1`.

A `ctlti-lyapunov` certificate claims that `ẋ = A x` is exponentially
stable, with the witness of `Englib.Core.Dynamics.Lyapunov.Continuous`: the same
fields with `alpha` (`α > 0`) instead of `rho`, and
`−(AᵀP + PA) − 2αP = L2·diag(D2)·L2ᵀ`.

A `dlti-switched-lyapunov` certificate claims that `x[k+1] = A_{s(k)} x[k]` is exponentially
stable for **every** switching sequence `s`, with the witness of
`Englib.Core.Dynamics.Lyapunov.Switched`: one `P`, `ε`, `ρ`, `L1`, `D1` as above, and a list
`modes` of `{ "A", "L2", "D2" }`, with `ρP − A_mᵀPA_m = L2_m·diag(D2_m)·L2_mᵀ` for each mode.

## Main definitions

* `Cert.LyapunovLit`, `Cert.CTLyapunovLit`: the raw, untrusted schemas.
* `Cert.VerifiedLyapunov`: the parsed `A` and certificate, with a **proof**
  of `LyapunovCert.Valid`.
* `Cert.verifyLyapunov`, `Cert.verifyLyapunovJson`.
* `Cert.DisturbanceLit`: optional bounded disturbance of a `dlti-lyapunov`
  certificate (componentwise bounds `δ`, parameter `η`).
* `Cert.VerifiedCTLyapunov`, `Cert.verifyCTLyapunov`,
  `Cert.verifyCTLyapunovJson`.
* `Cert.SwitchedLyapunovLit`, `Cert.SwitchedModeLit`, `Cert.VerifiedSwitched`,
  `Cert.verifySwitchedJson`: the same for switched systems.

## Main statements

* `Cert.VerifiedLyapunov.disturbed_sq_le`: with a `disturbance` field, every
  trajectory of `x[k+1] = A x[k] + w[k]` with `|w[k]ᵢ| ≤ δᵢ` obeys an explicit
  bound that tends to the ultimate bound `(1 + 1/η) γ / ((1 − ρ') ε)`.

* `Cert.VerifiedLyapunov.disturbed_sq_le_inv`: a tighter ultimate bound, one per state,
  `(P⁻¹)ᵢᵢ (1 + 1/η) γ / (1 − ρ')`. The checker computes `P⁻¹` itself and checks
  `P · P⁻¹ = 1`; certificates need no extra field.
* `Cert.VerifiedLyapunov.sq_le`, `Cert.VerifiedLyapunov.sq_le_inv`,
  `Cert.VerifiedLyapunov.tendsto_zero`: the transient bounds (common and per state) and
  convergence for every verified certificate.
* `Cert.VerifiedCTLyapunov.sq_le`, `Cert.VerifiedCTLyapunov.sq_le_inv`,
  `Cert.VerifiedCTLyapunov.tendsto_zero`:
  the same for every real solution of `ẋ = A x`, with `A` the certified
  rational matrix.

* `Cert.VerifiedSwitched.sq_le_inv`, `Cert.VerifiedSwitched.tendsto_zero`: the per-state
  bound and convergence for every switching sequence.
* `Cert.VerifiedSwitched.robust_sq_le_inv`: the per-state bound for every time-varying
  matrix in the convex hull of the modes (uncertain parameters within bounds).

## Tags

certificate, Lyapunov function, exponential stability, discrete time,
continuous time, JSON
-/

@[expose] public section

open Englib.Run Matrix Englib.StateSpace

namespace Englib.Cert

/-- A bounded disturbance `|wᵢ| ≤ δᵢ` with the parameter `η > 0`. -/
structure DisturbanceLit where
  /-- Componentwise bounds `δᵢ ≥ 0`. -/
  bound : Array RatLit
  /-- Parameter `η > 0` with `(1 + η) ρ < 1`. -/
  eta : RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) Lyapunov certificate. -/
structure LyapunovLit where
  /-- Must be `"dlti-lyapunov"`. -/
  kind : String
  /-- System matrix of `x_{k+1} = A x_k`. -/
  A : Array (Array RatLit)
  /-- Lyapunov matrix. -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- `0 ≤ ρ < 1`. -/
  rho : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P − ε I`. -/
  D1 : Array RatLit
  /-- Factor of `ρ P − Aᵀ P A`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `ρ P − Aᵀ P A`. -/
  D2 : Array RatLit
  /-- Optional bounded disturbance. -/
  disturbance : Option DisturbanceLit := none
  deriving FromJson, ToJson, Repr

/-- A verified Lyapunov certificate: system, witness, and a validity proof. -/
structure VerifiedLyapunov where
  /-- State dimension. -/
  n : ℕ
  /-- System matrix. -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- The witness. -/
  cert : LyapunovCert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid A
  /-- `P⁻¹`, computed by the checker; its diagonal gives one bound per state. -/
  Pinv : Matrix (Fin n) (Fin n) ℚ
  /-- **Proof** that `Pinv` is the inverse: `P · Pinv = 1`. -/
  Pinv_spec : cert.P * Pinv = 1
  /-- Disturbance bounds `δ`, `η` and `γ = Σ |Pᵢⱼ| δᵢ δⱼ`, if given. -/
  disturbance : Option ((Fin n → ℚ) × ℚ × ℚ)
  /-- **Proof** of the disturbance conditions. -/
  disturbance_spec : ∀ δ η γ, disturbance = some (δ, η, γ) →
    0 < η ∧ (1 + η) * cert.rho < 1 ∧ γ = ∑ i, ∑ j, |cert.P i j| * δ i * δ j

/-- **Bounded disturbances**: every trajectory of `x[k+1] = A x[k] + w[k]` with
`|w[k]ᵢ| ≤ δᵢ` obeys `x[k]ᵢ² ≤ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ')) / ε`,
`ρ' = (1 + η) ρ`. -/
theorem VerifiedLyapunov.disturbed_sq_le (V : VerifiedLyapunov) {δ : Fin V.n → ℚ} {η γ : ℚ}
    (hd : V.disturbance = some (δ, η, γ)) {x w : ℕ → Fin V.n → ℚ}
    (hx : ∀ k, x (k + 1) = V.A *ᵥ x k + w k) (hw : ∀ k i, |w k i| ≤ δ i) (k : ℕ)
    (i : Fin V.n) :
    x k i ^ 2 ≤ (((1 + η) * V.cert.rho) ^ k * quadForm V.cert.P (x 0) +
      (1 + 1 / η) * γ / (1 - (1 + η) * V.cert.rho)) / V.cert.eps := by
  obtain ⟨hη, hρ, hγ⟩ := V.disturbance_spec δ η γ hd
  refine V.valid.disturbed_sq_le hx (fun k => ?_) hη hρ k i
  rw [hγ]
  exact StateSpace.quadForm_le_of_abs_le _ (hw k)

/-- **Bounded disturbances, one bound per state**: the same trajectories obey
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ (ρ'ᵏ V(x[0]) + (1 + 1/η) γ / (1 − ρ'))`, so state `i` ends up within
`(P⁻¹)ᵢᵢ (1 + 1/η) γ / (1 − ρ')` (never more than the common bound of `disturbed_sq_le`). -/
theorem VerifiedLyapunov.disturbed_sq_le_inv (V : VerifiedLyapunov) {δ : Fin V.n → ℚ}
    {η γ : ℚ} (hd : V.disturbance = some (δ, η, γ)) {x w : ℕ → Fin V.n → ℚ}
    (hx : ∀ k, x (k + 1) = V.A *ᵥ x k + w k) (hw : ∀ k i, |w k i| ≤ δ i) (k : ℕ)
    (i : Fin V.n) :
    x k i ^ 2 ≤ V.Pinv i i * (((1 + η) * V.cert.rho) ^ k * quadForm V.cert.P (x 0) +
      (1 + 1 / η) * γ / (1 - (1 + η) * V.cert.rho)) := by
  obtain ⟨hη, hρ, hγ⟩ := V.disturbance_spec δ η γ hd
  refine V.valid.disturbed_sq_le_inv V.Pinv_spec hx (fun k => ?_) hη hρ k i
  rw [hγ]
  exact StateSpace.quadForm_le_of_abs_le _ (hw k)

/-- Every verified certificate gives the transient bound
`(Aᵏ x)ᵢ² ≤ ρᵏ V(x) / ε`. -/
theorem VerifiedLyapunov.sq_le (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (k : ℕ) (i : Fin V.n) :
    ((V.A ^ k) *ᵥ x) i ^ 2 ≤ V.cert.rho ^ k * quadForm V.cert.P x / V.cert.eps :=
  V.valid.sq_le x k i

/-- The tighter transient bound, one per state: `(Aᵏ x)ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x)`. -/
theorem VerifiedLyapunov.sq_le_inv (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (k : ℕ)
    (i : Fin V.n) :
    ((V.A ^ k) *ᵥ x) i ^ 2 ≤ V.Pinv i i * (V.cert.rho ^ k * quadForm V.cert.P x) :=
  V.valid.sq_le_inv V.Pinv_spec x k i

/-- Every verified certificate gives convergence to `0`. -/
theorem VerifiedLyapunov.tendsto_zero (V : VerifiedLyapunov) (x : Fin V.n → ℚ) (i : Fin V.n) :
    Filter.Tendsto (fun k => ((V.A ^ k) *ᵥ x) i) Filter.atTop (nhds 0) :=
  V.valid.tendsto_zero x i

/-- Raw (untrusted) continuous-time Lyapunov certificate. -/
structure CTLyapunovLit where
  /-- Must be `"ctlti-lyapunov"`. -/
  kind : String
  /-- System matrix of `ẋ = A x`. -/
  A : Array (Array RatLit)
  /-- Lyapunov matrix. -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- Decay rate `α > 0`. -/
  alpha : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P − ε I`. -/
  D1 : Array RatLit
  /-- Factor of `−(Aᵀ P + P A) − 2α P`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `−(Aᵀ P + P A) − 2α P`. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified continuous-time certificate: system, witness, validity proof. -/
structure VerifiedCTLyapunov where
  /-- State dimension. -/
  n : ℕ
  /-- System matrix (exact rationals). -/
  A : Matrix (Fin n) (Fin n) ℚ
  /-- The witness. -/
  cert : CTLyapunovCert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid A
  /-- `P⁻¹`, computed by the checker; its diagonal gives one bound per state. -/
  Pinv : Matrix (Fin n) (Fin n) ℚ
  /-- **Proof** that `Pinv` is the inverse: `P · Pinv = 1`. -/
  Pinv_spec : cert.P * Pinv = 1

/-- The certificate over `ℝ`, where solutions of `ẋ = A x` live. -/
def VerifiedCTLyapunov.real (V : VerifiedCTLyapunov) : CTLyapunovCert (Fin V.n) ℝ :=
  ⟨V.cert.P.map Rat.cast, V.cert.eps, V.cert.alpha, V.cert.L₁.map Rat.cast,
    fun i => (V.cert.D₁ i : ℝ), V.cert.L₂.map Rat.cast, fun i => (V.cert.D₂ i : ℝ)⟩

/-- Every real solution of `ẋ = A x` obeys
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. -/
theorem VerifiedCTLyapunov.sq_le (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x (V.A.map (Rat.cast : ℚ → ℝ) *ᵥ x t) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin V.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) * quadForm V.real.P (x 0) /
      (V.cert.eps : ℝ) :=
  V.valid.map_rat.sq_le hx ht i

/-- The tighter transient bound, one per state: every real solution of `ẋ = A x` obeys
`x(t)ᵢ² ≤ (P⁻¹)ᵢᵢ e^{−2αt} V(x(0))` for `t ≥ 0`. -/
theorem VerifiedCTLyapunov.sq_le_inv (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x (V.A.map (Rat.cast : ℚ → ℝ) *ᵥ x t) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin V.n) :
    x t i ^ 2 ≤ (V.Pinv i i : ℝ) *
      (Real.exp (-(2 * (V.cert.alpha : ℝ)) * t) * quadForm V.real.P (x 0)) := by
  have hG : V.cert.P.map (Rat.cast : ℚ → ℝ) * V.Pinv.map (Rat.cast : ℚ → ℝ) = 1 := by
    have e := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) V.Pinv_spec
    simpa [RingHom.map_mul] using e
  exact V.valid.map_rat.sq_le_inv hG hx ht i

/-- Every real solution of `ẋ = A x` tends to `0`. -/
theorem VerifiedCTLyapunov.tendsto_zero (V : VerifiedCTLyapunov) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x (V.A.map (Rat.cast : ℚ → ℝ) *ᵥ x t) t) (i : Fin V.n) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  V.valid.map_rat.tendsto_zero hx i

/-- One mode of a switched system: its matrix and the factorisation for it. -/
structure SwitchedModeLit where
  /-- The mode's matrix `A_m`. -/
  A : Array (Array RatLit)
  /-- Factor of `ρ P − A_mᵀ P A_m`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) common Lyapunov certificate for a switched system. -/
structure SwitchedLyapunovLit where
  /-- Must be `"dlti-switched-lyapunov"`. -/
  kind : String
  /-- The common Lyapunov matrix. -/
  P : Array (Array RatLit)
  /-- `ε > 0`. -/
  epsilon : RatLit
  /-- `0 ≤ ρ < 1`, the rate for every mode. -/
  rho : RatLit
  /-- Factor of `P − ε I`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P − ε I`. -/
  D1 : Array RatLit
  /-- The modes, at least one. -/
  modes : Array SwitchedModeLit
  deriving FromJson, ToJson, Repr

/-- A verified common Lyapunov certificate: modes, witness, validity proof. -/
structure VerifiedSwitched where
  /-- State dimension. -/
  n : ℕ
  /-- Number of modes. -/
  m : ℕ
  /-- The modes' matrices. -/
  A : Fin m → Matrix (Fin n) (Fin n) ℚ
  /-- The witness. -/
  cert : StateSpace.SwitchedLyapunovCert (Fin m) (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid A
  /-- `P⁻¹`, computed by the checker. -/
  Pinv : Matrix (Fin n) (Fin n) ℚ
  /-- **Proof** that `Pinv` is the inverse: `P · Pinv = 1`. -/
  Pinv_spec : cert.P * Pinv = 1

/-- Every trajectory of `x[k+1] = A_{s(k)} x[k]`, for every switching sequence `s`, obeys
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`. -/
theorem VerifiedSwitched.sq_le_inv (V : VerifiedSwitched) {s : ℕ → Fin V.m}
    {x : ℕ → Fin V.n → ℚ} (hx : ∀ k, x (k + 1) = V.A (s k) *ᵥ x k) (k : ℕ) (i : Fin V.n) :
    x k i ^ 2 ≤ V.Pinv i i * (V.cert.rho ^ k * quadForm V.cert.P (x 0)) :=
  V.valid.sq_le_inv V.Pinv_spec hx k i

/-- **Bounded uncertain parameters**: every trajectory of `x[k+1] = M[k] x[k]`, with each
`M[k]` in the convex hull of the modes (for a model affine in parameters known within bounds,
the corner matrices; the parameters may change at every step), obeys
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`. -/
theorem VerifiedSwitched.robust_sq_le_inv (V : VerifiedSwitched)
    {M : ℕ → Matrix (Fin V.n) (Fin V.n) ℚ} (hM : ∀ k, M k ∈ convexHull ℚ (Set.range V.A))
    {x : ℕ → Fin V.n → ℚ} (hx : ∀ k, x (k + 1) = M k *ᵥ x k) (k : ℕ) (i : Fin V.n) :
    x k i ^ 2 ≤ V.Pinv i i * (V.cert.rho ^ k * quadForm V.cert.P (x 0)) :=
  (sq_le_inv_mul_quadForm V.valid.symm V.valid.quadForm_nonneg V.Pinv_spec (x k) i).trans
    (mul_le_mul_of_nonneg_left (V.valid.decay_of_mem_convexHull hM hx k)
      (inv_diag_nonneg V.valid.quadForm_nonneg V.Pinv_spec i))

/-- Every trajectory tends to `0`, for every switching sequence. -/
theorem VerifiedSwitched.tendsto_zero (V : VerifiedSwitched) {s : ℕ → Fin V.m}
    {x : ℕ → Fin V.n → ℚ} (hx : ∀ k, x (k + 1) = V.A (s k) *ᵥ x k) (i : Fin V.n) :
    Filter.Tendsto (fun k => x k i) Filter.atTop (nhds 0) :=
  V.valid.tendsto_zero hx i

section Parse

/-- `P⁻¹` by exact Gauss–Jordan elimination (untrusted: callers check `P · G = 1`). A valid
certificate has `P ≥ ε I` with `ε > 0`, so `P` is always invertible. -/
def inverseOf {n : ℕ} (P : Matrix (Fin n) (Fin n) ℚ) :
    Except String (Matrix (Fin n) (Fin n) ℚ) :=
  match invertQ? (Array.ofFn fun i => Array.ofFn fun j => P i j) with
  | some g => pure fun i j => (g.getD i #[]).getD j 0
  | none => throw "P is singular, so it is not positive definite"

/-- Validate a raw Lyapunov certificate. -/
def verifyLyapunov (c : LyapunovLit) : Except String VerifiedLyapunov := do
  unless c.kind = "dlti-lyapunov" do throw s!"kind: expected \"dlti-lyapunov\", got \"{c.kind}\""
  let n := c.A.size
  checkMatrix "A" c.A n n
  checkMatrix "P" c.P n n
  checkMatrix "L1" c.L1 n n
  checkMatrix "L2" c.L2 n n
  checkVector "D1" c.D1 n
  checkVector "D2" c.D2 n
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.rho.den = 0 then throw "rho: zero denominator"
  let mat (a : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → ℚ := fun i => vecEntry a i
  let A := mat c.A
  let cert : LyapunovCert (Fin n) ℚ :=
    { P := mat c.P, eps := c.epsilon.toRat, rho := c.rho.toRat,
      L₁ := mat c.L1, D₁ := vec c.D1, L₂ := mat c.L2, D₂ := vec c.D2 }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.rho ∧ cert.rho < 1) do throw "rho must satisfy 0 ≤ rho < 1"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₂ i < 0)) then
    throw s!"D2[{i}] is negative: rho·P - Aᵀ·P·A is not positive semidefinite, so V may \
      not shrink by rho = {cert.rho} ≈ {Float.ofInt cert.rho.num / Float.ofNat cert.rho.den} \
      at every step (rho too small for this P)"
  unless decide (cert.P - cert.eps • 1 = cert.L₁ * Matrix.diagonal cert.D₁ * cert.L₁ᵀ) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  unless decide (cert.rho • cert.P - Aᵀ * cert.P * A =
      cert.L₂ * Matrix.diagonal cert.D₂ * cert.L₂ᵀ) do
    throw "rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ"
  let G ← inverseOf cert.P
  if hG : cert.P * G = 1 then
  if h : cert.Valid A then
    match c.disturbance with
    | none => pure ⟨n, A, cert, h, G, hG, none, fun _ _ _ e => by simp at e⟩
    | some d =>
      checkVector "disturbance.bound" d.bound n
      if d.eta.den = 0 then throw "disturbance.eta: zero denominator"
      let δ := vec d.bound
      let η := d.eta.toRat
      if let some i := (List.finRange n).find? (fun i => decide (δ i < 0)) then
        throw s!"disturbance.bound[{i}] is negative"
      unless decide (0 < η) do throw "disturbance.eta must be > 0"
      unless decide ((1 + η) * cert.rho < 1) do
        throw "disturbance: need (1 + eta)·rho < 1 (choose a smaller eta)"
      let γ := ∑ i, ∑ j, |cert.P i j| * δ i * δ j
      if hd : 0 < η ∧ (1 + η) * cert.rho < 1 then
        pure ⟨n, A, cert, h, G, hG, some (δ, η, γ), fun δ' η' γ' e => by
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          exact ⟨hd.1, hd.2, rfl⟩⟩
      else throw "certificate invalid (disturbance)"
  else throw "certificate invalid"
  else throw "P is not invertible (internal: the inverse found does not check)"

/-- Parse a JSON string and `verifyLyapunov` it. -/
def verifyLyapunovJson (s : String) : Except String VerifiedLyapunov := do
  let j ← Json.parse s
  let c ← fromJson? (α := LyapunovLit) j
  verifyLyapunov c

/-- Validate a raw continuous-time Lyapunov certificate. -/
def verifyCTLyapunov (c : CTLyapunovLit) : Except String VerifiedCTLyapunov := do
  unless c.kind = "ctlti-lyapunov" do
    throw s!"kind: expected \"ctlti-lyapunov\", got \"{c.kind}\""
  let n := c.A.size
  checkMatrix "A" c.A n n
  checkMatrix "P" c.P n n
  checkMatrix "L1" c.L1 n n
  checkMatrix "L2" c.L2 n n
  checkVector "D1" c.D1 n
  checkVector "D2" c.D2 n
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  let mat (a : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → ℚ := fun i => vecEntry a i
  let A := mat c.A
  let cert : CTLyapunovCert (Fin n) ℚ :=
    { P := mat c.P, eps := c.epsilon.toRat, alpha := c.alpha.toRat,
      L₁ := mat c.L1, D₁ := vec c.D1, L₂ := mat c.L2, D₂ := vec c.D2 }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 < cert.alpha) do throw "alpha must be > 0"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₂ i < 0)) then
    throw s!"D2[{i}] is negative"
  unless decide (cert.P - cert.eps • 1 = cert.L₁ * Matrix.diagonal cert.D₁ * cert.L₁ᵀ) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  unless decide (-(Aᵀ * cert.P + cert.P * A) - (2 * cert.alpha) • cert.P =
      cert.L₂ * Matrix.diagonal cert.D₂ * cert.L₂ᵀ) do
    throw "-(Aᵀ·P + P·A) - 2·alpha·P ≠ L2·diag(D2)·L2ᵀ"
  let G ← inverseOf cert.P
  if hG : cert.P * G = 1 then
    if h : cert.Valid A then pure ⟨n, A, cert, h, G, hG⟩
    else throw "certificate invalid"
  else throw "P is not invertible (internal: the inverse found does not check)"

/-- Parse a JSON string and `verifyCTLyapunov` it. -/
def verifyCTLyapunovJson (s : String) : Except String VerifiedCTLyapunov := do
  let j ← Json.parse s
  let c ← fromJson? (α := CTLyapunovLit) j
  verifyCTLyapunov c

/-- Validate a raw common Lyapunov certificate for a switched system. -/
def verifySwitched (c : SwitchedLyapunovLit) : Except String VerifiedSwitched := do
  unless c.kind = "dlti-switched-lyapunov" do
    throw s!"kind: expected \"dlti-switched-lyapunov\", got \"{c.kind}\""
  let n := c.P.size
  let m := c.modes.size
  if m = 0 then throw "modes: at least one mode is needed"
  checkMatrix "P" c.P n n
  checkMatrix "L1" c.L1 n n
  checkVector "D1" c.D1 n
  for j in [0:m] do
    let md := c.modes[j]!
    checkMatrix s!"modes[{j}].A" md.A n n
    checkMatrix s!"modes[{j}].L2" md.L2 n n
    checkVector s!"modes[{j}].D2" md.D2 n
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.rho.den = 0 then throw "rho: zero denominator"
  let mat (a : Array (Array RatLit)) : Matrix (Fin n) (Fin n) ℚ := fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → ℚ := fun i => vecEntry a i
  let A : Fin m → Matrix (Fin n) (Fin n) ℚ := fun j => mat (c.modes.getD j default).A
  let cert : StateSpace.SwitchedLyapunovCert (Fin m) (Fin n) ℚ :=
    { P := mat c.P, eps := c.epsilon.toRat, rho := c.rho.toRat, L₁ := mat c.L1,
      D₁ := vec c.D1, L₂ := fun j => mat (c.modes.getD j default).L2,
      D₂ := fun j => vec (c.modes.getD j default).D2 }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.rho ∧ cert.rho < 1) do throw "rho must satisfy 0 ≤ rho < 1"
  if let some i := (List.finRange n).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] is negative"
  unless decide (cert.P - cert.eps • 1 = cert.L₁ * Matrix.diagonal cert.D₁ * cert.L₁ᵀ) do
    throw "P - epsilon·I ≠ L1·diag(D1)·L1ᵀ"
  for j in List.finRange m do
    if let some i := (List.finRange n).find? (fun i => decide (cert.D₂ j i < 0)) then
      throw s!"modes[{j}].D2[{i}] is negative: rho·P - Aᵀ·P·A is not positive \
        semidefinite in mode {j}, so V may not shrink by rho = {cert.rho} ≈ \
        {Float.ofInt cert.rho.num / Float.ofNat cert.rho.den} there (rho too small for this P)"
    unless decide (cert.rho • cert.P - (A j)ᵀ * cert.P * A j =
        cert.L₂ j * Matrix.diagonal (cert.D₂ j) * (cert.L₂ j)ᵀ) do
      throw s!"mode {j}: rho·P - Aᵀ·P·A ≠ L2·diag(D2)·L2ᵀ (the factorisation does not fit \
        this mode's A)"
  let G ← inverseOf cert.P
  if hG : cert.P * G = 1 then
    if h : cert.Valid A then pure ⟨n, m, A, cert, h, G, hG⟩
    else throw "certificate invalid"
  else throw "P is not invertible (internal: the inverse found does not check)"

/-- Parse a JSON string and `verifySwitched` it. -/
def verifySwitchedJson (s : String) : Except String VerifiedSwitched := do
  let j ← Json.parse s
  let c ← fromJson? (α := SwitchedLyapunovLit) j
  verifySwitched c

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsLyapunov

open Englib.Run Englib.Cert

/-- Checks `dlti-lyapunov` certificates. -/
def checkDltiLyapunov : KindCheck := .custom fun kind contents report => do
  match verifyLyapunovJson contents with
  | .ok V =>
    let rho := toString V.cert.rho
    let factor : Fin V.n → ℚ := fun i => V.Pinv i i
    let factors := toJson ((List.finRange V.n).map fun i => toString (factor i))
    match V.disturbance with
    | none =>
      report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
        ("rho", rho), ("stateBoundFactors", factors)]
        (s!"  (exponentially stable: V(x_k) ≤ rho^k V(x_0), rho = {rho}; each state " ++
          s!"x_k,i^2 ≤ c_i rho^k V(x_0), c = {perStateText factor}; states = {V.n})")
    | some (_, η, γ) =>
      let ρ' := (1 + η) * V.cert.rho
      let B := (1 + 1 / η) * γ / (1 - ρ')
      let ub := B / V.cert.eps
      let ubs : Fin V.n → ℚ := fun i => factor i * B
      report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
        ("rho", rho), ("disturbedRate", toString ρ'), ("gamma", toString γ),
        ("ultimateBound", toString ub), ("stateBoundFactors", factors),
        ("ultimateBounds", toJson ((List.finRange V.n).map fun i => toString (ubs i)))]
        (s!"  (exponentially stable, rho = {rho}; with the bounded disturbance each " ++
          s!"state ends up within x_i^2 ≤ {perStateText ubs} (all states: " ++
          s!"≤ {showShort ub}); states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- Checks `dlti-switched-lyapunov` certificates. -/
def checkDltiSwitchedLyapunov : KindCheck := .custom fun kind contents report => do
  match verifySwitchedJson contents with
  | .ok V =>
    let rho := toString V.cert.rho
    let factor : Fin V.n → ℚ := fun i => V.Pinv i i
    report true [("kind", kind), ("verdict", "exponentially-stable-under-switching"),
      ("states", V.n), ("modes", V.m), ("rho", rho),
      ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
      (s!"  (exponentially stable for every switching sequence, and for every matrix in " ++
        s!"the convex hull of the modes, even changing at every step: V(x_k) ≤ " ++
        s!"rho^k V(x_0), " ++
        s!"rho = {rho} ≈ {Float.ofInt V.cert.rho.num / Float.ofNat V.cert.rho.den}; " ++
        s!"each state x_k,i^2 ≤ c_i rho^k V(x_0), c = {perStateText factor}; " ++
        s!"modes = {V.m}, states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- Checks `ctlti-lyapunov` certificates. -/
def checkCtltiLyapunov : KindCheck := .custom fun kind contents report => do
  match verifyCTLyapunovJson contents with
  | .ok V =>
    let alpha := toString V.cert.alpha
    let factor : Fin V.n → ℚ := fun i => V.Pinv i i
    report true [("kind", kind), ("verdict", "exponentially-stable"), ("states", V.n),
      ("alpha", alpha),
      ("stateBoundFactors", toJson ((List.finRange V.n).map fun i => toString (factor i)))]
      (s!"  (exponentially stable: V(x(t)) ≤ exp(-2 alpha t) V(x(0)), alpha = {alpha}; " ++
        s!"each state x_i(t)^2 ≤ c_i exp(-2 alpha t) V(x(0)), c = {perStateText factor}; " ++
        s!"states = {V.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-lyapunov", check := checkDltiLyapunov,
    help :=
      "  kind = dlti-lyapunov:   Lyapunov certificate for x[k+1] = A x[k]\n" ++
      "                          (exponential stability with rate rho)\n" },
  { kind := "dlti-switched-lyapunov", check := checkDltiSwitchedLyapunov,
    help :=
      "  kind = dlti-switched-lyapunov: one Lyapunov certificate for every mode of\n" ++
      "                          x[k+1] = A_s(k) x[k] (stable for every switching sequence)\n" },
  { kind := "ctlti-lyapunov", check := checkCtltiLyapunov }]

end Englib.Cert.Kinds.CoreDynamicsLyapunov
