/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.HTwo.Continuous

/-!
# `H₂` certificates (JSON)

A `dlti-h2` certificate claims that the squared `H₂` norm of
`x[k+1] = A x[k] + B w[k]`, `z[k] = C x[k] + D w[k]` is at most `ν`, with the witness of
`Englib.Control.HTwo`; a `ctlti-h2` certificate claims the same for `ẋ = A x + B w`,
`z = C x` (`Englib.Control.HTwo.Continuous`, `D` must be `0`):

```json
{ "kind": "dlti-h2",
  "A": [[...]], "B": [[...]], "C": [[...]], "D": [[...]],
  "P": [[...]], "nu": {...},
  "L0": [[...]], "D0": [...], "LM": [[...]], "DM": [...] }
```

with `P = L0·diag(D0)·L0ᵀ`, `D0 ≥ 0`, `M = LM·diag(DM)·LMᵀ`, `DM ≥ 0`, where
`M = P − AᵀPA − CᵀC` (discrete) or `M = −(AᵀP + PA) − CᵀC` (continuous), and
`trace(BᵀPB + DᵀD) ≤ ν`.

## Main definitions

* `Cert.H2Lit`: the raw, untrusted schema.
* `Cert.VerifiedH2`, `Cert.verifyH2`, `Cert.verifyH2Json` (discrete).
* `Cert.VerifiedCTH2`, `Cert.verifyCTH2`, `Cert.verifyCTH2Json` (continuous).

## Main statements

* `Cert.VerifiedH2.impulse_energy_le`: `Σ_j Σ_{k<N} |z_j[k]|² ≤ ν` for the impulse responses.
* `Cert.VerifiedCTH2.impulse_energy_le`: over `ℝ`, `Σ_j ∫₀ᵀ |z_j|² ≤ ν`.

## Tags

certificate, H2 norm, impulse response, output energy, JSON
-/

@[expose] public section

open Englib.Run Matrix Englib.StateSpace

namespace Englib.Cert

/-- Raw (untrusted) `H₂` certificate. -/
structure H2Lit where
  /-- `"dlti-h2"` or `"ctlti-h2"`. -/
  kind : String
  /-- State matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- Output matrix, `p × n`. -/
  C : Array (Array RatLit)
  /-- Feedthrough matrix, `p × m` (zero in continuous time). -/
  D : Array (Array RatLit)
  /-- Output-energy matrix, `n × n`. -/
  P : Array (Array RatLit)
  /-- The claimed bound on the squared `H₂` norm. -/
  nu : RatLit
  /-- Factor of `P`. -/
  L0 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P`. -/
  D0 : Array RatLit
  /-- Factor of the `H₂` matrix, `n × n`. -/
  LM : Array (Array RatLit)
  /-- Diagonal of the factorisation of the `H₂` matrix. -/
  DM : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified discrete-time `H₂` certificate. -/
structure VerifiedH2 where
  /-- Number of states. -/
  n : ℕ
  /-- Number of inputs. -/
  m : ℕ
  /-- Number of outputs. -/
  p : ℕ
  /-- The system. -/
  G : StateSpace ℚ (Fin n) (Fin m) (Fin p)
  /-- The witness. -/
  cert : H2Cert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid G

/-- The impulse responses from rest have total energy at most `ν`, over every horizon. -/
theorem VerifiedH2.impulse_energy_le (V : VerifiedH2) (N : ℕ) :
    ∑ j, ∑ k ∈ Finset.range N, V.G.outputs 0 (impulse j) k ⬝ᵥ V.G.outputs 0 (impulse j) k ≤
      V.cert.nu :=
  V.valid.impulse_energy_le N

/-- A verified continuous-time `H₂` certificate. -/
structure VerifiedCTH2 where
  /-- Number of states. -/
  n : ℕ
  /-- Number of inputs. -/
  m : ℕ
  /-- Number of outputs. -/
  p : ℕ
  /-- The system. -/
  G : StateSpace ℚ (Fin n) (Fin m) (Fin p)
  /-- The witness. -/
  cert : CTH2Cert (Fin n) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid G

/-- For the real system, the free motions `x_j` that start at `B e_j` (the impulse
responses) have `Σ_j ∫₀ᵀ |C x_j|² ≤ ν` for every `T ≥ 0`. -/
theorem VerifiedCTH2.impulse_energy_le (V : VerifiedCTH2) {x : Fin V.m → ℝ → Fin V.n → ℝ}
    (hx : ∀ j t, HasDerivAt (x j) (V.G.castRat.A *ᵥ x j t) t)
    (h0 : ∀ j, x j 0 = V.G.castRat.B *ᵥ Pi.single j 1) {T : ℝ} (hT : 0 ≤ T) :
    ∑ j, ∫ t in (0 : ℝ)..T, (V.G.castRat.C *ᵥ x j t) ⬝ᵥ (V.G.castRat.C *ᵥ x j t) ≤
      (V.cert.nu : ℝ) :=
  V.valid.map_rat.impulse_energy_le hx h0 hT

section Parse

/-- Shapes, then the system and the raw witness parts, shared by both kinds. -/
def h2Parts (c : H2Lit) : Except String (Σ n m p : ℕ, StateSpace ℚ (Fin n) (Fin m) (Fin p) ×
    Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ) ×
    Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)) := do
  let n := c.A.size
  let m := (c.B.getD 0 #[]).size
  let p := c.C.size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "C" c.C p n
  checkMatrix "D" c.D p m
  checkMatrix "P" c.P n n
  checkMatrix "L0" c.L0 n n
  checkVector "D0" c.D0 n
  checkMatrix "LM" c.LM n n
  checkVector "DM" c.DM n
  if c.nu.den = 0 then throw "nu: zero denominator"
  let mat {r s : ℕ} (a : Array (Array RatLit)) : Matrix (Fin r) (Fin s) ℚ :=
    fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → ℚ := fun i => vecEntry a i
  if let some i := (List.finRange n).find? (fun i => decide (vec c.D0 i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (vec c.DM i < 0)) then
    throw s!"DM[{i}] is negative"
  let P : Matrix (Fin n) (Fin n) ℚ := mat c.P
  let L0 : Matrix (Fin n) (Fin n) ℚ := mat c.L0
  unless decide (P = L0 * Matrix.diagonal (vec c.D0) * L0ᵀ) do
    throw "P ≠ L0·diag(D0)·L0ᵀ"
  pure ⟨n, m, p, ⟨mat c.A, mat c.B, mat c.C, mat c.D⟩, P, L0, vec c.D0, mat c.LM, vec c.DM⟩

/-- Validate a raw discrete-time `H₂` certificate. -/
def verifyH2 (c : H2Lit) : Except String VerifiedH2 := do
  unless c.kind = "dlti-h2" do
    throw s!"kind: expected \"dlti-h2\", got \"{c.kind}\""
  let ⟨n, m, p, G, P, L0, D0, LM, DM⟩ ← h2Parts c
  let cert : H2Cert (Fin n) ℚ := ⟨P, c.nu.toRat, L0, D0, LM, DM⟩
  unless decide (h2Matrix G P = LM * Matrix.diagonal DM * LMᵀ) do
    throw "P − AᵀPA − CᵀC ≠ LM·diag(DM)·LMᵀ (P does not bound the output energy of this \
      system)"
  let tr := trace (G.Bᵀ * P * G.B + G.Dᵀ * G.D)
  unless decide (tr ≤ cert.nu) do
    throw s!"trace(BᵀPB + DᵀD) = {tr} > nu = {cert.nu}: the claimed bound is too small"
  if h : cert.Valid G then pure ⟨n, m, p, G, cert, h⟩
  else throw "certificate invalid"

/-- Validate a raw continuous-time `H₂` certificate. -/
def verifyCTH2 (c : H2Lit) : Except String VerifiedCTH2 := do
  unless c.kind = "ctlti-h2" do
    throw s!"kind: expected \"ctlti-h2\", got \"{c.kind}\""
  let ⟨n, m, p, G, P, L0, D0, LM, DM⟩ ← h2Parts c
  let cert : CTH2Cert (Fin n) ℚ := ⟨P, c.nu.toRat, L0, D0, LM, DM⟩
  unless decide (G.D = 0) do
    throw "D must be 0 in continuous time (with a direct feedthrough the H₂ norm is infinite)"
  unless decide (ctH2Matrix G P = LM * Matrix.diagonal DM * LMᵀ) do
    throw "−(AᵀP + PA) − CᵀC ≠ LM·diag(DM)·LMᵀ (P does not bound the output energy of this \
      system)"
  let tr := trace (G.Bᵀ * P * G.B)
  unless decide (tr ≤ cert.nu) do
    throw s!"trace(BᵀPB) = {tr} > nu = {cert.nu}: the claimed bound is too small"
  if h : cert.Valid G then pure ⟨n, m, p, G, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyH2` it. -/
def verifyH2Json (s : String) : Except String VerifiedH2 := do
  verifyH2 (← fromJson? (α := H2Lit) (← Json.parse s))

/-- Parse a JSON string and `verifyCTH2` it. -/
def verifyCTH2Json (s : String) : Except String VerifiedCTH2 := do
  verifyCTH2 (← fromJson? (α := H2Lit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlHTwo

open Englib.Run Englib.Cert

/-- Checks `dlti-h2` and `ctlti-h2` certificates. -/
def checkDltiH2 : KindCheck := .custom fun kind contents report => do
  let res : Except String (ℚ × ℕ × ℕ × ℕ) :=
    if kind == "dlti-h2" then
      (verifyH2Json contents).map fun V => (V.cert.nu, V.n, V.m, V.p)
    else (verifyCTH2Json contents).map fun V => (V.cert.nu, V.n, V.m, V.p)
  match res with
  | .ok (nu, n, m, p) =>
    let norm := Float.sqrt (Float.ofInt nu.num / Float.ofNat nu.den)
    let energy := if kind == "dlti-h2" then "sum over k of |z_j[k]|^2"
      else "integral of |z_j|^2"
    report true [("kind", kind), ("verdict", "h2-bounded"), ("states", n),
      ("inputs", m), ("outputs", p), ("nu", toString nu), ("h2NormApprox", toJson norm)]
      (s!"  (squared H2 norm at most nu = {nu} (norm ≈ {norm}): the impulse responses " ++
        s!"z_j from rest have total energy, sum over j of {energy}, at most nu; " ++
        s!"states = {n}, inputs = {m}, outputs = {p})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-h2", check := checkDltiH2,
    help :=
      "  kind = dlti-h2 / ctlti-h2: squared H2 norm (energy of the impulse responses, mean\n" ++
      "                          square output under unit white noise) is at most nu\n" },
  { kind := "ctlti-h2", check := checkDltiH2 }]

end Englib.Cert.Kinds.ControlHTwo
