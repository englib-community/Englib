/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.HTwo.Defs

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

open Englib.Run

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
  n : Nat
  /-- Number of inputs. -/
  m : Nat
  /-- Number of outputs. -/
  p : Nat
  /-- The system. -/
  G : DLTIQ n m p
  /-- The witness. -/
  cert : H2CertQ n
  /-- **Proof** of validity. -/
  valid : cert.Valid G

/-- A verified continuous-time `H₂` certificate. -/
structure VerifiedCTH2 where
  /-- Number of states. -/
  n : Nat
  /-- Number of inputs. -/
  m : Nat
  /-- Number of outputs. -/
  p : Nat
  /-- The system. -/
  G : DLTIQ n m p
  /-- The witness. -/
  cert : H2CertQ n
  /-- **Proof** of validity. -/
  valid : cert.CTValid G

section Parse

/-- Shapes, then the system and the raw witness parts, shared by both kinds. -/
def h2Parts (c : H2Lit) : Except String (Σ n m p : Nat, DLTIQ n m p ×
    (Fin n → Fin n → Rat) × (Fin n → Fin n → Rat) × (Fin n → Rat) ×
    (Fin n → Fin n → Rat) × (Fin n → Rat)) := do
  let n := c.A.size
  needSome "A" "state" n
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
  let mat {r s : Nat} (a : Array (Array RatLit)) : Fin r → Fin s → Rat :=
    fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → Rat := fun i => vecEntry a i
  if let some i := (List.finRange n).find? (fun i => decide (vec c.D0 i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.finRange n).find? (fun i => decide (vec c.DM i < 0)) then
    throw s!"DM[{i}] is negative"
  let P : Fin n → Fin n → Rat := mat c.P
  let L0 : Fin n → Fin n → Rat := mat c.L0
  unless decide (MatQ.Same P (MatQ.ldl L0 (vec c.D0))) do
    throw "P ≠ L0·diag(D0)·L0ᵀ"
  pure ⟨n, m, p, ⟨mat c.A, mat c.B, mat c.C, mat c.D⟩, P, L0, vec c.D0, mat c.LM, vec c.DM⟩

/-- Validate a raw discrete-time `H₂` certificate. -/
def verifyH2 (c : H2Lit) : Except String VerifiedH2 := do
  unless c.kind = "dlti-h2" do
    throw s!"kind: expected \"dlti-h2\", got \"{c.kind}\""
  let ⟨n, m, p, G, P, L0, D0, LM, DM⟩ ← h2Parts c
  let cert : H2CertQ n := ⟨P, c.nu.toRat, L0, D0, LM, DM⟩
  unless decide (MatQ.Same (H2CertQ.h2Matrix G P) (MatQ.ldl LM DM)) do
    throw "P − AᵀPA − CᵀC ≠ LM·diag(DM)·LMᵀ (P does not bound the output energy of this \
      system)"
  let tr := H2CertQ.traceQ (MatQ.add (MatQ.mul (MatQ.mul (MatQ.transpose G.B) P) G.B)
    (MatQ.mul (MatQ.transpose G.D) G.D))
  unless decide (tr ≤ cert.nu) do
    throw s!"trace(BᵀPB + DᵀD) = {tr} > nu = {cert.nu}: the claimed bound is too small"
  if h : cert.Valid G then pure ⟨n, m, p, G, cert, h⟩
  else throw "certificate invalid"

/-- Validate a raw continuous-time `H₂` certificate. -/
def verifyCTH2 (c : H2Lit) : Except String VerifiedCTH2 := do
  unless c.kind = "ctlti-h2" do
    throw s!"kind: expected \"ctlti-h2\", got \"{c.kind}\""
  let ⟨n, m, p, G, P, L0, D0, LM, DM⟩ ← h2Parts c
  let cert : H2CertQ n := ⟨P, c.nu.toRat, L0, D0, LM, DM⟩
  unless decide (MatQ.Same G.D fun _ _ => 0) do
    throw "D must be 0 in continuous time (with a direct feedthrough the H₂ norm is infinite)"
  unless decide (MatQ.Same (H2CertQ.ctH2Matrix G P) (MatQ.ldl LM DM)) do
    throw "−(AᵀP + PA) − CᵀC ≠ LM·diag(DM)·LMᵀ (P does not bound the output energy of this \
      system)"
  let tr := H2CertQ.traceQ (MatQ.mul (MatQ.mul (MatQ.transpose G.B) P) G.B)
  unless decide (tr ≤ cert.nu) do
    throw s!"trace(BᵀPB) = {tr} > nu = {cert.nu}: the claimed bound is too small"
  if h : cert.CTValid G then pure ⟨n, m, p, G, cert, h⟩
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
  let res : Except String (Rat × Nat × Nat × Nat) :=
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
