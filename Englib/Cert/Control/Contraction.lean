/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Sector
public import Englib.Control.Contraction

/-!
# Contraction certificates (JSON)

A `dlti-contraction` certificate claims that any two motions of
`x[k+1] = A x[k] + B φ(C x[k]) + d[k]` with the same input `d` approach each other
exponentially, for every nonlinearity whose slopes lie in `[aᵢ, bᵢ]` on each channel
(`Englib.Control.Contraction`). Its fields are those of a `dlti-sector` certificate (`A`, `B`,
`C`, `a`, `b`, `P`, `epsilon`, `rho`, `tau`, `L1`, `D1`, `L2`, `D2`), with
`"kind": "dlti-contraction"`; the bounds `a`, `b` are on the **slopes** of the nonlinearities,
not only on their values.

## Main definitions

* `Cert.verifyContractionJson`: the same checks as `Cert.verifySector`.

## Main statements

* `Cert.VerifiedSector.contract_sq_le`: every state of the difference of two motions,
  `(x[k] − y[k])ᵢ² ≤ ρᵏ V(x[0] − y[0]) / ε`.

## Tags

certificate, JSON, contraction, incremental stability
-/

@[expose] public section

open Englib.Run Matrix

namespace Englib.Cert

/-- Two motions with the same input, whose nonlinearities have slopes within the certificate's
bounds, approach each other: `(x[k] − y[k])ᵢ² ≤ ρᵏ V(x[0] − y[0]) / ε`. -/
theorem VerifiedSector.contract_sq_le (V : VerifiedSector) {f : ℕ → Fin V.m → ℚ → ℚ}
    (hf : ∀ k i, Contraction.SlopeIn (V.cert.a i) (V.cert.b i) (f k i))
    {d : ℕ → Fin V.n → ℚ} {x y : ℕ → Fin V.n → ℚ}
    (hx : ∀ k, x (k + 1) = V.G.A *ᵥ x k + V.G.B *ᵥ (fun i => f k i ((V.G.C *ᵥ x k) i)) + d k)
    (hy : ∀ k, y (k + 1) = V.G.A *ᵥ y k + V.G.B *ᵥ (fun i => f k i ((V.G.C *ᵥ y k) i)) + d k)
    (k : ℕ) (i : Fin V.n) :
    (x k i - y k i) ^ 2 ≤ V.cert.rho ^ k * quadForm V.cert.P (x 0 - y 0) / V.cert.eps :=
  V.valid.contract_sq_le hf hx hy k i

/-- Validate a raw contraction certificate: a sector certificate whose bounds are read as
bounds on slopes. -/
def verifyContraction (c : SectorLit) : Except String VerifiedSector := do
  unless c.kind = "dlti-contraction" do
    throw s!"kind: expected \"dlti-contraction\", got \"{c.kind}\""
  verifySector { c with kind := "dlti-sector" }

/-- Parse a JSON string and `verifyContraction` it. -/
def verifyContractionJson (s : String) : Except String VerifiedSector := do
  let j ← Json.parse s
  let c ← fromJson? (α := SectorLit) j
  verifyContraction c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlContraction

open Englib.Run Englib.Cert

/-- Checks `dlti-contraction` certificates. -/
def checkDltiContraction : KindCheck := .custom fun kind contents report => do
  match verifyContractionJson contents with
  | .ok V =>
    let evidence := ["the linear part A, B, C",
      "every slope of each nonlinearity lies in [a, b] (for example its derivative does)"]
    report true [("kind", kind), ("verdict", "contracting"), ("states", V.n),
      ("channels", V.m), ("rho", toString V.cert.rho), ("evidenceNeeded", toJson evidence)]
      (s!"  (contracting: any two motions with the same input approach each other, " ++
        s!"V(x_k - y_k) ≤ rho^k V(x_0 - y_0), rho = {showShort V.cert.rho}, for every " ++
        s!"nonlinearity with slopes in the bounds; evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-contraction", check := checkDltiContraction,
    help :=
      "  kind = dlti-contraction: any two motions of x[k+1] = A x + B phi(C x) + d approach\n" ++
      "                          each other, for nonlinearities with slopes in [a, b]\n" }]

end Englib.Cert.Kinds.ControlContraction
