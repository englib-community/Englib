/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Lyapunov.SOS
public import Englib.Core.Dynamics.Lyapunov.SOSDiscrete

/-!
# Certificates: polynomial maps in discrete time (`dt-sos-lyapunov`)

Parses an untrusted JSON certificate for a polynomial map `x[k+1] = f(x[k])` and a polynomial
Lyapunov function `V` (`Englib.Core.Dynamics.Lyapunov.SOSDiscrete`), and checks it exactly.
A verified certificate comes with a **proof** that every motion that starts with
`V(x[0]) ≤ c` obeys `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`; with no multiplier (`z3` empty), every motion.

## Main definitions

* `Cert.DTSOSLit`: the raw, untrusted schema.
* `Cert.VerifiedDTSOS`: the parsed map and certificate with a **proof** of validity.
* `Cert.verifyDTSOS`, `Cert.verifyDTSOSJson`.

## Main statements

* `Cert.VerifiedDTSOS.sq_le`, `Cert.VerifiedDTSOS.tendsto_zero`.

## Tags

certificate, sum of squares, polynomial map, discrete time, region of attraction
-/

@[expose] public section

open Englib.Run Matrix Englib.MvPoly

namespace Englib.Cert

/-- Raw (untrusted) discrete-time SOS certificate. -/
structure DTSOSLit where
  /-- Must be `"dt-sos-lyapunov"`. -/
  kind : String
  /-- The map: `x[k+1]ⱼ = f[j](x[k])`, one polynomial per state. -/
  f : Array (Array PolyTermLit)
  /-- The Lyapunov function. -/
  V : Array PolyTermLit
  /-- `ε > 0` with `V(x) ≥ ε |x|²`. -/
  epsilon : RatLit
  /-- `0 ≤ ρ ≤ 1` with `V(f(x)) ≤ ρ V(x)`. -/
  rho : RatLit
  /-- The level `c` of the region `V(x) ≤ c` (ignored when `z3` is empty). -/
  level : RatLit
  /-- Monomials of the first Gram form. -/
  z1 : Array (Array Nat)
  /-- Factor of `Q1`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of `Q1`. -/
  D1 : Array RatLit
  /-- Monomials of the second Gram form. -/
  z2 : Array (Array Nat)
  /-- Factor of `Q2`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of `Q2`. -/
  D2 : Array RatLit
  /-- Monomials of the multiplier (empty for a global certificate). -/
  z3 : Array (Array Nat)
  /-- Factor of `Q3`. -/
  L3 : Array (Array RatLit)
  /-- Diagonal of `Q3`. -/
  D3 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified discrete-time SOS certificate. -/
structure VerifiedDTSOS where
  /-- Number of states. -/
  n : ℕ
  /-- Size of the first Gram basis. -/
  m₁ : ℕ
  /-- Size of the second Gram basis. -/
  m₂ : ℕ
  /-- Size of the multiplier's basis (`0`: global). -/
  m₃ : ℕ
  /-- The map. -/
  f : Fin n → MvPoly
  /-- The witness. -/
  cert : DTSOSCert n m₁ m₂ m₃
  /-- **Proof** of validity. -/
  valid : cert.Valid f

/-- Every motion `x[k+1] = f(x[k])` that starts with `V(x[0]) ≤ c` (any start when there is
no multiplier) obeys `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`. -/
theorem VerifiedDTSOS.sq_le (W : VerifiedDTSOS) {x : ℕ → Fin W.n → ℝ}
    (hx : ∀ k, x (k + 1) = stepMap W.f (x k))
    (h0 : ev W.cert.V (env (x 0)) ≤ W.cert.level ∨ W.m₃ = 0) (k : ℕ) (i : Fin W.n) :
    x k i ^ 2 ≤ (W.cert.rho : ℝ) ^ k * ev W.cert.V (env (x 0)) / W.cert.eps :=
  W.valid.sq_le hx h0 k i

/-- When `ρ < 1`, every such motion goes to `0`. -/
theorem VerifiedDTSOS.tendsto_zero (W : VerifiedDTSOS) (hr : W.cert.rho < 1)
    {x : ℕ → Fin W.n → ℝ} (hx : ∀ k, x (k + 1) = stepMap W.f (x k))
    (h0 : ev W.cert.V (env (x 0)) ≤ W.cert.level ∨ W.m₃ = 0) (i : Fin W.n) :
    Filter.Tendsto (fun k => x k i) Filter.atTop (nhds 0) :=
  W.valid.tendsto_zero hr hx h0 i

/-- Validate a raw discrete-time SOS certificate, naming the first condition that fails. -/
def verifyDTSOS (c : DTSOSLit) : Except String VerifiedDTSOS := do
  unless c.kind = "dt-sos-lyapunov" do
    throw s!"kind: expected \"dt-sos-lyapunov\", got \"{c.kind}\""
  let n := c.f.size
  if n = 0 then throw "f: at least one state is needed"
  let m₁ := c.z1.size
  let m₂ := c.z2.size
  let m₃ := c.z3.size
  checkMatrix "L1" c.L1 m₁ m₁
  checkVector "D1" c.D1 m₁
  checkMatrix "L2" c.L2 m₂ m₂
  checkVector "D2" c.D2 m₂
  checkMatrix "L3" c.L3 m₃ m₃
  checkVector "D3" c.D3 m₃
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.rho.den = 0 then throw "rho: zero denominator"
  if c.level.den = 0 then throw "level: zero denominator"
  let fs ← c.f.toList.mapM parsePoly
  let V ← parsePoly c.V
  let f : Fin n → MvPoly := fun j => fs.getD j.val []
  let mat {r : ℕ} (x : Array (Array RatLit)) : Matrix (Fin r) (Fin r) ℚ :=
    fun i j => entry x i j
  let vec {r : ℕ} (x : Array RatLit) : Fin r → ℚ := fun i => vecEntry x i
  let zs {r : ℕ} (x : Array (Array Nat)) : Fin r → List ℕ := fun i => (x.getD i #[]).toList
  let cert : DTSOSCert n m₁ m₂ m₃ :=
    { V := V, eps := c.epsilon.toRat, rho := c.rho.toRat, level := c.level.toRat,
      z₁ := zs c.z1, L₁ := mat c.L1, D₁ := vec c.D1, z₂ := zs c.z2, L₂ := mat c.L2,
      D₂ := vec c.D2, z₃ := zs c.z3, L₃ := mat c.L3, D₃ := vec c.D3 }
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.rho ∧ cert.rho ≤ 1) do
    throw s!"rho = {cert.rho} must be between 0 and 1"
  checkGram "1" "V − epsilon·|x|²" "V ≥ epsilon·|x|²" cert.lowerPoly cert.z₁ cert.L₁ cert.D₁
  checkGram "3" "the multiplier" "s ≥ 0" cert.mult cert.z₃ cert.L₃ cert.D₃
  let region := if m₃ = 0 then "for every x" else s!"wherever V ≤ level = {cert.level}"
  let lhs := if m₃ = 0 then "rho·V − V(f(x))" else "rho·V − V(f(x)) − s·(level − V)"
  checkGram "2" lhs
    s!"V(f(x)) ≤ rho·V(x) with rho = {cert.rho} {region}"
    (cert.stepPoly f) cert.z₂ cert.L₂ cert.D₂
  if h : cert.Valid f then pure ⟨n, m₁, m₂, m₃, f, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyDTSOS` it. -/
def verifyDTSOSJson (s : String) : Except String VerifiedDTSOS := do
  let j ← Json.parse s
  let c ← fromJson? (α := DTSOSLit) j
  verifyDTSOS c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsLyapunovSOSDiscrete

open Englib.Run Englib.Cert

/-- Checks `dt-sos-lyapunov` certificates. -/
def checkDtSosLyapunov : KindCheck := .custom fun kind contents report => do
  match verifyDTSOSJson contents with
  | .ok W =>
    let rho := toString W.cert.rho
    let eps := toString W.cert.eps
    let global : Bool := W.m₃ == 0
    let level := toString W.cert.level
    let base := if W.cert.rho < 1 then "exponentially-stable" else "bounded"
    let verdict := if global then base else base ++ "-in-region"
    let start := if global then "every motion" else
      s!"every motion that starts with V(x[0]) ≤ {level} stays there and"
    let fields : List (String × Json) := [("kind", kind), ("verdict", verdict),
      ("states", W.n), ("rho", rho), ("epsilon", eps),
      ("gramSizes", toJson [W.m₁, W.m₂, W.m₃])]
    report true (if global then fields else fields ++ [("level", toJson level)])
      (s!"  ({verdict}: {start} obeys V(x[k]) ≤ rho^k V(x[0]) and " ++
        s!"x_i[k]^2 ≤ rho^k V(x[0]) / epsilon, rho = {rho}, epsilon = {eps}; " ++
        s!"states = {W.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dt-sos-lyapunov", check := checkDtSosLyapunov,
    help :=
      "  kind = dt-sos-lyapunov: polynomial Lyapunov function for x[k+1] = f(x[k]),\n" ++
      "                          f polynomial: global, or inside V(x) <= level\n" }]

end Englib.Cert.Kinds.CoreDynamicsLyapunovSOSDiscrete
