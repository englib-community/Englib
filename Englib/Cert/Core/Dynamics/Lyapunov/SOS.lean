/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Dynamics.Lyapunov.SOS

/-!
# Certificates: polynomial Lyapunov functions by sums of squares (`sos-lyapunov`, `sos-region`)

Parses an untrusted JSON certificate for a polynomial system `ẋ = f(x)` and a polynomial
Lyapunov function `V` with two Gram forms (`Englib.Core.Dynamics.Lyapunov.SOS`), and checks
it exactly. A verified certificate comes with a **proof** that every motion obeys
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε`, and goes to `0` when `α > 0`. A `sos-region` certificate adds
a level `c` and a multiplier: the same holds for the motions that start with `V(x(0)) < c`
(a **region of attraction**).

## Main definitions

* `Cert.PolyTermLit`, `Cert.SOSLyapunovLit`: the raw, untrusted schema.
* `Cert.VerifiedSOSLyapunov`: the parsed system and certificate with a **proof** of validity.
* `Cert.verifySOSLyapunov`, `Cert.verifySOSLyapunovJson`.
* `Cert.SOSRegionLit`, `Cert.VerifiedSOSRegion`, `Cert.verifySOSRegion`,
  `Cert.verifySOSRegionJson`: the region-of-attraction version.
* `Cert.checkGram`: the shared diagnostics of a Gram form.
* `Cert.monoText`, `Cert.polyMismatch`: the first monomial where two polynomials differ,
  for refusals.

## Main statements

* `Cert.VerifiedSOSLyapunov.sq_le`, `Cert.VerifiedSOSLyapunov.tendsto_zero`.
* `Cert.VerifiedSOSRegion.sq_le`, `Cert.VerifiedSOSRegion.tendsto_zero`.

## Tags

certificate, sum of squares, polynomial Lyapunov function, nonlinear system,
region of attraction
-/

@[expose] public section

open Englib.Run Matrix Englib.MvPoly

namespace Englib.Cert

/-- One term of a polynomial: the coefficient `c` times `x₀^e₀ x₁^e₁ ⋯`. -/
structure PolyTermLit where
  /-- The coefficient. -/
  c : RatLit
  /-- The exponents, variable `0` first (missing ones are `0`). -/
  e : Array Nat
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) SOS Lyapunov certificate. -/
structure SOSLyapunovLit where
  /-- Must be `"sos-lyapunov"`. -/
  kind : String
  /-- The vector field: `ẋⱼ = f[j](x)`, one polynomial per state. -/
  f : Array (Array PolyTermLit)
  /-- The Lyapunov function. -/
  V : Array PolyTermLit
  /-- `ε > 0` with `V(x) ≥ ε |x|²`. -/
  epsilon : RatLit
  /-- `α ≥ 0` with `V̇ ≤ −2α V`. -/
  alpha : RatLit
  /-- Monomials (exponent lists) of the first Gram form. -/
  z1 : Array (Array Nat)
  /-- Factor of `Q1`. -/
  L1 : Array (Array RatLit)
  /-- Diagonal of `Q1 = L1·diag(D1)·L1ᵀ`. -/
  D1 : Array RatLit
  /-- Monomials of the second Gram form. -/
  z2 : Array (Array Nat)
  /-- Factor of `Q2`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of `Q2 = L2·diag(D2)·L2ᵀ`. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified SOS Lyapunov certificate. -/
structure VerifiedSOSLyapunov where
  /-- Number of states. -/
  n : ℕ
  /-- Size of the first Gram basis. -/
  m₁ : ℕ
  /-- Size of the second Gram basis. -/
  m₂ : ℕ
  /-- The vector field. -/
  f : Fin n → MvPoly
  /-- The witness. -/
  cert : SOSLyapunovCert n m₁ m₂
  /-- **Proof** of validity. -/
  valid : cert.Valid f

/-- Every motion `ẋ(t) = f(x(t))` (defined for every `t`) obeys
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. -/
theorem VerifiedSOSLyapunov.sq_le (W : VerifiedSOSLyapunov) {x : ℝ → Fin W.n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin W.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * W.cert.alpha) * t) * ev W.cert.V (env (x 0)) / W.cert.eps :=
  W.valid.sq_le hx ht i

/-- When `α > 0`, every such motion goes to `0`. -/
theorem VerifiedSOSLyapunov.tendsto_zero (W : VerifiedSOSLyapunov) (ha : 0 < W.cert.alpha)
    {x : ℝ → Fin W.n → ℝ} (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t)
    (i : Fin W.n) : Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  W.valid.tendsto_zero ha hx i

/-- Raw (untrusted) region-of-attraction certificate: the `sos-lyapunov` fields plus the level
`c` and the multiplier `s = z3ᵀ·Q3·z3`. -/
structure SOSRegionLit where
  /-- Must be `"sos-region"`. -/
  kind : String
  /-- The vector field: `ẋⱼ = f[j](x)`, one polynomial per state. -/
  f : Array (Array PolyTermLit)
  /-- The Lyapunov function. -/
  V : Array PolyTermLit
  /-- `ε > 0` with `V(x) ≥ ε |x|²`. -/
  epsilon : RatLit
  /-- `α ≥ 0` with `V̇ ≤ −2α V` where `V ≤ c`. -/
  alpha : RatLit
  /-- The level `c`: the region is `V(x) < c`. -/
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
  /-- Monomials of the multiplier. -/
  z3 : Array (Array Nat)
  /-- Factor of `Q3`. -/
  L3 : Array (Array RatLit)
  /-- Diagonal of `Q3`. -/
  D3 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified region-of-attraction certificate. -/
structure VerifiedSOSRegion where
  /-- Number of states. -/
  n : ℕ
  /-- Size of the first Gram basis. -/
  m₁ : ℕ
  /-- Size of the second Gram basis. -/
  m₂ : ℕ
  /-- Size of the multiplier's basis. -/
  m₃ : ℕ
  /-- The vector field. -/
  f : Fin n → MvPoly
  /-- The witness. -/
  cert : SOSRegionCert n m₁ m₂ m₃
  /-- **Proof** of validity. -/
  valid : cert.Valid f

/-- Every motion `ẋ(t) = f(x(t))` (defined for every `t`) that starts with `V(x(0)) < c`
obeys `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. Nothing is claimed for other starts. -/
theorem VerifiedSOSRegion.sq_le (W : VerifiedSOSRegion) {x : ℝ → Fin W.n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t)
    (h0 : ev W.cert.V (env (x 0)) < W.cert.level) {t : ℝ} (ht : 0 ≤ t) (i : Fin W.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * W.cert.alpha) * t) * ev W.cert.V (env (x 0)) / W.cert.eps :=
  W.valid.sq_le hx h0 ht i

/-- When `α > 0`, every such motion goes to `0`. -/
theorem VerifiedSOSRegion.tendsto_zero (W : VerifiedSOSRegion) (ha : 0 < W.cert.alpha)
    {x : ℝ → Fin W.n → ℝ} (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t)
    (h0 : ev W.cert.V (env (x 0)) < W.cert.level) (i : Fin W.n) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  W.valid.tendsto_zero ha hx h0 i

section Parse

/-- A monomial as text: `x0^2·x1`, or `1`. -/
def monoText (e : List ℕ) : String :=
  let parts := (e.zipIdx.filter (·.1 ≠ 0)).map fun (k, i) =>
    if k = 1 then s!"x{i}" else s!"x{i}^{k}"
  if parts.isEmpty then "1" else "·".intercalate parts

/-- The first monomial whose coefficients differ in `p` and `q`, with both coefficients. -/
def polyMismatch (p q : MvPoly) : Option (List ℕ × ℚ × ℚ) :=
  ((keys p ++ keys q).find? fun e => coeff p e != coeff q e).map
    fun e => (e, coeff p e, coeff q e)

/-- Parse a polynomial. -/
def parsePoly (a : Array PolyTermLit) : Except String MvPoly := do
  for t in a do
    if t.c.den = 0 then throw "a polynomial coefficient has a zero denominator"
  pure (a.toList.map fun t => (t.c.toRat, t.e.toList))

/-- The shared diagnostics of a Gram form `name`: no negative entry of `D`, and `p` equal to
`zᵀ·L·diag(D)·Lᵀ·z` coefficient by coefficient; `what` says what a mismatch means. -/
def checkGram {m : ℕ} (name lhs what : String) (p : MvPoly) (z : Fin m → List ℕ)
    (L : Matrix (Fin m) (Fin m) ℚ) (D : Fin m → ℚ) : Except String Unit := do
  if let some i := (List.finRange m).find? (fun i => decide (D i < 0)) then
    throw s!"D{name}[{i}] = {D i} is negative: Gram matrix Q{name} is not shown positive \
      semidefinite, so {what} is not proved"
  if let some (e, a, b) := polyMismatch p (gram z (L * diagonal D * Lᵀ)) then
    throw s!"{lhs} ≠ z{name}ᵀ·Q{name}·z{name}: the coefficient of {monoText e} is {a} on the \
      left and {b} on the right ({what} is not proved)"

/-- Validate a raw SOS Lyapunov certificate, naming the first condition that fails. -/
def verifySOSLyapunov (c : SOSLyapunovLit) : Except String VerifiedSOSLyapunov := do
  unless c.kind = "sos-lyapunov" do
    throw s!"kind: expected \"sos-lyapunov\", got \"{c.kind}\""
  let n := c.f.size
  if n = 0 then throw "f: at least one state is needed"
  let m₁ := c.z1.size
  let m₂ := c.z2.size
  checkMatrix "L1" c.L1 m₁ m₁
  checkVector "D1" c.D1 m₁
  checkMatrix "L2" c.L2 m₂ m₂
  checkVector "D2" c.D2 m₂
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  let fs ← c.f.toList.mapM parsePoly
  let V ← parsePoly c.V
  let f : Fin n → MvPoly := fun j => fs.getD j.val []
  let mat {r : ℕ} (x : Array (Array RatLit)) : Matrix (Fin r) (Fin r) ℚ :=
    fun i j => entry x i j
  let vec {r : ℕ} (x : Array RatLit) : Fin r → ℚ := fun i => vecEntry x i
  let zs {r : ℕ} (x : Array (Array Nat)) : Fin r → List ℕ := fun i => (x.getD i #[]).toList
  let cert : SOSLyapunovCert n m₁ m₂ :=
    { V := V, eps := c.epsilon.toRat, alpha := c.alpha.toRat, z₁ := zs c.z1, L₁ := mat c.L1,
      D₁ := vec c.D1, z₂ := zs c.z2, L₂ := mat c.L2, D₂ := vec c.D2 }
  -- specific diagnostics first
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.alpha) do throw s!"alpha = {cert.alpha} must be ≥ 0"
  if let some i := (List.finRange m₁).find? (fun i => decide (cert.D₁ i < 0)) then
    throw s!"D1[{i}] = {cert.D₁ i} is negative: the first Gram matrix is not shown positive \
      semidefinite, so V ≥ epsilon·|x|² is not proved"
  if let some i := (List.finRange m₂).find? (fun i => decide (cert.D₂ i < 0)) then
    throw s!"D2[{i}] = {cert.D₂ i} is negative: the second Gram matrix is not shown positive \
      semidefinite, so the decay of V is not proved"
  let G₁ := gram cert.z₁ (cert.L₁ * diagonal cert.D₁ * cert.L₁ᵀ)
  if let some (e, a, b) := polyMismatch cert.lowerPoly G₁ then
    throw s!"V − epsilon·|x|² ≠ z1ᵀ·Q1·z1: the coefficient of {monoText e} is {a} on the \
      left and {b} on the right (V, epsilon or the first Gram form is wrong)"
  let G₂ := gram cert.z₂ (cert.L₂ * diagonal cert.D₂ * cert.L₂ᵀ)
  if let some (e, a, b) := polyMismatch (cert.decayPoly f) G₂ then
    throw s!"−∇V·f − 2·alpha·V ≠ z2ᵀ·Q2·z2: the coefficient of {monoText e} is {a} on the \
      left and {b} on the right (V does not decay at rate 2·alpha = {2 * cert.alpha} along \
      this f, or the second Gram form is wrong)"
  if h : cert.Valid f then pure ⟨n, m₁, m₂, f, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifySOSLyapunov` it. -/
def verifySOSLyapunovJson (s : String) : Except String VerifiedSOSLyapunov := do
  let j ← Json.parse s
  let c ← fromJson? (α := SOSLyapunovLit) j
  verifySOSLyapunov c

/-- Validate a raw region-of-attraction certificate, naming the first condition that fails. -/
def verifySOSRegion (c : SOSRegionLit) : Except String VerifiedSOSRegion := do
  unless c.kind = "sos-region" do
    throw s!"kind: expected \"sos-region\", got \"{c.kind}\""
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
  if c.alpha.den = 0 then throw "alpha: zero denominator"
  if c.level.den = 0 then throw "level: zero denominator"
  let fs ← c.f.toList.mapM parsePoly
  let V ← parsePoly c.V
  let f : Fin n → MvPoly := fun j => fs.getD j.val []
  let mat {r : ℕ} (x : Array (Array RatLit)) : Matrix (Fin r) (Fin r) ℚ :=
    fun i j => entry x i j
  let vec {r : ℕ} (x : Array RatLit) : Fin r → ℚ := fun i => vecEntry x i
  let zs {r : ℕ} (x : Array (Array Nat)) : Fin r → List ℕ := fun i => (x.getD i #[]).toList
  let cert : SOSRegionCert n m₁ m₂ m₃ :=
    { V := V, eps := c.epsilon.toRat, alpha := c.alpha.toRat, level := c.level.toRat,
      z₁ := zs c.z1, L₁ := mat c.L1, D₁ := vec c.D1, z₂ := zs c.z2, L₂ := mat c.L2,
      D₂ := vec c.D2, z₃ := zs c.z3, L₃ := mat c.L3, D₃ := vec c.D3 }
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  unless decide (0 ≤ cert.alpha) do throw s!"alpha = {cert.alpha} must be ≥ 0"
  checkGram "1" "V − epsilon·|x|²" "V ≥ epsilon·|x|²" cert.lowerPoly cert.z₁ cert.L₁ cert.D₁
  checkGram "3" "the multiplier" "s ≥ 0" cert.mult cert.z₃ cert.L₃ cert.D₃
  checkGram "2" "−∇V·f − 2·alpha·V − s·(level − V)"
    s!"the decay of V at rate 2·alpha = {2 * cert.alpha} wherever V ≤ level = {cert.level}"
    (cert.regionPoly f) cert.z₂ cert.L₂ cert.D₂
  if h : cert.Valid f then pure ⟨n, m₁, m₂, m₃, f, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifySOSRegion` it. -/
def verifySOSRegionJson (s : String) : Except String VerifiedSOSRegion := do
  let j ← Json.parse s
  let c ← fromJson? (α := SOSRegionLit) j
  verifySOSRegion c

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsLyapunovSOS

open Englib.Run Englib.Cert

/-- Checks `sos-lyapunov` certificates. -/
def checkSosLyapunov : KindCheck := .custom fun kind contents report => do
  match verifySOSLyapunovJson contents with
  | .ok W =>
    let alpha := toString W.cert.alpha
    let eps := toString W.cert.eps
    let verdict := if W.cert.alpha > 0 then "exponentially-stable" else "bounded"
    report true [("kind", kind), ("verdict", verdict), ("states", W.n), ("alpha", alpha),
      ("epsilon", eps), ("gramSizes", toJson [W.m₁, W.m₂])]
      (s!"  ({verdict}: V(x(t)) ≤ exp(-2 alpha t) V(x(0)) and each state " ++
        s!"x_i(t)^2 ≤ exp(-2 alpha t) V(x(0)) / epsilon, alpha = {alpha}, " ++
        s!"epsilon = {eps}; polynomial V with {W.cert.V.length} terms; " ++
        s!"states = {W.n})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- Checks `sos-region` certificates. -/
def checkSosRegion : KindCheck := .custom fun kind contents report => do
  match verifySOSRegionJson contents with
  | .ok W =>
    let alpha := toString W.cert.alpha
    let eps := toString W.cert.eps
    let level := toString W.cert.level
    let verdict := if W.cert.alpha > 0 then "exponentially-stable-in-region"
      else "bounded-in-region"
    report true [("kind", kind), ("verdict", verdict), ("states", W.n), ("alpha", alpha),
      ("epsilon", eps), ("level", level), ("gramSizes", toJson [W.m₁, W.m₂, W.m₃])]
      (s!"  ({verdict}: every motion that starts with V(x(0)) < {level} stays there, " ++
        s!"V(x(t)) ≤ exp(-2 alpha t) V(x(0)) and x_i(t)^2 ≤ exp(-2 alpha t) V(x(0)) / " ++
        s!"epsilon, alpha = {alpha}, epsilon = {eps}; states = {W.n}; nothing is claimed " ++
        "outside the region)")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sos-lyapunov", check := checkSosLyapunov,
    help :=
      "  kind = sos-lyapunov: polynomial Lyapunov function for dx/dt = f(x), f polynomial\n" ++
      "                          (sums of squares): every state bounded, or decaying\n" },
  { kind := "sos-region", check := checkSosRegion,
    help :=
      "  kind = sos-region: polynomial Lyapunov function for dx/dt = f(x) inside a region\n" ++
      "                          V(x) < level (region of attraction)\n" }]

end Englib.Cert.Kinds.CoreDynamicsLyapunovSOS
