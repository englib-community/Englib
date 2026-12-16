/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.FeedbackLinearization

/-!
# Feedback-linearization certificates (JSON)

A `feedback-linearization` certificate claims that the feedback `u = α(x) + β(x) v` makes the
polynomial system `ẋ = f(x) + g(x) u` exactly linear in the coordinates `z = T(x)`:
`ż = A z + B v` (`Englib.Control.FeedbackLinearization`). With an optional gain `K` and a
Lyapunov certificate of `A + B K` (the fields of `ctlti-lyapunov` without `kind` and `A`, which
the checker computes), it also claims that `z(t) = T(x(t))` decays
exponentially under `u = α(x) + β(x) K T(x)`.

```json
{ "kind": "feedback-linearization",
  "f": [ [ {"c": {...}, "e": [...]}, ... ], ... ],
  "g": [ [ [terms], ... ], ... ], "alpha": [ [terms], ... ], "beta": [ [ [terms], ... ], ... ],
  "T": [ [terms], ... ], "A": [[...]], "B": [[...]],
  "K": [[...]], "closedLoop": { "P": ..., "epsilon": ..., "alpha": ..., "L1": ..., ... } }
```

Polynomials are lists of terms as in `sos-lyapunov`; in `f`, `g`, `alpha`, `beta` and `T` only
the `n` state variables may appear. `K` and `closedLoop` are optional, together.

## Main definitions

* `Cert.FeedbackLinLit`, `Cert.VerifiedFeedbackLin`, `Cert.verifyFeedbackLin`,
  `Cert.verifyFeedbackLinJson`.

## Main statements

* `Cert.VerifiedFeedbackLin.hasDerivAt`: `d/dt T(x(t)) = A T(x(t)) + B v(t)` along every motion.
* `Cert.VerifiedFeedbackLin.decay`: with the closed loop, `V(z(t)) ≤ e^{−2α(t−s)} V(z(s))`.

## Tags

certificate, feedback linearization, nonlinear control, JSON
-/

@[expose] public section

open Englib.Run Matrix Englib.StateSpace Englib.MvPoly

namespace Englib.Cert

namespace FeedbackLin

/-- One term of a polynomial: the coefficient `c` times `x₀^e₀ x₁^e₁ ⋯` (the same shape as in
`sos-lyapunov`). -/
structure TermLit where
  /-- The coefficient. -/
  c : RatLit
  /-- The exponents, variable `0` first (missing ones are `0`). -/
  e : Array Nat
  deriving FromJson, ToJson, Repr

/-- The Lyapunov witness of `ż = (A + B K) z`: the fields of `ctlti-lyapunov` but `kind` and
`A`. -/
structure LyapunovLit where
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
  /-- Factor of `−(Aᵀ P + P A) − 2α P`, with `A + B K` for `A`. -/
  L2 : Array (Array RatLit)
  /-- Diagonal of that factorisation. -/
  D2 : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A monomial as text: `x0^2·x1`, or `1`. -/
def monoText (e : List ℕ) : String :=
  let parts := (e.zipIdx.filter (·.1 ≠ 0)).map fun (k, i) =>
    if k = 1 then s!"x{i}" else s!"x{i}^{k}"
  if parts.isEmpty then "1" else "·".intercalate parts

/-- Parse a polynomial. -/
def parsePoly (name : String) (a : Array TermLit) : Except String MvPoly := do
  for t in a do
    if t.c.den = 0 then throw s!"{name}: a coefficient has a zero denominator"
  pure (a.toList.map fun t => (t.c.toRat, t.e.toList))

end FeedbackLin

open FeedbackLin

/-- Raw (untrusted) feedback-linearization certificate. -/
structure FeedbackLinLit where
  /-- `"feedback-linearization"`. -/
  kind : String
  /-- The drift, one polynomial per state (`n`). -/
  f : Array (Array TermLit)
  /-- The input fields, `n × m` polynomials. -/
  g : Array (Array (Array TermLit))
  /-- The cancelling part of the feedback, `m` polynomials. -/
  alpha : Array (Array TermLit)
  /-- The scaling of the new input, `m × m` polynomials. -/
  beta : Array (Array (Array TermLit))
  /-- The new coordinates, `r` polynomials. -/
  T : Array (Array TermLit)
  /-- The linear dynamics claimed for `z`, `r × r`. -/
  A : Array (Array RatLit)
  /-- The input matrix claimed for `z`, `r × m`. -/
  B : Array (Array RatLit)
  /-- Optional gain on `z`: `v = K z`, `m × r`. -/
  K : Option (Array (Array RatLit)) := none
  /-- Optional Lyapunov certificate of `A + B K`. -/
  closedLoop : Option LyapunovLit := none
  deriving FromJson, ToJson, Repr

/-- A verified feedback-linearization certificate. -/
structure VerifiedFeedbackLin where
  /-- Number of states. -/
  n : ℕ
  /-- Number of commands. -/
  m : ℕ
  /-- Number of new coordinates. -/
  r : ℕ
  /-- System, feedback, coordinates and the claimed linear dynamics. -/
  c : LinearizingFeedback n m r
  /-- **Proof** of the identity. -/
  valid : c.Valid
  /-- Optional gain and Lyapunov certificate of `A + B K`, with its proof. -/
  closed : Option (Σ' (K : Matrix (Fin m) (Fin r) ℚ) (L : CTLyapunovCert (Fin r) ℚ),
    L.Valid (c.A + c.B * K))

/-- Along every motion under `u = α(x) + β(x) v(t)`, `d/dt T(x(t)) = A T(x(t)) + B v(t)`. -/
theorem VerifiedFeedbackLin.hasDerivAt (V : VerifiedFeedbackLin) {x : ℝ → Fin V.n → ℝ}
    {v : ℝ → Fin V.m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (fun i => ev (V.c.f i) (env (x t)) + ∑ j, ev (V.c.g i j) (env (x t)) *
      (ev (V.c.α j) (env (x t)) + ∑ k, ev (V.c.β j k) (env (x t)) * v t k)) t) :
    HasDerivAt (fun s l => ev (V.c.T l) (env (x s)))
      ((V.c.A.map (↑)) *ᵥ (fun l => ev (V.c.T l) (env (x t))) + (V.c.B.map (↑)) *ᵥ v t) t :=
  V.valid.hasDerivAt hx

/-- With the closed loop `v = K T(x)` and its Lyapunov certificate, `z(t) = T(x(t))` decays:
`V(z(t)) ≤ e^{−2α(t−s)} V(z(s))`. -/
theorem VerifiedFeedbackLin.decay (V : VerifiedFeedbackLin) {K : Matrix (Fin V.m) (Fin V.r) ℚ}
    {L : CTLyapunovCert (Fin V.r) ℚ} (hL : L.Valid (V.c.A + V.c.B * K)) {x : ℝ → Fin V.n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun i => ev (V.c.f i) (env (x t)) + ∑ j, ev (V.c.g i j) (env (x t)) *
      (ev (V.c.α j) (env (x t)) + ∑ k, ev (V.c.β j k) (env (x t)) *
        ((K.map (↑)) *ᵥ (fun l => ev (V.c.T l) (env (x t)))) k)) t)
    {s t : ℝ} (hst : s ≤ t) :
    quadForm (L.P.map (↑)) (fun l => ev (V.c.T l) (env (x t))) ≤
      Real.exp (-(2 * (L.alpha : ℝ)) * (t - s)) *
        quadForm (L.P.map (↑)) (fun l => ev (V.c.T l) (env (x s))) :=
  V.valid.decay hL hx hst

section Parse

/-- Parse `k` polynomials. -/
def parsePolys (name : String) (a : Array (Array TermLit)) (k : ℕ) :
    Except String (Fin k → MvPoly) := do
  unless a.size = k do throw s!"{name}: expected {k} polynomials, got {a.size}"
  let ps ← (a.toList.zip (List.range a.size)).mapM fun (p, i) => parsePoly s!"{name}[{i}]" p
  pure fun i => ps.getD i.val []

/-- Parse `k × l` polynomials. -/
def parsePolys2 (name : String) (a : Array (Array (Array TermLit))) (k l : ℕ) :
    Except String (Fin k → Fin l → MvPoly) := do
  unless a.size = k do throw s!"{name}: expected {k} rows of polynomials, got {a.size}"
  let rows ← (a.toList.zip (List.range a.size)).mapM fun (row, i) =>
    parsePolys s!"{name}[{i}]" row l
  pure fun i j => (rows.getD i.val fun _ => []) j

/-- Refuse a polynomial that uses a variable beyond the `n` states. -/
def checkStateVars (name : String) (p : MvPoly) (n : ℕ) : Except String Unit :=
  unless maxLen p ≤ n do
    throw s!"{name} uses x{maxLen p - 1}, but only the {n} state variables x0 … x{n - 1} may \
      appear in it"

/-- Validate a raw feedback-linearization certificate. -/
def verifyFeedbackLin (c : FeedbackLinLit) : Except String VerifiedFeedbackLin := do
  unless c.kind = "feedback-linearization" do
    throw s!"kind: expected \"feedback-linearization\", got \"{c.kind}\""
  let n := c.f.size
  let m := c.alpha.size
  let r := c.T.size
  let f ← parsePolys "f" c.f n
  let g ← parsePolys2 "g" c.g n m
  let α ← parsePolys "alpha" c.alpha m
  let β ← parsePolys2 "beta" c.beta m m
  let T ← parsePolys "T" c.T r
  checkMatrix "A" c.A r r
  checkMatrix "B" c.B r m
  for i in List.finRange n do
    checkStateVars s!"f[{i}]" (f i) n
    for j in List.finRange m do checkStateVars s!"g[{i}][{j}]" (g i j) n
  for j in List.finRange m do
    checkStateVars s!"alpha[{j}]" (α j) n
    for k in List.finRange m do checkStateVars s!"beta[{j}][{k}]" (β j k) n
  for l in List.finRange r do checkStateVars s!"T[{l}]" (T l) n
  let mat {a b : ℕ} (x : Array (Array RatLit)) : Matrix (Fin a) (Fin b) ℚ :=
    fun i j => entry x i j
  let lf : LinearizingFeedback n m r := ⟨f, g, α, β, T, mat c.A, mat c.B⟩
  for l in List.finRange r do
    let lhs := lie (lf.T l) lf.field
    unless eqv lhs (lf.target l) do
      let rhs := lf.target l
      let why := match (keys lhs ++ keys rhs).find? (fun e => coeff lhs e != coeff rhs e) with
        | some e =>
          let a := coeff lhs e
          let b := coeff rhs e
          s!": the coefficient of {monoText e} is {exactText a} in \
            ∇T{l}·(f + g u) but {exactText b} in (A z + B v){l}"
        | none => ""
      throw s!"coordinate z{l} = T{l}(x) does not move linearly: d/dt T{l}(x) ≠ \
        (A z + B v){l}{why} (the variables x{n} … stand for the new inputs v0 …)"
  let closed ← match c.K, c.closedLoop with
    | none, none => pure none
    | some _, none => throw "K is given without closedLoop (a Lyapunov certificate of A + B K)"
    | none, some _ => throw "closedLoop is given without the gain K"
    | some k, some lc => do
      checkMatrix "K" k m r
      let K : Matrix (Fin m) (Fin r) ℚ := mat k
      checkMatrix "closedLoop.P" lc.P r r
      checkMatrix "closedLoop.L1" lc.L1 r r
      checkMatrix "closedLoop.L2" lc.L2 r r
      checkVector "closedLoop.D1" lc.D1 r
      checkVector "closedLoop.D2" lc.D2 r
      if lc.epsilon.den = 0 then throw "closedLoop.epsilon: zero denominator"
      if lc.alpha.den = 0 then throw "closedLoop.alpha: zero denominator"
      let L : CTLyapunovCert (Fin r) ℚ :=
        { P := mat lc.P, eps := lc.epsilon.toRat, alpha := lc.alpha.toRat,
          L₁ := mat lc.L1, D₁ := fun i => vecEntry lc.D1 i, L₂ := mat lc.L2,
          D₂ := fun i => vecEntry lc.D2 i }
      let Acl := lf.A + lf.B * K
      unless decide (0 < L.eps) do throw "closedLoop.epsilon must be > 0"
      unless decide (0 < L.alpha) do throw "closedLoop.alpha must be > 0"
      if let some i := (List.finRange r).find? (fun i => decide (L.D₁ i < 0)) then
        throw s!"closedLoop.D1[{i}] is negative"
      if let some i := (List.finRange r).find? (fun i => decide (L.D₂ i < 0)) then
        throw s!"closedLoop.D2[{i}] is negative"
      unless decide (L.P - L.eps • 1 = L.L₁ * Matrix.diagonal L.D₁ * L.L₁ᵀ) do
        throw "closedLoop: P - epsilon·I ≠ L1·diag(D1)·L1ᵀ, so P is not shown positive"
      unless decide (-(Aclᵀ * L.P + L.P * Acl) - (2 * L.alpha) • L.P =
          L.L₂ * Matrix.diagonal L.D₂ * L.L₂ᵀ) do
        throw "closedLoop: with this gain K, -((A + B K)ᵀ·P + P·(A + B K)) - 2·alpha·P ≠ \
          L2·diag(D2)·L2ᵀ: the Lyapunov certificate is not one of the loop A + B K"
      if h : L.Valid Acl then pure (some ⟨K, L, h⟩)
      else throw "closedLoop: certificate invalid (internal)"
  if h : lf.Valid then pure ⟨n, m, r, lf, h, closed⟩
  else throw "certificate invalid (internal)"

/-- Parse a JSON string and `verifyFeedbackLin` it. -/
def verifyFeedbackLinJson (s : String) : Except String VerifiedFeedbackLin := do
  verifyFeedbackLin (← fromJson? (α := FeedbackLinLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlFeedbackLinearization

open Englib.Run Englib.Cert

/-- Checks `feedback-linearization` certificates. -/
def checkFeedbackLinearization : KindCheck := .simple fun contents => do
  let V ← verifyFeedbackLinJson contents
  pure ((if V.closed.isSome then "linearized-and-decaying" else "linearized"),
    s!"  (in the coordinates z = T(x), {V.r} of them, the feedback makes the {V.n}-state \
      system exactly linear, z' = A z + B v, for every motion{if V.closed.isSome then
        "; with v = K z the coordinates decay exponentially (Lyapunov certificate of \
          A + B K)" else ""}; ",
    ["the polynomial model f, g is the real system (a non-polynomial term, such as a sine, \
        replaced by a polynomial leaves an error to bound)",
      "the commands the feedback asks for stay within the actuator's limits",
      "that T(x) determines x, if a bound on x is wanted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "feedback-linearization", check := checkFeedbackLinearization,
    help :=
      "  kind = feedback-linearization: the feedback u = alpha(x) + beta(x) v makes the\n" ++
      "                          polynomial system exactly linear in z = T(x): z' = A z + B v\n" }]

end Englib.Cert.Kinds.ControlFeedbackLinearization
