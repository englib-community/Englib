/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Lyapunov.SOS
public import Englib.Core.Dynamics.Barrier.Defs

/-!
# Certificates: sets that are never reached (`barrier`)

Parses an untrusted JSON certificate for a polynomial system `ẋ = f(x)` (`discrete`:
`x[k+1] = f(x[k])`), sets of states it may start in and sets it must never enter, each given by
polynomials `g(x) ≥ 0`, and a polynomial barrier `B` with its sums of squares
(`Englib.Core.Dynamics.Barrier`), and checks it exactly. A verified certificate comes with a
**proof** that no motion from an initial set ever enters an unsafe set.

## Main definitions

* `Cert.BarrierLit`: the raw, untrusted schema.
* `Cert.VerifiedBarrier`: the parsed system and certificate with a **proof** that its conditions
  hold.
* `Cert.verifyBarrier`, `Cert.verifyBarrierJson`.

## Main statements

* `Cert.VerifiedBarrier.safe`, `Cert.VerifiedBarrier.safe_step` (in `Barrier/Meaning`).

## Tags

certificate, barrier certificate, reachability, safety, sum of squares
-/

@[expose] public section

open Englib.Run Englib.MvPoly Englib.Barrier

namespace Englib.Cert

/-- A sum of squares `zᵀ L diag(D) Lᵀ z`. -/
structure BarrierFormLit where
  /-- The monomials (exponent lists). -/
  z : Array (Array Nat)
  /-- The factor `L`. -/
  L : Array (Array RatLit)
  /-- The diagonal `D`, no entry negative. -/
  D : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A set `{x | g(x) ≥ 0}` with its multipliers. -/
structure BarrierRegionLit where
  /-- The polynomials `g`. -/
  g : Array (Array PolyTermLit)
  /-- One multiplier per polynomial. -/
  multipliers : Array BarrierFormLit
  /-- The sum of squares that is left. -/
  gram : BarrierFormLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) barrier certificate. -/
structure BarrierLit where
  /-- Must be `"barrier"`. -/
  kind : String
  /-- The system: `ẋⱼ = f[j](x)`, or `x[k+1]ⱼ = f[j](x[k])` with `discrete`. -/
  f : Array (Array PolyTermLit)
  /-- Discrete time (false if left out). -/
  discrete : Option Bool := none
  /-- The barrier function. -/
  B : Array PolyTermLit
  /-- The rate `λ` (0 or more in discrete time). -/
  lambda : RatLit
  /-- The margin `ε > 0` with `B ≥ ε` on the unsafe sets. -/
  epsilon : RatLit
  /-- The sets the motion may start in. -/
  initial : Array BarrierRegionLit
  /-- The sets it must never enter. -/
  unsafeSets : Array BarrierRegionLit
  /-- The sum of squares equal to `λ B − dB/dt`, or `λ B(x) − B(f(x))`. -/
  decrease : BarrierFormLit
  deriving FromJson, ToJson, Repr

/-- A verified barrier certificate. -/
structure VerifiedBarrier where
  /-- Number of states. -/
  n : Nat
  /-- Discrete time. -/
  discrete : Bool
  /-- The system. -/
  f : Fin n → MvPoly
  /-- The witness. -/
  cert : Barrier.Cert
  /-- **Proof** that its conditions hold. -/
  valid : cert.ok discrete f = true

section Parse

/-- A Gram form of a barrier certificate, its sizes and signs checked. -/
def parseBarrierForm (name : String) (s : BarrierFormLit) : Except String Barrier.Form := do
  let m := s.z.size
  checkMatrix s!"{name}.L" s.L m m
  checkVector s!"{name}.D" s.D m
  let form : Barrier.Form :=
    { m := m, z := fun i => (s.z.getD i #[]).toList, L := fun i j => entry s.L i j,
      D := fun i => vecEntry s.D i }
  if let some i := (List.finRange m).find? (fun i => decide (form.D i < 0)) then
    throw s!"{name}.D[{i}] = {form.D i} is negative: not shown to be a sum of squares"
  pure form

/-- A set of a barrier certificate. -/
def parseBarrierRegion (name : String) (r : BarrierRegionLit) : Except String Barrier.Region := do
  unless r.multipliers.size = r.g.size do
    throw s!"{name}: {r.g.size} polynomials g and {r.multipliers.size} multipliers"
  let g ← r.g.toList.mapM parsePoly
  let s ← r.multipliers.toList.zipIdx.mapM fun (s, i) =>
    parseBarrierForm s!"{name}.multipliers[{i}]" s
  let gram ← parseBarrierForm s!"{name}.gram" r.gram
  pure { parts := g.zip s, gram := gram }

/-- Refuses, naming the first monomial that differs, unless `p` is the sum of squares. -/
def checkBarrierForm (lhs what : String) (p : MvPoly) (s : Barrier.Form) :
    Except String Unit := do
  if let some (e, a, b) := polyMismatch p s.poly then
    throw s!"{lhs}: the coefficient of {monoText e} is {a} on the left and {b} in the sum of \
      squares ({what} is not proved)"

/-- Validate a raw barrier certificate, naming the first condition that fails. -/
def verifyBarrier (c : BarrierLit) : Except String VerifiedBarrier := do
  unless c.kind = "barrier" do throw s!"kind: expected \"barrier\", got \"{c.kind}\""
  let n := c.f.size
  if n = 0 then throw "f: at least one state is needed"
  if c.initial.isEmpty then throw "initial: at least one set is needed"
  if c.unsafeSets.isEmpty then throw "unsafeSets: at least one set is needed"
  if c.lambda.den = 0 then throw "lambda: zero denominator"
  if c.epsilon.den = 0 then throw "epsilon: zero denominator"
  let fs ← c.f.toList.mapM parsePoly
  let f : Fin n → MvPoly := fun j => fs.getD j.val []
  let discrete := c.discrete.getD false
  let B ← parsePoly c.B
  let initial ← c.initial.toList.zipIdx.mapM fun (r, i) => parseBarrierRegion s!"initial[{i}]" r
  let unsafeSets ← c.unsafeSets.toList.zipIdx.mapM fun (r, i) =>
    parseBarrierRegion s!"unsafeSets[{i}]" r
  let decrease ← parseBarrierForm "decrease" c.decrease
  let cert : Barrier.Cert :=
    { B, lambda := c.lambda.toRat, eps := c.epsilon.toRat, initial, unsafeSets, decrease }
  unless decide (0 < cert.eps) do throw "epsilon must be > 0"
  if discrete && decide (cert.lambda < 0) then throw "lambda must be ≥ 0 in discrete time"
  for (R, i) in initial.zipIdx do
    checkBarrierForm s!"initial[{i}]: −B − Σ s·g" "B ≤ 0 on this set" (cert.initialPoly R) R.gram
  for (R, i) in unsafeSets.zipIdx do
    checkBarrierForm s!"unsafeSets[{i}]: B − epsilon − Σ s·g" "B ≥ epsilon on this set"
      (cert.unsafePoly R) R.gram
  checkBarrierForm (if discrete then "lambda·B(x) − B(f(x))" else "lambda·B − ∇B·f")
    "that B stays at most 0" (cert.decreasePoly discrete f) decrease
  if h : cert.ok discrete f = true then pure ⟨n, discrete, f, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyBarrier` it. -/
def verifyBarrierJson (s : String) : Except String VerifiedBarrier := do
  let j ← Json.parse s
  let c ← fromJson? (α := BarrierLit) j
  verifyBarrier c

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreDynamicsBarrier

open Englib.Run Englib.Cert

/-- Checks `barrier` certificates. -/
def checkBarrier : KindCheck := .custom fun kind contents report => do
  match verifyBarrierJson contents with
  | .ok W =>
    report true [("kind", kind), ("verdict", "never-reached"), ("states", W.n),
      ("discrete", W.discrete), ("lambda", toString W.cert.lambda),
      ("initialSets", W.cert.initial.length), ("unsafeSets", W.cert.unsafeSets.length)]
      (s!"  (never-reached: no motion that starts in one of the {W.cert.initial.length} " ++
        s!"initial sets enters one of the {W.cert.unsafeSets.length} unsafe sets, " ++
        (if W.discrete then "at any step" else "at any time") ++ s!"; states = {W.n}, " ++
        "for the polynomial system as written)")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "barrier", check := checkBarrier,
    help :=
      "  kind = barrier: a polynomial system starting in given sets never enters unsafe\n" ++
      "                          sets (barrier function, sums of squares)\n" }]

end Englib.Cert.Kinds.CoreDynamicsBarrier
