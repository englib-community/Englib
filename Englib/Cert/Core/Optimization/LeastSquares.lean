/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Core.Linear.SparseSystemRead
public import Englib.Core.Optimization.LeastSquares.Defs

/-!
# Least-squares adjustment certificates (JSON)

A `least-squares` certificate: redundant measures of linear expressions of the `unknowns`, each
with a whole `weight` (its variance is `unit / weight`), the adjusted values `x` with their
`tolerance`, and optionally the `variances` of derived quantities and a `fit` limit on the
residuals, in standard deviations. `factor` and `mu` show how stiff the normal equations are.

```json
{ "kind": "least-squares", "unknowns": ["length"],
  "rows": [ { "name": "first", "terms": [[0, 1]], "value": 1000, "weight": 1 },
            { "name": "second", "terms": [[0, 1]], "value": 1002, "weight": 1 } ],
  "unit": 1, "x": [1001], "mu": "3/2", "factor": { "cols": [[]] }, "tolerance": 0,
  "variances": [ { "of": [[0, 1]], "z": { "den": 2, "num": [1] }, "atMost": "1/2" } ],
  "fit": 2 }
```

## Main definitions

* `Cert.LeastSquaresLit`, `Cert.VerifiedLeastSquares`, `Cert.verifyLeastSquaresJson`.

## Main statements

In `Englib.Cert.Core.Optimization.LeastSquares.Meaning`:

* `Cert.VerifiedLeastSquares.sound`: **the exact minimiser exists and is within the tolerance of
  `x`, its derived quantities have at most the variances claimed, and its residuals are within
  the fit limit**.

## Implementation notes

The normal equations are formed measure by measure, and their stiffness is shown once by the
sparse positivity check; each vector then costs one residual.

## Tags

certificate, JSON, least squares, adjustment, survey, uncertainty
-/

@[expose] public section

open Englib.Run Englib.SparseSolve Englib.LeastSquares

namespace Englib.Cert

/-- One measure of the certificate. -/
structure LeastSquaresRowLit where
  /-- The name of the measure, used in messages. -/
  name : String
  /-- The expression, as `[unknown, whole coefficient]`. -/
  terms : Array (Nat × Int)
  /-- The value read. -/
  value : RatLit
  /-- The weight, a whole number above 0. -/
  weight : Nat
  deriving FromJson, ToJson, Repr

/-- The variance claimed for one derived quantity. -/
structure LeastSquaresVarianceLit where
  /-- The quantity, as `[unknown, coefficient]`. -/
  of : Array (Nat × RatLit)
  /-- An answer of `N z = c`, `c` being the coefficients of the quantity. -/
  z : DenVecLit
  /-- The variance is at most this. -/
  atMost : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure LeastSquaresLit where
  /-- Must be `"least-squares"`. -/
  kind : String
  /-- The names of the unknowns. -/
  unknowns : Array String
  /-- The measures. -/
  rows : Array LeastSquaresRowLit
  /-- The variance of a measure of weight 1. -/
  unit : RatLit
  /-- The adjusted values. -/
  x : Array RatLit
  /-- The stiffness of the normal equations that `factor` shows. -/
  mu : RatLit
  /-- The columns of a rounded Cholesky factor of `N − μ I`. -/
  factor : SparseFactorLit
  /-- Every entry of the exact minimiser is within this of `x`. -/
  tolerance : RatLit
  /-- The variances claimed. -/
  variances : Option (Array LeastSquaresVarianceLit) := none
  /-- Every residual is at most this many standard deviations. -/
  fit : Option RatLit := none
  deriving FromJson, ToJson

/-- A claimed variance, read. -/
structure LeastSquaresVariance where
  /-- What the variance is of, in words. -/
  label : String
  /-- The coefficients of the quantity, one per unknown. -/
  c : Array Rat
  /-- The answer of `N z = c`. -/
  z : Array Rat
  /-- The bound on the error of `z`. -/
  error : Rat
  /-- The claimed bound on the variance. -/
  atMost : Rat

/-- An upper bound of `√q` with about 32 more binary digits than the denominator of `q`. -/
def leastSquaresSqrt (q : Rat) : Rat :=
  if q ≤ 0 then 0
  else ((Nat.sqrt (q.num.toNat * q.den * 2 ^ 64) + 1 : Nat) : Rat) / (q.den * 2 ^ 32 : Nat)

/-- The variance of the quantity at `z`, and the most its error can add. -/
def LeastSquaresVariance.value (v : LeastSquaresVariance) (n : Nat) (unit : Rat) : Rat :=
  unit * (((List.range n).map fun i => ofArray v.z i * ofArray v.c i).sum +
    v.error * ((List.range n).map fun i => absQ (ofArray v.c i)).sum)

/-- The sum of the sizes of the coefficients of a measure. -/
def measureSize (m : Measure) : Rat := (m.terms.map fun p => absQ (p.2 : Rat)).sum

/-- The largest size the residual of `m` can have at the exact minimiser. -/
def residualBound (x : Nat → Rat) (err : Rat) (m : Measure) : Rat :=
  absQ (dotQ x m.terms - m.value) + measureSize m * err

/-- Whether the residual of `m` is within `k` standard deviations. -/
def residualFits (x : Nat → Rat) (err unit k : Rat) (m : Measure) : Bool :=
  decide (0 ≤ k) &&
    decide ((m.weight : Rat) * (residualBound x err m * residualBound x err m) ≤ k * k * unit)

/-- A verified `least-squares` certificate. -/
structure VerifiedLeastSquares where
  /-- The measures. -/
  measures : List Measure
  /-- Their names. -/
  names : Array String
  /-- The number of unknowns. -/
  n : Nat
  /-- The variance of a measure of weight 1. -/
  unit : Rat
  /-- The adjusted values. -/
  x : Array Rat
  /-- The bound on their error. -/
  error : Rat
  /-- The claimed tolerance. -/
  tolerance : Rat
  /-- The claimed variances. -/
  variances : List LeastSquaresVariance
  /-- The fit limit. -/
  fit : Option Rat
  /-- The scale of the matrix in the positivity check. -/
  cK : Int
  /-- The scale of the identity. -/
  m : Int
  /-- The scale of the factor. -/
  cL : Int
  /-- The factor. -/
  L : List Row
  /-- **Proof**: the unit variance is above 0. -/
  unit_pos : 0 < unit
  /-- **Proof**: every measure involves unknowns only, and has a weight above 0. -/
  within : ∀ q ∈ measures, (∀ p ∈ q.terms, p.1 < n) ∧ 0 < q.weight
  /-- **Proof**: the normal equations are stiff. -/
  stiff : stiffOk (matrix n measures) cK m cL L = true
  /-- **Proof**: the residual of `x` gives the error bound. -/
  answer : errorOk (matrix n measures) (stiffness 1 cK m) (ofArray (rhs n measures)) (ofArray x)
    error = true
  /-- **Proof**: the error is within the tolerance. -/
  close : error ≤ tolerance
  /-- **Proof**: each variance is within its claim. -/
  variance : ∀ v ∈ variances,
    errorOk (matrix n measures) (stiffness 1 cK m) (ofArray v.c) (ofArray v.z) v.error = true ∧
      v.value n unit ≤ v.atMost
  /-- **Proof**: each residual is within the fit limit. -/
  fitted : ∀ k, fit = some k → ∀ q ∈ measures, residualFits (ofArray x) error unit k q = true

/-- Read a value with its denominator checked. -/
def leastSquaresRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- The coefficients of a quantity, one per unknown. -/
def leastSquaresVector (what : String) (n : Nat) (of : Array (Nat × RatLit)) :
    Except String (Array Rat) :=
  of.foldlM (init := Array.replicate n 0) fun c (j, q) => do
    unless j < n do throw s!"{what}: there is no unknown {j}"
    let v ← leastSquaresRat what q
    pure (c.modify j (· + v))

/-- Validate a raw `least-squares` certificate. -/
def verifyLeastSquares (c : LeastSquaresLit) : Except String VerifiedLeastSquares := do
  unless c.kind = "least-squares" do
    throw s!"kind: expected \"least-squares\", got \"{c.kind}\""
  let n := c.unknowns.size
  if n = 0 then throw "unknowns: none given"
  checkVector "x" c.x n
  let unit ← leastSquaresRat "unit" c.unit
  if hu : 0 < unit then
    let measures ← c.rows.toList.mapM fun r => do
      let what := s!"row \"{r.name}\""
      for p in r.terms do
        unless p.1 < n do throw s!"{what}: there is no unknown {p.1}"
      if r.weight = 0 then throw s!"{what}: the weight must be above 0"
      let value ← leastSquaresRat what r.value
      pure ({ terms := r.terms.toList, value, weight := r.weight } : Measure)
    let mu ← leastSquaresRat "mu" c.mu
    unless 0 < mu do throw "mu: must be above 0"
    if c.factor.den = 0 then throw "factor: the denominator is 0"
    let mut L : Array Row := #[]
    for k in [0:c.factor.cols.size] do
      L := L.push (← readPairs s!"factor, column {k}" (c.factor.cols.getD k #[]))
    let den2 := c.factor.den * c.factor.den
    let D := Nat.lcm den2 mu.den
    let cK : Int := D
    let cL : Int := (D / den2 : Nat)
    let m : Int := mu.num * (D / mu.den : Nat)
    let K := matrix n measures
    let μ := stiffness 1 cK m
    let x := c.x.map RatLit.toRat
    let tolerance ← leastSquaresRat "tolerance" c.tolerance
    if hs : stiffOk K cK m cL L.toList = true then
      let error := leastSquaresSqrt (resid2 K 1 (ofArray (rhs n measures)) (ofArray x)) / μ
      let variances ← (c.variances.getD #[]).toList.mapM fun v => do
        let label := " + ".intercalate ((v.of.toList.take 4).map fun p =>
          s!"{showShort p.2.toRat} {c.unknowns.getD p.1 "?"}")
        let what := s!"variance of {label}"
        let coeffs ← leastSquaresVector what n v.of
        if v.z.den = 0 then throw s!"{what}: z has the denominator 0"
        unless v.z.num.size = n do throw s!"{what}: z has {v.z.num.size} entries for {n} unknowns"
        let z := v.z.num.map fun a => mkRat a v.z.den
        let atMost ← leastSquaresRat what v.atMost
        let ez := leastSquaresSqrt (resid2 K 1 (ofArray coeffs) (ofArray z)) / μ
        pure ({ label, c := coeffs, z, error := ez, atMost } : LeastSquaresVariance)
      let fit ← c.fit.mapM (leastSquaresRat "fit")
      if hw : measures.all (fun q => q.terms.all (fun p => decide (p.1 < n)) &&
          decide (0 < q.weight)) = true then
        if ha : errorOk K μ (ofArray (rhs n measures)) (ofArray x) error = true then
          if hc : error ≤ tolerance then
            if hv : variances.all (fun v =>
                errorOk K μ (ofArray v.c) (ofArray v.z) v.error &&
                  decide (v.value n unit ≤ v.atMost)) = true then
              if hf : (match fit with
                  | some k => measures.all (residualFits (ofArray x) error unit k)
                  | none => true) = true then
                pure {
                  measures, names := c.rows.map (·.name), n, unit, x, error, tolerance, variances,
                  fit, cK, m, cL, L := L.toList, unit_pos := hu
                  within := fun q hq => by
                    have := List.all_eq_true.mp hw q hq
                    simpa [Bool.and_eq_true, List.all_eq_true] using this
                  stiff := hs
                  answer := ha
                  close := hc
                  variance := fun v h => by
                    have := List.all_eq_true.mp hv v h
                    simpa [Bool.and_eq_true] using this
                  fitted := fun k hk q hq => by
                    rw [hk] at hf
                    exact List.all_eq_true.mp hf q hq }
              else
                let k := fit.getD 0
                let names := c.rows.map (·.name)
                let bad := (List.range measures.length).filterMap fun i =>
                  match measures[i]? with
                  | some q =>
                    if residualFits (ofArray x) error unit k q then none
                    else
                      let r := residualBound (ofArray x) error q
                      let dev := showDec (leastSquaresSqrt (q.weight * r * r / unit)) 2
                    some s!"\"{names.getD i "?"}\" ({dev} standard deviations)"
                  | none => none
                throw s!"fit: {bad.length} of {measures.length} measures are more than \
                  {showShort k} standard deviations from the adjusted values: \
                  {", ".intercalate (bad.take 5)}: measure them again, or look for a wrong \
                  assumption"
            else
              let bad := variances.filter fun v => !(decide (v.value n unit ≤ v.atMost))
              match bad with
              | v :: _ => throw s!"variance of {v.label}: at most {showShort (v.value n unit)}, \
                  not {showShort v.atMost}"
              | [] => throw "variances: an answer z is not accurate enough"
          else throw s!"tolerance: the residual of x shows an error of at most {showShort error}, \
            above {showShort tolerance}"
        else throw "x: the error bound could not be shown"
      else throw "rows: a measure involves no such unknown, or has no weight"
    else
      let bad := psdFirstBad (eTerms K cK m cL L.toList)
      throw s!"mu, factor: the normal equations are not shown to be that stiff\
        {match bad with | some i => s!" (at unknown \"{c.unknowns.getD i "?"}\")" | none => ""}: \
        the measures may not fix every unknown, or the factor has too few digits"
  else throw "unit: must be above 0"

/-- `verifyLeastSquares` of a certificate's JSON value. -/
def verifyLeastSquaresOfJson (j : Json) : Except String VerifiedLeastSquares := do
  verifyLeastSquares (← fromJson? (α := LeastSquaresLit) j)

/-- Parse a JSON string and `verifyLeastSquares` it. -/
def verifyLeastSquaresJson (s : String) : Except String VerifiedLeastSquares := do
  let j ← Json.parse s
  verifyLeastSquaresOfJson j

/-- The measure furthest from the adjusted values, in standard deviations, in words. -/
def VerifiedLeastSquares.worst (V : VerifiedLeastSquares) : String :=
  let score (q : Measure) : Rat :=
    let r := absQ (dotQ (ofArray V.x) q.terms - q.value)
    q.weight * r * r / V.unit
  let best := (List.range V.measures.length).foldl (init := (0, (0 : Rat))) fun (j, s) i =>
    match V.measures[i]? with
    | some q => if s < score q then (i, score q) else (j, s)
    | none => (j, s)
  s!"furthest measure \"{V.names.getD best.1 "?"}\" at {showDec (leastSquaresSqrt best.2) 2} standard \
    deviations"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreOptimizationLeastSquares

open Englib.Run Englib.Cert

/-- Checks `least-squares` certificates. -/
def checkLeastSquares : KindCheck := .json fun j => do
  let V ← verifyLeastSquaresOfJson j
  pure ("adjustment-bounded",
    s!"  ({V.n} unknowns, {V.measures.length} measures, adjusted values within \
      {showShort V.error} of the exact ones; {V.worst}; ",
    ["the measures are independent, their variances are unit/weight, and none has a systematic \
       error",
      "the linear expressions describe the object"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "least-squares", check := checkLeastSquares }]

end Englib.Cert.Kinds.CoreOptimizationLeastSquares
