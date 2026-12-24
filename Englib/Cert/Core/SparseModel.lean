/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.SparseModel.Defs

/-!
# Sparse model certificates (JSON)

A `sparse-model` certificate gives measured data, a library of candidate terms (monomials of
the measured variables), a tolerance and a model, and claims that the model fits the data
within the tolerance, that it is irreducible (no term can be dropped), or that it is the
sparsest (no model with fewer terms fits):

```json
{ "kind": "sparse-model", "variables": ["A", "B"],
  "terms": [{"name": "A", "powers": [1, 0]}, {"name": "A B", "powers": [1, 1]}],
  "data": [[{}, {}]], "measured": [{}], "tolerance": {}, "coefficients": [{}, {}],
  "excluded": [{"terms": [0], "weights": [{"point": 0, "weight": {}}]}],
  "claim": "sparsest" }
```

The checker computes the value of every term at every point from `data` itself. Each set of
`excluded` comes with weights on some points that prove that no model using only its terms fits
(`SparseModel.Problem.Excludes`).

## Main definitions

* `Cert.SparseModelLit`, `Cert.VerifiedSparseModel`, `Cert.verifySparseModelJson`.

## Main statements

In `Englib.Cert.Core.SparseModel.Meaning`:

* `Cert.VerifiedSparseModel.fits`: the model is within the tolerance at every point.
* `Cert.VerifiedSparseModel.irreducible`: with the claim `irreducible` or `sparsest`, a model
  that fits using only terms of the model uses all of them.
* `Cert.VerifiedSparseModel.sparsest`: with the claim `sparsest`, every model that fits has at
  least as many terms.

## Implementation notes

The search of `sparsest` visits at most every set of fewer terms than the model; the checker
refuses a library and a model for which there are more than `maxSearch` such sets.

## Tags

certificate, JSON, sparse identification, SINDy, model selection, Farkas lemma
-/

@[expose] public section

open Englib.Run Englib.SparseModel

namespace Englib.Cert

/-- A candidate term (raw): the product of the variables to the given powers. -/
structure SparseTermLit where
  /-- Name, for messages. -/
  name : String
  /-- Power of every variable. -/
  powers : Array Nat
  deriving FromJson, ToJson, Repr, Inhabited

/-- A weight on one data point (raw). -/
structure SparseWeightLit where
  /-- Index of the point. -/
  point : Nat
  /-- Weight. -/
  weight : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- An excluded set of terms with its weights (raw). -/
structure SparseExcludedLit where
  /-- Indices of the terms. -/
  terms : Array Nat
  /-- Weights on points. -/
  weights : Array SparseWeightLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `sparse-model` certificate. -/
structure SparseModelLit where
  /-- Must be `"sparse-model"`. -/
  kind : String
  /-- Names of the measured variables. -/
  variables : Array String
  /-- Candidate terms. -/
  terms : Array SparseTermLit
  /-- Values of the variables at every point. -/
  data : Array (Array RatLit)
  /-- Measured value at every point. -/
  measured : Array RatLit
  /-- Tolerance. -/
  tolerance : RatLit
  /-- Coefficient of every term in the model (zero: not used). -/
  coefficients : Array RatLit
  /-- Excluded sets of terms. -/
  excluded : Array SparseExcludedLit
  /-- `"fits"`, `"irreducible"` or `"sparsest"`. -/
  claim : String
  deriving FromJson, ToJson, Repr

/-- The most sets the search of `sparsest` may visit. -/
def maxSearch : Nat := 10000000

/-- A verified `sparse-model` certificate. -/
structure VerifiedSparseModel where
  /-- Number of points. -/
  N : Nat
  /-- Number of candidate terms. -/
  p : Nat
  /-- The problem (values of the terms computed from the data). -/
  problem : Problem N p
  /-- Coefficients of the model. -/
  coef : Fin p → Rat
  /-- Excluded sets with their weights. -/
  excluded : List (List (Fin p) × List (Fin N × Rat))
  /-- `0`: fits, `1`: irreducible, `2`: sparsest. -/
  level : Nat
  /-- Names of the terms. -/
  names : Fin p → String
  /-- **Proof** that the model fits. -/
  fits : problem.Fits coef
  /-- **Proof** of every excluded set. -/
  excludes : ∀ e ∈ excluded, problem.Excludes e.1 e.2
  /-- **Proof** that, for every term, the other terms lie in an excluded set. -/
  irreducible : level ≠ 0 →
    ∀ k ∈ support coef, coveredBy (excluded.map Prod.fst) ((support coef).erase k) = true
  /-- **Proof** that every set of fewer terms lies in an excluded set. -/
  sparsest : level = 2 →
    allCovered (excluded.map Prod.fst) [] (List.finRange p) ((support coef).length - 1) = true

/-- A set of at most `need` elements of `cand`, with `chosen`, in no set of `us` (for
messages). -/
def uncovered {p : Nat} (us : List (List (Fin p))) :
    List (Fin p) → List (Fin p) → Nat → Option (List (Fin p))
  | chosen, [], _ => if coveredBy us chosen then none else some chosen
  | chosen, c :: cs, need =>
    if coveredBy us (chosen ++ c :: cs) then none
    else uncovered us chosen cs need <|>
      (if need == 0 then none else uncovered us (c :: chosen) cs (need - 1))

/-- Number of sets of at most `k` elements among `n`. -/
def setsUpTo (n k : Nat) : Nat :=
  ((List.range k).foldl (fun (a, b) j => (a + b * (n - j) / (j + 1), b * (n - j) / (j + 1)))
    (1, 1)).1

/-- Validate a raw `sparse-model` certificate. -/
def verifySparseModel (c : SparseModelLit) : Except String VerifiedSparseModel := do
  unless c.kind = "sparse-model" do throw s!"kind: expected \"sparse-model\", got \"{c.kind}\""
  let level ← match c.claim with
    | "fits" => pure 0
    | "irreducible" => pure 1
    | "sparsest" => pure 2
    | s => throw s!"claim: \"{s}\" is not fits, irreducible or sparsest"
  let nv := c.variables.size
  let N := c.measured.size
  let p := c.terms.size
  if N = 0 ∨ p = 0 then throw "measured, terms: none given"
  checkMatrix "data" c.data N nv
  checkVector "measured" c.measured N
  checkVector "tolerance" #[c.tolerance] 1
  checkVector "coefficients" c.coefficients p
  for t in c.terms, i in [0:p] do
    unless t.powers.size = nv do
      throw s!"terms[{i}]: expected {nv} powers, got {t.powers.size}"
  let mut ex : List (List (Fin p) × List (Fin N × Rat)) := []
  for e in c.excluded, k in [0:c.excluded.size] do
    let mut U : List (Fin p) := []
    for t in e.terms do
      if h : t < p then U := ⟨t, h⟩ :: U
      else throw s!"excluded[{k}]: term {t} out of range ({p} terms)"
    let mut w : List (Fin N × Rat) := []
    for x in e.weights do
      checkVector s!"excluded[{k}] weight" #[x.weight] 1
      if h : x.point < N then w := (⟨x.point, h⟩, x.weight.toRat) :: w
      else throw s!"excluded[{k}]: point {x.point} out of range ({N} points)"
    ex := ex ++ [(U.reverse, w.reverse)]
  let theta : Array (Array Rat) := c.data.map fun row =>
    c.terms.map fun t => (List.range nv).foldl
      (fun a v => a * (row.getD v default).toRat ^ t.powers.getD v 0) 1
  let P : Problem N p :=
    { theta := fun j i => (theta.getD j #[]).getD i 0
      y := fun j => c.measured[j].toRat
      eps := c.tolerance.toRat }
  let ξ : Fin p → Rat := fun i => (c.coefficients.getD i default).toRat
  let name (i : Fin p) := c.terms[i].name
  let us := ex.map Prod.fst
  let s := (support ξ).length
  if level = 2 ∧ maxSearch < setsUpTo p (s - 1) then
    throw s!"claim: showing that no model with fewer than {s} of {p} terms fits needs up to \
      {setsUpTo p (s - 1)} sets, above the limit {maxSearch}"
  if hf : P.Fits ξ then
    if he : ∀ e ∈ ex, P.Excludes e.1 e.2 then
      if hi : level ≠ 0 → ∀ k ∈ support ξ, coveredBy us ((support ξ).erase k) = true then
        if hs : level = 2 → allCovered us [] (List.finRange p) (s - 1) = true then
          pure ⟨N, p, P, ξ, ex, level, name, hf, he, hi, hs⟩
        else
          let miss := (uncovered us [] (List.finRange p) (s - 1)).getD []
          throw s!"claim: no excluded set contains the terms \
            {miss.reverse.map fun i => name i}, so a model made of them may fit"
      else
        let k := (support ξ).find? fun k => !coveredBy us ((support ξ).erase k)
        throw s!"claim: no excluded set contains the terms of the model without \
          {(k.map name).getD "?"}, so the model may not need that term"
    else
      for e in ex, k in [0:ex.length] do
        for i in e.1 do
          let dot := (e.2.map fun x => x.2 * P.theta x.1 i).sum
          unless dot = 0 do
            throw s!"excluded[{k}]: the weights are not orthogonal to the term {name i} \
              (they give {showShort dot}, not 0)"
        let lhs := (e.2.map fun x => x.2 * P.y x.1).sum
        let rhs := P.eps * (e.2.map fun x => x.2.abs).sum
        unless decide (rhs < lhs) do
          throw s!"excluded[{k}]: the weighted measured values give {showShort lhs}, not \
            above tolerance × the sum of the weights ({showShort rhs}): no proof that a model \
            made of these terms cannot fit"
      throw "excluded: a set is not proved"
  else
    let j := (List.finRange N).find? fun j => !decide ((P.value ξ j - P.y j).abs ≤ P.eps)
    match j with
    | some j => throw s!"point {j.val}: the model gives {showShort (P.value ξ j)}, the \
        measured value is {showShort (P.y j)}: off by more than the tolerance \
        {showShort P.eps}"
    | none => throw "the model does not fit"

/-- `verifySparseModel` of a certificate's JSON value. -/
def verifySparseModelOfJson (j : Json) : Except String VerifiedSparseModel := do
  let c ← fromJson? (α := SparseModelLit) j
  verifySparseModel c

/-- Parse a JSON string and `verifySparseModel` it. -/
def verifySparseModelJson (s : String) : Except String VerifiedSparseModel := do
  let j ← Json.parse s
  verifySparseModelOfJson j

/-- The model as a formula, for messages. -/
def VerifiedSparseModel.formula (V : VerifiedSparseModel) : String :=
  let term (i : Fin V.p) := s!"{showShort (V.coef i).abs} {V.names i}"
  match support V.coef with
  | [] => "0"
  | i :: rest => (if V.coef i < 0 then "-" else "") ++ term i ++ String.join (rest.map fun k =>
      (if V.coef k < 0 then " - " else " + ") ++ term k)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreSparseModel

open Englib.Run Englib.Cert

/-- Checks `sparse-model` certificates. -/
def checkSparseModel : KindCheck := .json fun j => do
  let V ← verifySparseModelOfJson j
  let s := (SparseModel.support V.coef).length
  let what := match V.level with
    | 0 => "fits"
    | 1 => "irreducible"
    | _ => "sparsest"
  let extra := match V.level with
    | 0 => ""
    | 1 => "; no term can be dropped"
    | _ => s!"; no model with fewer than {s} of the {V.p} terms fits"
  pure (what,
    s!"  (model {V.formula}: within {showShort V.problem.eps} at {V.N} points{extra}; ",
    ["the data and the tolerance (measurement error, derivatives estimated from the data)",
      "the library of candidate terms is the one meant: the claim is about it and the data only"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sparse-model", check := checkSparseModel }]

end Englib.Cert.Kinds.CoreSparseModel
