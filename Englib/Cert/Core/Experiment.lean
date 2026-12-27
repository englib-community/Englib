/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Experiment.Defs

/-!
# Certificates: what a plan of tests can estimate (JSON)

A `design-of-experiments` certificate holds a plan of tests, a linear model and the terms left out
of it, and says for each effect of the model whether the plan can estimate it, with what variance,
and which neglected terms are confused with it (`Englib.Core.Experiment`).

```json
{ "kind": "design-of-experiments",
  "factors": ["A", "B", "C"],
  "tests": [[-1, -1, 1], [1, -1, -1], [-1, 1, -1], [1, 1, 1]],
  "model": [
    {"effect": [], "variance": 0.25},
    {"effect": ["A"], "variance": 0.25, "aliases": [{"term": ["B", "C"], "times": 1}]},
    {"effect": ["B"], "variance": 0.25, "aliases": [{"term": ["A", "C"], "times": 1}]},
    {"effect": ["C"], "variance": 0.25, "aliases": [{"term": ["A", "B"], "times": 1}]} ],
  "neglected": [["A", "B"], ["A", "C"], ["B", "C"]],
  "clear": [{"effects": 0, "of": 2}],
  "resolution": 3 }
```

* `tests`: the level of each factor in each test, any exact numbers; `-1` and `1` for two levels.
* A term is a list of factors: `[]` the mean, `["A"]` a main effect, `["A", "B"]` an interaction,
  `["A", "A"]` a quadratic effect.
* `model`: each effect with its `variance`, as a multiple of the variance of one test, and its
  `aliases`: all the neglected terms that shift its estimate, each by `times` its size. An effect
  that the plan cannot estimate has `"estimable": false` instead.
* `clear`: each effect with `effects` factors is clear of every product of `of` different factors,
  listed as neglected or not.
* `resolution` (two levels): the smallest number of factors whose product does not sum to 0.

## Main definitions

* `Cert.ExperimentLit`, `Cert.VerifiedExperiment`, `Cert.verifyExperimentJson`.

## Main statements

In `Englib.Cert.Core.Experiment.Meaning`: `Cert.VerifiedExperiment.estimate_truth`,
`variance_estimate`, `not_estimable`, `clear_sum`.

## Tags

certificate, JSON, design of experiments, factorial, screening, alias, confounding, resolution
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Experiment

/-- The most products of two numbers that one certificate may ask for. A limit of this library, for
time only: about a minute. -/
def experimentWorkMax : Nat := 20000000

namespace Plans

/-- An array, each element read by `f`: one compiled function for all the types of this kind and of
the other kinds on plans of tests, so that the checker stays small. -/
@[noinline, nospecialize] def readArray {α : Type} (f : Json → Except String α) (j : Json) :
    Except String (Array α) := do
  (← fromJson? (α := Array Json) j).mapM f

/-- Arrays are read by `readArray` in the kinds on plans of tests. -/
scoped instance (priority := high) {α : Type} [FromJson α] : FromJson (Array α) :=
  ⟨readArray fromJson?⟩

/-- Refuse a list with the same element twice. -/
def noneTwice {α : Type} [BEq α] (what : String) (text : α → String) (a : Array α) :
    Except String Unit :=
  match (List.range a.size).find? fun i => a.findIdx? (some · == a[i]?) != some i with
  | some i => throw s!"{what}[{i}]: {(a[i]?.map text).getD ""} is there twice"
  | none => pure ()

end Plans

open Plans

/-- One neglected term that shifts an estimate. -/
structure ExperimentAliasLit where
  /-- The term, a list of factors. -/
  term : Array String
  /-- The estimate moves by this many times its size. -/
  times : RatLit
  deriving FromJson, ToJson

/-- What is said of one effect of the model. -/
structure ExperimentEffectLit where
  /-- The effect, a list of factors. -/
  effect : Array String
  /-- Whether the plan can estimate it (left out: yes). -/
  estimable : Option Bool := none
  /-- The variance of the estimate, as a multiple of that of one test. -/
  variance : Option RatLit := none
  /-- All the neglected terms that shift the estimate (left out: none). -/
  aliases : Option (Array ExperimentAliasLit) := none
  deriving FromJson, ToJson

/-- A claim that some effects are clear of some interactions. -/
structure ExperimentClearLit where
  /-- The number of factors of the effects. -/
  effects : Nat
  /-- The number of different factors of the products they are clear of. -/
  of : Nat
  deriving FromJson, ToJson

/-- Raw (untrusted) `design-of-experiments` certificate. -/
structure ExperimentLit where
  /-- Must be `"design-of-experiments"`. -/
  kind : String
  /-- The names of the factors. -/
  factors : Array String
  /-- The levels of the factors in each test. -/
  tests : Array (Array RatLit)
  /-- The effects of the model, with what is said of each. -/
  model : Array ExperimentEffectLit
  /-- The terms left out of the model. -/
  neglected : Option (Array (Array String)) := none
  /-- Which effects are clear of which interactions. -/
  clear : Option (Array ExperimentClearLit) := none
  /-- The resolution of a plan with two levels. -/
  resolution : Option Nat := none
  deriving FromJson, ToJson

/-- A verified `design-of-experiments` certificate. -/
structure VerifiedExperiment where
  /-- The names of the factors. -/
  names : Array String
  /-- The plan, its model, and what is said of them. -/
  P : Problem
  /-- **Proof** of the check. -/
  ok : P.check = true

/-! ### Reading and messages -/

namespace Plans

/-- A term from its list of factors. -/
def readTerm (what : String) (names : Array String) (a : Array String) : Except String Term := do
  let mut e : Array Nat := names.map fun _ => 0
  for f in a do
    match names.findIdx? (· == f) with
    | some i => e := e.modify i (· + 1)
    | none => throw s!"{what}: unknown factor \"{f}\""
  pure e.toList

/-- A term in words: `mean`, `A`, `A·B`, `A^2`. -/
def termText (names : Array String) (t : Term) : String :=
  let l := (t.zip names.toList).filterMap fun (k, f) =>
    if k = 0 then none else some (if k = 1 then f else s!"{f}^{k}")
  if l.isEmpty then "mean" else "·".intercalate l

/-- A sum of terms in words, `A + B·C − 1/3 D`, at most `most` of them. -/
def sumText (names : Array String) (l : List (Rat × Term)) (most : Nat := 8) : String :=
  let one (first : Bool) (v : Rat) (t : Term) : String :=
    let sign := if v < 0 then (if first then "−" else " − ") else if first then "" else " + "
    let a := if v < 0 then -v else v
    sign ++ (if a = 1 then "" else toString a ++ " ") ++ termText names t
  match l with
  | [] => "0"
  | (v, t) :: r => one true v t ++ String.join ((r.take most).map fun (v, t) => one false v t) ++
      if most < r.length then s!" + … ({r.length - most} more)" else ""

/-- What a change that no test sees means for the effect `a`. -/
def confusedText (names : Array String) (model : Array Term) (a : Nat) (d : Array Rat) : String :=
  let t := termText names (model.getD a [])
  let l := (List.range model.size).filterMap fun b =>
    let v := d.getD b 0
    if b = a || v = 0 then none else some (-v / d.getD a 1, model.getD b [])
  s!"{t} cannot be estimated with these tests: in every test, {t} = {sumText names l}"

/-- The effects of `m` factors whose estimate the product `S` shifts. -/
def shifted (P : Problem) (m : Nat) (S : List Nat) : Option (Nat × Rat) :=
  let col := P.tests.toList.map fun x => (S.map fun j => x.getD j 0).foldr (· * ·) 1
  (List.range P.model.size).findSome? fun a =>
    let t := P.model.getD a []
    if !t.isWord m || t = wordTerm P.k S then none else
      match P.effects.getD a default with
      | .confused _ => some (a, 0)
      | .estimated _ w _ _ =>
        let s := (mulCol w.toList col).sum
        if s = 0 then none else some (a, s)

/-- The number of choices of `r` things among `n`. -/
def chooseNat (n : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => chooseNat n r * (n - r) / (r + 1)

/-- One effect of the file against what the plan gives. -/
def readEffect (what : String) (names : Array String) (model neglected : Array Term) (a : Nat)
    (c : ExperimentEffectLit) (e : Effect) : Except String Effect := do
  match e with
  | .confused d =>
    unless c.estimable == some false do
      throw s!"{what}: {confusedText names model a d}; say \"estimable\": false, or change the plan"
    if c.variance.isSome || c.aliases.isSome then
      throw s!"{what}: no variance and no aliases for an effect that cannot be estimated"
    pure e
  | .estimated cb w v al =>
    let t := termText names (model.getD a [])
    if c.estimable == some false then
      throw s!"{what}: {t} can be estimated, with {v} times the variance of one test"
    let some cv := c.variance | throw s!"{what}.variance: missing; it is {v}"
    checkVector s!"{what}.variance" #[cv] 1
    let mut given : Array (Option Rat) := neglected.map fun _ => none
    for x in c.aliases.getD #[], i in [0:(c.aliases.getD #[]).size] do
      let wh := s!"{what}.aliases[{i}]"
      checkVector wh #[x.times] 1
      let u ← readTerm wh names x.term
      let some k := neglected.findIdx? (· == u)
        | throw s!"{wh}: {termText names u} is not in the list of neglected terms"
      if (given.getD k none).isSome then throw s!"{wh}: {termText names u} is there twice"
      given := given.set! k (some x.times.toRat)
    let times := given.map (·.getD 0)
    for x in al, y in times, u in neglected do
      unless x = y do
        throw s!"{what}: {t} and {termText names u} are confused: {termText names u} adds \
          {x} times its size to the estimate of {t}, and the certificate says {y}"
    unless cv.toRat = v do
      throw s!"{what}.variance: the estimate of {t} has {v} times the variance of one test, \
        not {cv.toRat}"
    pure (.estimated cb w cv.toRat times)

/-- The products of numbers needed to check a plan. -/
def experimentWork (n k p q : Nat) (clear : List (Nat × Nat)) (R : Nat) : Nat :=
  p * n * (p + q) + (clear.map fun c => chooseNat k c.2 * n * (p + 1)).sum +
    ((List.range R).map fun r => chooseNat k (r + 1) * n).sum

end Plans

/-- Validate a raw `design-of-experiments` certificate. -/
def verifyExperiment (c : ExperimentLit) : Except String VerifiedExperiment := do
  unless c.kind = "design-of-experiments" do
    throw s!"kind: expected \"design-of-experiments\", got \"{c.kind}\""
  let names := c.factors
  let k := names.size
  noneTwice "factors" id names
  if c.tests.isEmpty then throw "tests: at least one"
  if c.model.isEmpty then throw "model: at least one effect"
  for t in c.tests, i in [0:c.tests.size] do checkVector s!"tests[{i}]" t k
  let tests := c.tests.map fun t => (t.map RatLit.toRat).toList
  let model ← c.model.mapIdxM fun i e => readTerm s!"model[{i}].effect" names e.effect
  let neglected ← (c.neglected.getD #[]).mapIdxM fun i t => readTerm s!"neglected[{i}]" names t
  noneTwice "model" (termText names) model
  noneTwice "neglected" (termText names) neglected
  if let some t := neglected.find? model.contains then
    throw s!"neglected: {termText names t} is in the model"
  let clear := ((c.clear.getD #[]).map fun x => (x.effects, x.of)).toList
  if let some R := c.resolution then
    unless 1 ≤ R && R ≤ k do throw s!"resolution: from 1 to the number of factors, {k}"
  let work := experimentWork tests.size k model.size neglected.size clear (c.resolution.getD 0)
  if experimentWorkMax < work then
    throw s!"this certificate asks for {work} products of numbers, above the limit of \
      {experimentWorkMax}: give fewer neglected terms, or a claim on fewer factors at a time"
  let found := findEffects tests model neglected
  let effects ← c.model.mapIdxM fun i e =>
    readEffect s!"model[{i}]" names model neglected i e (found.getD i default)
  let P : Problem := { k, tests, model, neglected, effects, clear, resolution := none }
  for (m, r) in clear, i in [0:clear.length] do
    if let some S := P.notClear m r then
      let u := termText names (wordTerm k S)
      match shifted P m S with
      | some (a, s) =>
        let t := termText names (model.getD a [])
        throw <| s!"clear[{i}]: {t} is not clear of {u}: " ++
          if s = 0 then s!"{t} cannot be estimated at all"
          else s!"{u} adds {s} times its size to the estimate of {t}"
      | none => throw s!"clear[{i}]: not clear of {u}"
  let resolution ← match c.resolution with
    | none => pure none
    | some R => do
      unless P.twoLevel do throw "resolution: for plans with the levels -1 and 1 only"
      let word (S : List Nat) : String :=
        s!"the product {termText names (wordTerm k S)} sums to {P.wordSum S} over the \
          {tests.size} tests"
      for r in [1:R] do
        if let some S := P.unbalanced r then
          throw s!"resolution: at most {r}, not {R}: {word S}"
      match P.unbalanced R with
      | some S => pure (some (R, S))
      | none => throw s!"resolution: higher than {R}: every product of {R} factors sums to 0"
  let P := { P with resolution }
  if h : P.check = true then return ⟨names, P, h⟩ else throw "internal: the check failed"

/-- `verifyExperiment` of a certificate's JSON value. -/
def verifyExperimentOfJson (j : Json) : Except String VerifiedExperiment := do
  verifyExperiment (← fromJson? (α := ExperimentLit) j)

/-- Parse a JSON string and `verifyExperiment` it. -/
def verifyExperimentJson (s : String) : Except String VerifiedExperiment := do
  verifyExperimentOfJson (← Json.parse s)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreExperiment

open Englib.Run Englib.Cert Englib.Cert.Plans Englib.Experiment

/-- The most estimates written out in the verdict; the certificate lists them all. -/
def estimatesShown : Nat := 12

/-- `s` with an `s` for any number but one. -/
def plural (n : Nat) (s : String) : String := s!"{n} {s}{if n = 1 then "" else "s"}"

/-- Checks `design-of-experiments` certificates. -/
def checkExperiment : KindCheck := .json fun j => do
  let V ← verifyExperimentOfJson j
  let P := V.P
  let name := termText V.names
  let rows := (P.model.zip P.effects).toList
  let vars := rows.filterMap fun (_, e) =>
    match e with | .estimated _ _ v _ => some v | .confused _ => none
  let lost := rows.filterMap fun (t, e) =>
    match e with | .confused _ => some (name t) | _ => none
  let mixed := rows.filterMap fun (t, e) =>
    match e with
    | .estimated _ _ _ al =>
      let l := (al.toList.zip P.neglected.toList).filter (·.1 ≠ 0)
      if l.isEmpty then none else some s!"{name t} is really {sumText V.names ((1, t) :: l)}"
    | _ => none
  let parts := [s!"{plural P.tests.size "test"} of {plural P.k "factor"}; \
      {vars.length} of {plural rows.length "effect"} can be estimated"] ++
    (if lost.isEmpty then [] else [s!"NOT {", ".intercalate lost}"]) ++
    (if vars.isEmpty then [] else
      [s!"with at most {vars.foldl max 0} times the variance of one test"]) ++
    (P.clear.map fun (m, r) => s!"the effects with {plural m "factor"} are clear of every \
      product of {r}") ++
    (match P.resolution with
      | some (R, S) => [s!"resolution {R} ({name (wordTerm P.k S)} sums to {P.wordSum S})"]
      | none => [])
  let shown := mixed.take estimatesShown ++
    if estimatesShown < mixed.length then [s!"… {mixed.length - estimatesShown} more"] else []
  pure ("proved", s!"  ({"; ".intercalate parts}; ",
    (if mixed.isEmpty then [] else
      ["each estimate is that of a sum; it is the effect alone only if the others are \
        negligible: " ++ "; ".intercalate shown]) ++
    ["terms that are neither in the model nor in the neglected list are really absent",
      "the errors of the tests have mean 0 and the same variance, and are not correlated (tests \
        in random order, no drift)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "design-of-experiments", check := checkExperiment,
    help := "  kind = design-of-experiments: which effects a plan of tests can estimate, with\n" ++
      "    what variance, and which neglected effects are confused with them\n" }]

end Englib.Cert.Kinds.CoreExperiment
