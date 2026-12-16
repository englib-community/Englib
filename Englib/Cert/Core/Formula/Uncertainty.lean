/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.Formula.Uncertainty

/-!
# Measurement uncertainty certificates (JSON)

A `measurement-uncertainty` certificate gives a measurement model `y = f(x₁, …, xₙ)` (a formula,
as for `robust`), each input with its `estimate`, its standard `uncertainty` and the range
`[lo, hi]` it cannot leave, and claims a combined standard `uncertainty` for the result:

```json
{ "kind": "measurement-uncertainty", "formula": {...},
  "inputs": [{"name": "length", "estimate": {...}, "uncertainty": {...},
              "lo": {...}, "hi": {...}}],
  "uncertainty": {...}, "independent": false }
```

With `"independent": false` (the default) the claim holds whatever the correlations between
inputs: `E[(f(X) − f(x̂))²] ≤ u_c²` (`Uncertainty.msq_le`). With `"independent": true` the inputs
are taken as pairwise independent, and the model must be linear on the box (every slope range a
single number): then `Var f(X) ≤ u_c²` with the GUM formula `Σ cᵢ² uᵢ²`
(`Uncertainty.variance_le_of_linear`).

## Main definitions

* `Cert.UncertaintyLit`, `Cert.VerifiedUncertainty`, `Cert.verifyUncertaintyJson`.

## Main statements

* `Cert.VerifiedUncertainty.msq_le`: **any correlation**.
* `Cert.VerifiedUncertainty.variance_le_of_linear`: **independent inputs, linear model**.

## Tags

certificate, JSON, measurement uncertainty, GUM
-/

@[expose] public section

open Englib.Run Englib.Formula MeasureTheory ProbabilityTheory

namespace Englib.Cert

/-- An input of a measurement model (raw). -/
structure UncInputLit where
  /-- Name (for messages). -/
  name : String := ""
  /-- The estimate `x̂ᵢ`. -/
  estimate : RatLit
  /-- The standard uncertainty `uᵢ`. -/
  uncertainty : RatLit
  /-- The lowest value the input can take. -/
  lo : RatLit
  /-- The highest value the input can take. -/
  hi : RatLit
  deriving ToJson, Repr, Inhabited

instance : FromJson UncInputLit where
  fromJson? j := do
    pure { name := ← getOpt j "name" "", estimate := ← j.getObjValAs? _ "estimate",
           uncertainty := ← j.getObjValAs? _ "uncertainty", lo := ← j.getObjValAs? _ "lo",
           hi := ← j.getObjValAs? _ "hi" }

/-- Raw (untrusted) measurement uncertainty certificate. -/
structure UncertaintyLit where
  /-- `"measurement-uncertainty"`. -/
  kind : String
  /-- The measurement model (JSON tree, as for `robust`). -/
  formula : Json
  /-- The inputs. -/
  inputs : Array UncInputLit
  /-- The combined standard uncertainty claimed. -/
  uncertainty : RatLit
  /-- Whether the inputs are pairwise independent (default `false`). -/
  independent : Bool := false
  deriving ToJson

instance : FromJson UncertaintyLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", formula := ← j.getObjValAs? _ "formula",
           inputs := ← j.getObjValAs? _ "inputs", uncertainty := ← j.getObjValAs? _ "uncertainty",
           independent := ← getOpt j "independent" false }

/-- The bound `Lᵢ` of the slopes of input `i`: the largest size in its slope range. -/
def uncL (box : Array (Interval ℚ)) (f : Formula) (j : ℕ) : ℚ :=
  ((slope box j f).map Uncertainty.absMax).getD 0

/-- The sensitivity coefficient of input `i` when its slope range is a single number. -/
def uncC (box : Array (Interval ℚ)) (f : Formula) (j : ℕ) : ℚ :=
  ((slope box j f).map (·.lo)).getD 0

/-- The slope range of input `i` is a single number. -/
def uncPoint : Option (Interval ℚ) → Bool
  | some S => decide (S.lo = S.hi)
  | none => false

lemma slope_eq_const {box : Array (Interval ℚ)} {f : Formula} {j : ℕ}
    (h : uncPoint (slope box j f) = true) :
    slope box j f = some (Interval.const (uncC box f j)) := by
  unfold uncC
  cases hs : slope box j f with
  | none => rw [hs] at h; simp [uncPoint] at h
  | some S =>
    rw [hs] at h
    simp only [uncPoint, decide_eq_true_eq] at h
    simp only [Option.map_some, Option.getD_some, Interval.const]
    cases S
    simp_all

/-- A verified measurement uncertainty certificate. -/
structure VerifiedUncertainty where
  /-- The ranges of the inputs. -/
  box : Array (Interval ℚ)
  /-- The model. -/
  f : Formula
  /-- The estimates. -/
  est : ℕ → ℚ
  /-- The standard uncertainties. -/
  u : ℕ → ℚ
  /-- The combined standard uncertainty claimed. -/
  claim : ℚ
  /-- **Proof**: the estimates lie in the box. -/
  hest : ∀ j (h : j < box.size), box[j].lo ≤ est j ∧ est j ≤ box[j].hi
  /-- **Proof**: every input has a slope range. -/
  hs : ∀ j < box.size, (slope box j f).isSome
  /-- **Proof**: every standard uncertainty is positive. -/
  hu : ∀ j < box.size, 0 < u j
  /-- The bound valid for any correlation, `Σ Lᵢ uᵢ`. -/
  rms : ℚ
  /-- **Proof**: `Σ Lᵢ uᵢ ≤ rms`. -/
  hsum : ∑ j ∈ Finset.range box.size, uncL box f j * u j ≤ rms
  /-- Whether the inputs were declared independent (then the model is linear). -/
  independent : Bool
  /-- **Proof**: without independence, `rms ≤ u_c`. -/
  hclaim : independent = false → rms ≤ claim
  /-- **Proof**: when independent, every slope range is a single number and
  `Σ cᵢ² uᵢ² ≤ u_c²`. -/
  hlin : independent = true → (∀ j < box.size, uncPoint (slope box j f) = true) ∧
    ∑ j ∈ Finset.range box.size, uncC box f j ^ 2 * u j ^ 2 ≤ claim ^ 2

lemma VerifiedUncertainty.inBox (V : VerifiedUncertainty) :
    InBox V.box (fun j => ((V.est j : ℚ) : ℝ)) := by
  intro j hj
  have := V.hest j hj
  exact ⟨by simp only [toR]; exact_mod_cast this.1, by simp only [toR]; exact_mod_cast this.2⟩

lemma uncL_nonneg (box : Array (Interval ℚ)) (f : Formula) (j : ℕ) : 0 ≤ uncL box f j := by
  unfold uncL
  cases slope box j f with
  | none => simp
  | some S => simp only [Option.map_some, Option.getD_some, Uncertainty.absMax]; positivity

/-- **Any correlation**: for random inputs `X` that stay in their ranges, have
`E[(Xᵢ − x̂ᵢ)²] ≤ uᵢ²`, and agree with the estimates beyond the listed inputs, the mean square
deviation of the result from `f(x̂)` is at most `rms²` (`rms = Σ Lᵢ uᵢ`). -/
theorem VerifiedUncertainty.msq_le_rms (V : VerifiedUncertainty) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ ω, InBox V.box (fun i => X i ω))
    (hout : ∀ j, V.box.size ≤ j → ∀ ω, X j ω = V.est j) (hXm : ∀ i, Measurable (X i))
    (hY : AEStronglyMeasurable (fun ω => eval (fun i => X i ω) V.f) μ)
    (hm : ∀ j < V.box.size, ∫ ω, (X j ω - V.est j) ^ 2 ∂μ ≤ (V.u j : ℝ) ^ 2) :
    ∫ ω, (eval (fun i => X i ω) V.f - eval (fun j => ((V.est j : ℚ) : ℝ)) V.f) ^ 2 ∂μ ≤
      (V.rms : ℝ) ^ 2 := by
  have h := Uncertainty.msq_le V.inBox hX hout hXm hY V.hs (L := fun j => (uncL V.box V.f j : ℝ))
    (u := fun j => (V.u j : ℝ)) (fun j => by exact_mod_cast uncL_nonneg V.box V.f j)
    (fun j _ S hS => by simp [uncL, hS]) (fun j hj => by exact_mod_cast V.hu j hj) hm
  refine h.trans (pow_le_pow_left₀ ?_ ?_ 2)
  · exact Finset.sum_nonneg fun j hj => mul_nonneg (by exact_mod_cast uncL_nonneg V.box V.f j)
      (by exact_mod_cast (V.hu j (Finset.mem_range.1 hj)).le)
  · have := V.hsum
    exact_mod_cast this

/-- **Any correlation, as claimed**: when the inputs are not declared independent, the mean
square deviation of the result from `f(x̂)` is at most `u_c²`. -/
theorem VerifiedUncertainty.msq_le (V : VerifiedUncertainty) (hi : V.independent = false)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ ω, InBox V.box (fun i => X i ω))
    (hout : ∀ j, V.box.size ≤ j → ∀ ω, X j ω = V.est j) (hXm : ∀ i, Measurable (X i))
    (hY : AEStronglyMeasurable (fun ω => eval (fun i => X i ω) V.f) μ)
    (hm : ∀ j < V.box.size, ∫ ω, (X j ω - V.est j) ^ 2 ∂μ ≤ (V.u j : ℝ) ^ 2) :
    ∫ ω, (eval (fun i => X i ω) V.f - eval (fun j => ((V.est j : ℚ) : ℝ)) V.f) ^ 2 ∂μ ≤
      (V.claim : ℝ) ^ 2 := by
  refine (V.msq_le_rms hX hout hXm hY hm).trans (pow_le_pow_left₀ ?_ ?_ 2)
  · have h0 : (0 : ℚ) ≤ V.rms := le_trans (Finset.sum_nonneg fun j hj =>
      mul_nonneg (uncL_nonneg V.box V.f j) (V.hu j (Finset.mem_range.1 hj)).le) V.hsum
    exact_mod_cast h0
  · exact_mod_cast V.hclaim hi

/-- **Independent inputs, linear model**: when the certificate declares the inputs independent,
for pairwise independent random inputs that stay in their ranges, with variance at most `uᵢ²`,
the variance of the result is at most `u_c²`. -/
theorem VerifiedUncertainty.variance_le_of_linear (V : VerifiedUncertainty)
    (hi : V.independent = true) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ ω, InBox V.box (fun i => X i ω))
    (hout : ∀ j, V.box.size ≤ j → ∀ ω, X j ω = V.est j) (hXm : ∀ i, Measurable (X i))
    (hind : Set.Pairwise ↑(Finset.range V.box.size) fun i j => IndepFun (X i) (X j) μ)
    (hv : ∀ j < V.box.size, variance (X j) μ ≤ (V.u j : ℝ) ^ 2) :
    variance (fun ω => eval (fun i => X i ω) V.f) μ ≤ (V.claim : ℝ) ^ 2 := by
  obtain ⟨hp, hs⟩ := V.hlin hi
  have h := Uncertainty.variance_le_of_linear V.inBox hX hout hXm
    (fun j hj => slope_eq_const (hp j hj)) hind hv
  refine h.trans ?_
  have : ((∑ j ∈ Finset.range V.box.size, uncC V.box V.f j ^ 2 * V.u j ^ 2 : ℚ) : ℝ) ≤
      (V.claim : ℝ) ^ 2 := by exact_mod_cast hs
  push_cast at this
  exact this

/-- Validate a raw measurement uncertainty certificate. -/
def verifyUncertainty (c : UncertaintyLit) : Except String VerifiedUncertainty := do
  unless c.kind = "measurement-uncertainty" do
    throw s!"kind: expected \"measurement-uncertainty\", got \"{c.kind}\""
  let n := c.inputs.size
  if n = 0 then throw "inputs: none given"
  checkVector "uncertainty" #[c.uncertainty] 1
  let f ← parseFormula c.formula
  let name (j : ℕ) : String :=
    let s := (c.inputs.getD j default).name
    if s = "" then s!"inputs[{j}]" else s!"input {j} ({s})"
  for inp in c.inputs, j in [0:n] do
    checkVector (name j) #[inp.estimate, inp.uncertainty, inp.lo, inp.hi] 4
    unless inp.lo.toRat ≤ inp.estimate.toRat ∧ inp.estimate.toRat ≤ inp.hi.toRat do
      throw s!"{name j}: the estimate {showShort inp.estimate.toRat} is outside its range \
        [{showShort inp.lo.toRat}, {showShort inp.hi.toRat}]"
    unless 0 < inp.uncertainty.toRat do
      throw s!"{name j}: the standard uncertainty must be positive (an input known exactly is \
        a constant of the formula)"
  let box : Array (Interval ℚ) := c.inputs.map fun i => ⟨i.lo.toRat, i.hi.toRat⟩
  let est (j : ℕ) : ℚ := (c.inputs.getD j default).estimate.toRat
  let u (j : ℕ) : ℚ := (c.inputs.getD j default).uncertainty.toRat
  let claim := c.uncertainty.toRat
  for j in [0:n] do
    if (slope box j f).isNone then
      throw s!"{name j}: the formula has no slope range over the input ranges (a divisor range \
        contains 0, a square root or a logarithm reaches 0, or a table is read outside its \
        points)"
  let total := ∑ j ∈ Finset.range n, uncL box f j * u j
  let shares := (List.range n).map fun j => (j, uncL box f j * u j)
  let top := shares.foldl (fun b x => if b.2 < x.2 then x else b) (0, 0)
  if c.independent then
    for j in [0:n] do
      unless uncPoint (slope box j f) do
        let S := (slope box j f).getD ⟨0, 0⟩
        throw s!"independent: the GUM formula is exact only for a model that is linear over the \
          input ranges, but the sensitivity to {name j} ranges from {showShort S.lo} to \
          {showShort S.hi}. Leave \"independent\" out to use the bound valid for any \
          correlation"
  let gum := ∑ j ∈ Finset.range n, uncC box f j ^ 2 * u j ^ 2
  unless decide (total ≤ claim) || (c.independent && decide (0 ≤ claim ∧ gum ≤ claim ^ 2)) do
    if c.independent then
      throw s!"uncertainty: Σ cᵢ² uᵢ² = {showShort gum} exceeds the square of the claimed \
        {showShort claim}"
    throw s!"uncertainty: the bound valid for any correlation is Σ Lᵢ uᵢ = {showShort total}, \
      above the {showShort claim} claimed; the largest term comes from {name top.1} \
      ({showShort top.2}). If the inputs are independent and the model is linear, set \
      \"independent\": true"
  -- Build the proofs.
  if hest : ∀ j (h : j < box.size), box[j].lo ≤ est j ∧ est j ≤ box[j].hi then
  if hs : ∀ j < box.size, (slope box j f).isSome then
  if hu : ∀ j < box.size, 0 < u j then
  if hlin : c.independent = true → (∀ j < box.size, uncPoint (slope box j f) = true) ∧
      ∑ j ∈ Finset.range box.size, uncC box f j ^ 2 * u j ^ 2 ≤ claim ^ 2 then
  if hcl : c.independent = false → total ≤ claim then
    pure ⟨box, f, est, u, claim, hest, hs, hu, total, le_of_eq (by simp [total, box, n]),
      c.independent, hcl, hlin⟩
  else throw "uncertainty: the bound valid for any correlation is above the claim"
  else throw "independent: the check failed"
  else throw "inputs: a standard uncertainty is not positive"
  else throw "formula: an input has no slope range"
  else throw "inputs: an estimate is outside its range"

/-- Parse a JSON string and `verifyUncertainty` it. -/
def verifyUncertaintyJson (s : String) : Except String VerifiedUncertainty := do
  let j ← Json.parse s
  let c ← fromJson? (α := UncertaintyLit) j
  verifyUncertainty c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreFormulaUncertainty

open Englib.Run Englib.Cert

/-- Checks `measurement-uncertainty` certificates. -/
def checkUncertainty : KindCheck := .simple fun contents => do
  let V ← verifyUncertaintyJson contents
  let n := V.box.size
  let gum := ∑ j ∈ Finset.range n, uncC V.box V.f j ^ 2 * V.u j ^ 2
  let what := if V.independent then
      s!"independent inputs, linear model: variance at most {showShort V.claim}²" ++
        s!" (Σ cᵢ² uᵢ² = {showShort gum}); "
    else s!"any correlation: root mean square deviation at most {showShort V.rms}; "
  pure ("uncertainty-bounded", s!"  ({what}{n} inputs; ",
    ["the standard uncertainty of each input (calibration, repeated readings)",
      "the range each input cannot leave",
      if V.independent then "the independence of the inputs" else "nothing about correlations",
      "that the model describes the measurement"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "measurement-uncertainty", check := checkUncertainty,
    help :=
      "  kind = measurement-uncertainty: the uncertainty of a measurement result is at most\n" ++
      "                          the one claimed, from the uncertainties of its inputs\n" }]

end Englib.Cert.Kinds.CoreFormulaUncertainty
