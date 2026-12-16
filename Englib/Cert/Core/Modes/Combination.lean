/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Modes.Combination

/-!
# Modal combination certificates (JSON)

A `modal-combination` certificate gives the peaks of several quantities in each mode, a rule
(`"srss"` or `"cqc"`) and, for each quantity, claimed bounds of the combined value:

```json
{ "kind": "modal-combination", "rule": "cqc", "damping": {"num": 1, "den": 20},
  "frequencies": [{}, {}],
  "responses": [{"name": "base shear", "peaks": [{}, {}], "upper": {}, "lower": {}}] }
```

The combined value is irrational in general, so the claim is an interval. For CQC the checker
brackets each correlation `ρᵢⱼ` between exact rationals (`ModalCombination.rhoLo`, `rhoHi`) and
checks the claimed bounds against the resulting exact sums.

## Main definitions

* `Cert.ModalCombinationLit`, `Cert.VerifiedModalCombination`, `Cert.verifyModalCombinationJson`.

## Main statements

* `Cert.VerifiedModalCombination.mem`: each combined value lies between its claimed bounds.

## Tags

certificate, response spectrum, modal combination, SRSS, CQC, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open ModalCombination

/-- One combined quantity (raw). -/
structure ModalResponseLit where
  /-- Its name, for messages. -/
  name : Option String := none
  /-- Its peak in each mode (the signs matter for CQC). -/
  peaks : Array RatLit
  /-- Claimed upper bound of the combined value. -/
  upper : RatLit
  /-- Claimed lower bound (default 0). -/
  lower : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) modal combination certificate. -/
structure ModalCombinationLit where
  /-- Must be `"modal-combination"`. -/
  kind : String
  /-- `"srss"` or `"cqc"`. -/
  rule : String
  /-- Damping ratio of every mode (CQC only). -/
  damping : Option RatLit := none
  /-- Natural frequency of each mode (CQC only; any unit, only ratios matter). -/
  frequencies : Option (Array RatLit) := none
  /-- The quantities combined. -/
  responses : Array ModalResponseLit
  deriving FromJson, ToJson, Repr

/-- One quantity: name, peaks, claimed bounds. -/
structure ModalResponse where
  /-- Name. -/
  name : String
  /-- Peaks. -/
  peaks : List ℚ
  /-- Upper bound. -/
  upper : ℚ
  /-- Lower bound. -/
  lower : ℚ

/-- The frequencies as a function of the modes of a response (`0` past the end). -/
def freqOf (ω : List ℚ) (R : ModalResponse) : Fin R.peaks.length → ℚ := fun i => ω.getD i 0

/-- The peaks as a function of the modes. -/
def peaksOf (R : ModalResponse) : Fin R.peaks.length → ℚ := fun i => R.peaks.get i

/-- What the checker checks for one response. -/
def ResponseOK (cqc : Bool) (ζ : ℚ) (ω : List ℚ) (R : ModalResponse) : Prop :=
  if cqc then 0 < ζ ∧ (∀ i, 0 < freqOf ω R i) ∧ 0 ≤ R.upper ∧
      upperSum (loQ ζ (freqOf ω R)) (hiQ ζ (freqOf ω R)) (peaksOf R) ≤ R.upper ^ 2 ∧
      (R.lower ≤ 0 ∨ R.lower ^ 2 ≤ lowerSum (loQ ζ (freqOf ω R)) (hiQ ζ (freqOf ω R)) (peaksOf R))
  else 0 ≤ R.upper ∧ (∑ i, peaksOf R i ^ 2) ≤ R.upper ^ 2 ∧
      (R.lower ≤ 0 ∨ R.lower ^ 2 ≤ ∑ i, peaksOf R i ^ 2)

instance (cqc : Bool) (ζ : ℚ) (ω : List ℚ) (R : ModalResponse) :
    Decidable (ResponseOK cqc ζ ω R) := by
  unfold ResponseOK; split <;> infer_instance

/-- A verified modal combination certificate. -/
structure VerifiedModalCombination where
  /-- `true` for CQC, `false` for SRSS. -/
  cqc : Bool
  /-- Damping ratio (CQC). -/
  ζ : ℚ
  /-- Frequencies (CQC). -/
  ω : List ℚ
  /-- The quantities. -/
  responses : List ModalResponse
  /-- **Checked**. -/
  valid : ∀ R ∈ responses, ResponseOK cqc ζ ω R

namespace VerifiedModalCombination

variable (V : VerifiedModalCombination)

/-- The combined value of a quantity by the certificate's rule (a real number). -/
noncomputable def value (R : ModalResponse) : ℝ :=
  if V.cqc then √(cqcSq (V.ζ : ℝ) (fun i => (freqOf V.ω R i : ℝ)) fun i => (peaksOf R i : ℝ))
  else √(srssSq fun i => (peaksOf R i : ℝ))

/-- **Each combined value lies between its claimed bounds**: `lower ≤ value ≤ upper`. For CQC,
the correlations are Der Kiureghian's (`ModalCombination.rho`) with the certificate's damping
and frequencies. That the rule estimates the peak of the total response is not claimed. -/
theorem mem {R : ModalResponse} (hR : R ∈ V.responses) :
    (R.lower : ℝ) ≤ V.value R ∧ V.value R ≤ R.upper := by
  have h := V.valid R hR
  unfold ResponseOK at h
  unfold value
  split_ifs at h ⊢
  · exact ⟨le_sqrt_cqcSq h.1 h.2.1 h.2.2.2.2, sqrt_cqcSq_le h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
  · exact ⟨le_sqrt_srssSq h.2.2, sqrt_srssSq_le h.1 h.2.1⟩

end VerifiedModalCombination

/-- About `√q` (rounded down), for messages. -/
def sqrtText (q : ℚ) : String := showShort (sqrtBounds q).1

/-- Why a response fails (for messages). -/
def modalWhy (cqc : Bool) (ζ : ℚ) (ω : List ℚ) (j : Nat) (R : ModalResponse) : String :=
  let w := s!"responses[{j}]" ++ (if R.name.isEmpty then "" else s!" ({R.name})")
  if R.upper < 0 then s!"{w}: upper is negative" else
  if cqc then
    if ¬ ∀ i, 0 < freqOf ω R i then
      s!"{w}: {R.peaks.length} peaks but {ω.length} frequencies, or a frequency is not \
        positive"
    else
      let up := upperSum (loQ ζ (freqOf ω R)) (hiQ ζ (freqOf ω R)) (peaksOf R)
      let lo := lowerSum (loQ ζ (freqOf ω R)) (hiQ ζ (freqOf ω R)) (peaksOf R)
      if R.upper ^ 2 < up then
        s!"{w}: the CQC value can be up to about {sqrtText up}, above the claimed upper \
          {showShort R.upper}"
      else
        s!"{w}: the CQC value can be as low as about {sqrtText lo}, below the claimed \
          lower {showShort R.lower}"
  else
    let sq := ∑ i, peaksOf R i ^ 2
    if R.upper ^ 2 < sq then
      s!"{w}: the SRSS value is about {sqrtText sq}, above the claimed upper \
        {showShort R.upper}"
    else
      s!"{w}: the SRSS value is about {sqrtText sq}, below the claimed lower \
        {showShort R.lower}"

/-- Validate a raw modal combination certificate. -/
def verifyModalCombination (c : ModalCombinationLit) :
    Except String VerifiedModalCombination := do
  unless c.kind = "modal-combination" do
    throw s!"kind: expected \"modal-combination\", got \"{c.kind}\""
  let cqc ← match c.rule with
    | "cqc" => pure true
    | "srss" => pure false
    | r => throw s!"rule: expected \"srss\" or \"cqc\", got \"{r}\""
  let ζ ← if cqc then
      match c.damping with
      | some d =>
        if d.den = 0 then throw "damping: zero denominator"
        else if d.toRat ≤ 0 then throw "damping: must be positive"
        else pure d.toRat
      | none => throw "damping: needed by the CQC rule"
    else pure 0
  let freqs := c.frequencies.getD #[]
  if cqc ∧ freqs.isEmpty then throw "frequencies: needed by the CQC rule"
  checkVector "frequencies" freqs freqs.size
  for (f, i) in freqs.toList.zipIdx do
    unless 0 < f.toRat do throw s!"frequencies[{i}]: must be positive"
  if c.responses.isEmpty then throw "responses: none given"
  for (r, j) in c.responses.toList.zipIdx do
    checkVector s!"responses[{j}].peaks" r.peaks r.peaks.size
    checkVector s!"responses[{j}]" #[r.upper, r.lower.getD ⟨0, 1⟩] 2
    if cqc ∧ r.peaks.size ≠ freqs.size then
      throw s!"responses[{j}]: {r.peaks.size} peaks for {freqs.size} frequencies"
  let ω := freqs.toList.map RatLit.toRat
  let rs : List ModalResponse := c.responses.toList.map fun r =>
    ⟨r.name.getD "", r.peaks.toList.map RatLit.toRat, r.upper.toRat,
      (r.lower.getD ⟨0, 1⟩).toRat⟩
  if hv : ∀ R ∈ rs, ResponseOK cqc ζ ω R then pure ⟨cqc, ζ, ω, rs, hv⟩
  else
    match rs.zipIdx.find? fun (R, _) => ¬ decide (ResponseOK cqc ζ ω R) with
    | some (R, j) => throw (modalWhy cqc ζ ω j R)
    | none => throw "responses: a bound does not hold"

/-- Parse a JSON string and `verifyModalCombination` it. -/
def verifyModalCombinationJson (s : String) : Except String VerifiedModalCombination := do
  let j ← Json.parse s
  let c ← fromJson? (α := ModalCombinationLit) j
  verifyModalCombination c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreModesCombination

open Englib.Run Englib.Cert

/-- Checks `modal-combination` certificates. -/
def checkModalCombination : KindCheck := .simple fun contents => do
  let V ← verifyModalCombinationJson contents
  pure ("bounds-exact",
    s!"  ({V.responses.length} combined values by {if V.cqc then "CQC" else "SRSS"} lie \
      between their claimed bounds; ",
    ["the peak of each mode, from a response spectrum (checked elsewhere)",
      "that the rule estimates the peak of the total response (random vibration theory)"] ++
      (if V.cqc then ["one damping ratio for all modes; Der Kiureghian's (1981) correlation"]
       else ["the modes are well apart (SRSS ignores their correlation)"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "modal-combination", check := checkModalCombination }]

end Englib.Cert.Kinds.CoreModesCombination
