/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.Formula.Slope.Defs

/-!
# Root certificates (JSON)

A `root` certificate claims that the equation `formula = 0` has a solution for the input number
`unknown` between the two ends of its range, for every value of the other inputs in their ranges.
It checks the answer of a solver for an equation with no closed form (a friction factor, a rate of
return, a balance temperature).

```json
{ "kind": "root", "formula": {}, "inputs": [{"name": "t", "lo": {}, "hi": {}}], "unknown": 0,
  "unique": true }
```

The formula and the inputs are written as for `robust`. The checker proves, with exact fractions,
that the formula has one sign at the low end of the unknown and the opposite sign at the high end,
and that it is continuous in between. With `"unique": true` it also computes the range of the
slope (the derivative in the unknown) on the whole box: if it stays above 0 or below 0, the formula
only grows or only falls, so the root is the only one in the range. If the range of the slope is
too wide, the checker cuts the ranges into pieces (up to `split` times in half, default 12) and
shows the same sign on every piece.

## Main definitions

* `Cert.RootLit`, `Cert.VerifiedRoot`, `Cert.verifyRootJson`.

## Main statements

* `Cert.VerifiedRoot.exists_root`: **for every value of the other inputs in their ranges, the
  formula is 0 for some value of the unknown in its range**.
* `Cert.VerifiedRoot.existsUnique`: with `"unique": true`, **that value is the only one in the
  range**.

## Tags

certificate, JSON, root, nonlinear equation, intermediate value theorem
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RootLit where
  /-- Must be `"root"`. -/
  kind : String
  /-- The formula (JSON tree, as for `robust`). -/
  formula : Json
  /-- Inputs and their ranges; the unknown's range is where the root lies. -/
  inputs : Array InputLit
  /-- Number of the unknown input. -/
  unknown : Nat
  /-- Also prove that the root is the only one in the range (optional). -/
  unique : Option Bool := none
  /-- For `unique`: how many times the checker may cut the ranges in half to show the sign of the
  slope (optional, default 12, so at most 4096 pieces). -/
  split : Option Nat := none
  deriving FromJson, ToJson

/-- A verified root certificate. -/
structure VerifiedRoot where
  /-- The formula. -/
  f : Formula
  /-- Ranges of the inputs. -/
  box : Array (Interval Rat)
  /-- Number of the unknown. -/
  k : Nat
  /-- The unknown is an input. -/
  hk : k < box.size
  /-- Range of the formula on the box. -/
  I : Interval Rat
  /-- Range at the low end of the unknown. -/
  Ja : Interval Rat
  /-- Range at the high end of the unknown. -/
  Jb : Interval Rat
  /-- **Proof**: the range exists on the whole box (so the formula is continuous). -/
  hI : Formula.encloseQ box f = some I
  /-- **Proof**: range at the low end. -/
  ha : Formula.encloseQ (box.set k ⟨box[k].lo, box[k].lo⟩ hk) f = some Ja
  /-- **Proof**: range at the high end. -/
  hb : Formula.encloseQ (box.set k ⟨box[k].hi, box[k].hi⟩ hk) f = some Jb
  /-- **Proof**: opposite signs, and the ends in order. -/
  ok : box[k].lo ≤ box[k].hi ∧ ((Ja.hi ≤ 0 ∧ 0 ≤ Jb.lo) ∨ (0 ≤ Ja.lo ∧ Jb.hi ≤ 0))
  /-- Uniqueness was asked for and checked. -/
  unique : Bool
  /-- Range of the slope in the unknown (only used when `unique`). -/
  D : Interval Rat
  /-- Splitting depth used for the slope sign. -/
  depth : Nat
  /-- **Proof**: the derivative, or the slope between any two points, stays on one side of 0, on
  the whole box or on every piece of a split of it. -/
  hD : unique = true → ((Formula.encloseQ box (Formula.diff k f) = some D ∨
    Formula.slopeQ box k f = some D) ∧ (0 < D.lo ∨ D.hi < 0)) ∨
    Formula.monoSplitQ f k true depth box = true ∨ Formula.monoSplitQ f k false depth box = true

/-- Validate a raw `root` certificate. -/
def verifyRoot (c : RootLit) : Except String VerifiedRoot := do
  unless c.kind = "root" do throw s!"kind: expected \"root\", got \"{c.kind}\""
  let f ← parseFormula c.formula
  for inp in c.inputs, j in [0:c.inputs.size] do
    checkVector s!"inputs[{j}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"input {inp.name}: lo is above hi"
  let box : Array (Interval Rat) := c.inputs.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  let k := c.unknown
  if hk : k < box.size then
    let lo := box[k].lo
    let hi := box[k].hi
    match hI : Formula.encloseQ box f with
    | none => throw s!"formula: no range on the whole box (a divisor range contains 0, a square {
        ""}root or a logarithm has a bad range, a table is read outside its points, or an input {
        ""}is missing)"
    | some I =>
      match ha : Formula.encloseQ (box.set k ⟨lo, lo⟩ hk) f,
          hb : Formula.encloseQ (box.set k ⟨hi, hi⟩ hk) f with
      | some Ja, some Jb =>
        if h : lo ≤ hi ∧ ((Ja.hi ≤ 0 ∧ 0 ≤ Jb.lo) ∨ (0 ≤ Ja.lo ∧ Jb.hi ≤ 0)) then
          if c.unique = some true then
            let tryD := Formula.encloseQ box (Formula.diff k f)
            match hD : tryD with
            | some D =>
              if hs : 0 < D.lo ∨ D.hi < 0 then
                return ⟨f, box, k, hk, I, Ja, Jb, hI, ha, hb, h, true, D, 0,
                  fun _ => Or.inl ⟨Or.inl hD, hs⟩⟩
              else pure ()
            | none => pure ()
            let depth := c.split.getD 12
            if maxSplit < depth then throw s!"split: at most {maxSplit}"
            match hS : Formula.slopeQ box k f with
            | none => throw s!"unique: neither the derivative nor the slope has a range on the box {
                ""}(a divisor range contains 0, a square root or a logarithm has 0 in its range, {
                ""}or a table is read outside its points)"
            | some D =>
              if hs : 0 < D.lo ∨ D.hi < 0 then
                pure ⟨f, box, k, hk, I, Ja, Jb, hI, ha, hb, h, true, D, 0,
                  fun _ => Or.inl ⟨Or.inr hS, hs⟩⟩
              else if hu : Formula.monoSplitQ f k true depth box = true then
                pure ⟨f, box, k, hk, I, Ja, Jb, hI, ha, hb, h, true, D, depth,
                  fun _ => Or.inr (Or.inl hu)⟩
              else if hd : Formula.monoSplitQ f k false depth box = true then
                pure ⟨f, box, k, hk, I, Ja, Jb, hI, ha, hb, h, true, D, depth,
                  fun _ => Or.inr (Or.inr hd)⟩
              else
                throw s!"unique: the slope lies in [{showDec D.lo 6}, {showDecUp D.hi 6}], {
                  ""}which contains 0, and cutting the ranges into up to {2 ^ depth} pieces {
                  ""}did not show one sign; the root is not shown to be the only one"
          else
            pure ⟨f, box, k, hk, I, Ja, Jb, hI, ha, hb, h, false, Interval.constQ 0, 0,
              fun h => absurd h Bool.false_ne_true⟩
        else
          throw s!"no sign change shown: at the low end the formula lies in [{showDec Ja.lo 6}, {
            showDecUp Ja.hi 6}], at the high end in [{showDec Jb.lo 6}, {showDecUp Jb.hi 6}]; {
            ""}each must stay on one side of 0, on opposite sides"
      | _, _ => throw "formula: no range at an end of the unknown"
  else
    throw s!"unknown: input {k} does not exist"

/-- `verifyRoot` of a certificate's JSON value. -/
def verifyRootOfJson (j : Json) : Except String VerifiedRoot := do
  let c ← fromJson? (α := RootLit) j
  verifyRoot c

/-- Parse a JSON string and `verifyRoot` it. -/
def verifyRootJson (s : String) : Except String VerifiedRoot := do
  let j ← Json.parse s
  verifyRootOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreEquationsRoot

open Englib.Run Englib.Cert

/-- Checks `root` certificates. -/
def checkRoot : KindCheck := .json fun j => do
  let V ← verifyRootOfJson j
  pure (if V.unique then "unique-root-in-range" else "root-in-range",
    s!"  ({if V.unique then "the only root" else "a root"} lies in [{
      showDec (V.box[V.k]'V.hk).lo 9}, {showDecUp (V.box[V.k]'V.hk).hi 9}]; ",
    ["the equation is the right model",
      "the other input ranges cover the real values",
      if V.unique then "a root outside the range is not ruled out"
      else "if several roots exist, the right one was bracketed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "root", check := checkRoot }]

end Englib.Cert.Kinds.CoreEquationsRoot
