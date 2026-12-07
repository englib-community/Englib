/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Electronics.Equivalence
import Englib.Electronics.Arithmetic

/-!
# Logic-arithmetic certificates (JSON)

A `logic-arithmetic` certificate gives a netlist and a formula over words of its nets: for
example that the 24 output bits `p` of a 12 × 12 multiplier are the product of the input words
`a` and `b`. The checker proves the formula by algebra (`Netlist.Arith.arith_sound`); no
proof from a solver is needed.

```json
{ "kind": "logic-arithmetic",
  "netlist": {"inputs": ["a[0]", "a[1]", "b[0]", "b[1]"], "outputs": ["p[0]", …],
              "gates": […]},
  "lhs": [{"coeff": 1, "words": [{"nets": ["p[0]", "p[1]", "p[2]", "p[3]"]}]}],
  "rhs": [{"coeff": 1, "words": [{"nets": ["a[0]", "a[1]"]}, {"nets": ["b[0]", "b[1]"]}]}],
  "modulusBits": 4 }
```

Each side is a sum of terms; a term is an integer `coeff` times a product of words. A word
lists its nets, least significant bit first; with `"signed": true` it is read in two's
complement. With `modulusBits` = `n`, the formula is claimed modulo `2^n` (an adder or
multiplier that keeps only `n` bits); without it, exactly.

## Main definitions

* `Cert.LogicArithmeticLit`, `Cert.VerifiedLogicArithmetic`, `Cert.verifyLogicArithmeticJson`.

## Main statements

* `Cert.VerifiedLogicArithmetic.holds`.

## Tags

certificate, JSON, multiplier verification, algebraic verification
-/

open Lean

namespace Englib.Cert

/-- A word of bits (untrusted). -/
structure WordLit where
  /-- The nets, least significant bit first. -/
  nets : Array String
  /-- Two's complement (default: unsigned). -/
  signed : Option Bool := none
  deriving FromJson, ToJson

/-- A term (untrusted): a constant times a product of words. -/
structure ArithTermLit where
  /-- The constant (default 1). -/
  coeff : Option Int := none
  /-- The words multiplied together (none: the term is the constant). -/
  words : Array WordLit := #[]
  deriving FromJson, ToJson

/-- A term of a rule's polynomial (untrusted): a constant times a product of nets. -/
structure ArithPolyTermLit where
  /-- The constant. -/
  coeff : Int
  /-- The nets multiplied together (none: the term is the constant). -/
  nets : Array String := #[]
  deriving FromJson, ToJson

/-- A rule (untrusted): the net equals the polynomial, on the cone of gates between the
leaves and the nets named. Checked by trying every value of the leaves. -/
structure ArithRuleLit where
  /-- The polynomial, a sum of terms. -/
  poly : Array ArithPolyTermLit
  /-- The nets the cone starts from. -/
  leaves : Array String
  /-- The gate outputs of the cone (any order). -/
  cone : Array String
  deriving FromJson, ToJson

/-- A step (untrusted): replace the net by its gate, or by the rule if one is given. -/
structure ArithStepLit where
  /-- The net replaced. -/
  net : String
  /-- The rule (left out: the net's gate). -/
  rule : Option ArithRuleLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure LogicArithmeticLit where
  /-- Must be `"logic-arithmetic"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The netlist. -/
  netlist : NetlistLit
  /-- The left side of the formula: a sum of terms. -/
  lhs : Array ArithTermLit
  /-- The right side of the formula: a sum of terms. -/
  rhs : Array ArithTermLit
  /-- The formula holds modulo `2^modulusBits` (left out: exactly). -/
  modulusBits : Option ℕ := none
  /-- The order in which nets are replaced, with rules (for example one per full adder); they
  make the check fast on large designs. Left out: every gate from the last to the first. -/
  steps : Array ArithStepLit := #[]
  deriving FromJson, ToJson

/-- A checked certificate. -/
structure VerifiedLogicArithmetic where
  /-- The netlist. -/
  C : Netlist.Circuit
  /-- The left side. -/
  lhs : List Netlist.Arith.Term
  /-- The right side. -/
  rhs : List Netlist.Arith.Term
  /-- The modulus (0: exact). -/
  M : ℕ
  /-- The steps. -/
  steps : List (ℕ × Option Netlist.Arith.Rule)
  /-- **Proof**: the check. -/
  ok : Netlist.Arith.arithOk C lhs rhs M steps = true

/-- **The netlist computes the formula**: for every input and state, and any values on the
nets that obey every gate, `M` divides `left side − right side` (with `M = 0`: the two sides
are equal). -/
theorem VerifiedLogicArithmetic.holds (V : VerifiedLogicArithmetic) {x st w : ℕ → Bool}
    (hw : V.C.Consistent x st w) :
    (V.M : ℤ) ∣ (V.lhs.map (Netlist.Arith.Term.val w)).sum -
      (V.rhs.map (Netlist.Arith.Term.val w)).sum :=
  Netlist.Arith.arith_sound V.ok hw

/-- Validate a raw `logic-arithmetic` certificate. -/
def verifyLogicArithmetic (c : LogicArithmeticLit) : Except String VerifiedLogicArithmetic := do
  unless c.kind = "logic-arithmetic" do
    throw s!"kind: expected \"logic-arithmetic\", got \"{c.kind}\""
  let (C, names, _) ← readNetlist c.netlist.inputs c.netlist.outputs c.netlist.gates
    (c.netlist.flipFlops.getD #[])
  let num : Std.HashMap String ℕ := names.zipIdx.foldl (fun m e => m.insert e.1 e.2) {}
  let term (side : String) (t : ArithTermLit) : Except String Netlist.Arith.Term := do
    let words ← t.words.toList.mapM fun W => do
      let nets ← W.nets.toList.mapM fun n => match num[n]? with
        | some i => pure i
        | none => throw s!"{side}: the netlist has no net {n}"
      pure { nets, signed := W.signed.getD false : Netlist.Arith.Word }
    pure { coeff := t.coeff.getD 1, words }
  let lhs ← c.lhs.toList.mapM (term "lhs")
  let rhs ← c.rhs.toList.mapM (term "rhs")
  let M := match c.modulusBits with
    | some n => 2 ^ n
    | none => 0
  let net (what n : String) : Except String ℕ := match num[n]? with
    | some i => pure i
    | none => throw s!"{what}: the netlist has no net {n}"
  let steps ← c.steps.toList.mapM fun st => do
    let y ← net "steps" st.net
    match st.rule with
    | none => pure (y, none)
    | some r => do
      let what := s!"steps, rule for {st.net}"
      let poly ← r.poly.toList.mapM fun t => do
        let ns ← t.nets.toList.mapM (net what)
        pure (t.coeff, ns.foldl (fun m i => Netlist.Arith.munion m [i]) [])
      let leaves ← r.leaves.toList.mapM (net what)
      let cone ← r.cone.toList.mapM fun n => do
        let i ← net what n
        unless C.base ≤ i do throw s!"{what}: {n} is not driven by a gate"
        pure (i - C.base)
      let rule : Netlist.Arith.Rule :=
        { net := y, poly := Netlist.Arith.pnorm poly, leaves, cone := cone.mergeSort }
      pure (y, some rule)
  let ga := C.gates.toArray
  if let some (y, _) := steps.find? fun s => match s.2 with
      | some rule => !Netlist.Arith.ruleOk ga C.base rule
      | none => false then
    throw s!"steps: the rule for {names.getD y "?"} does not hold on its cone of gates"
  if h : Netlist.Arith.arithOk C lhs rhs M steps = true then
    pure { C, lhs, rhs, M, steps, ok := h }
  else
    let r := Netlist.Arith.reduce C (Netlist.Arith.pmod M
      (steps.foldl (Netlist.Arith.step C ga) (Netlist.Arith.specPoly lhs rhs)))
    let left := r.filter fun t => !decide ((M : ℤ) ∣ t.1)
    throw s!"the formula does not follow from the gates: after replacing every gate, \
      {left.length} terms remain (for example {left.take 3}); either the netlist does not \
      compute the formula, or the formula is written wrongly"

/-- Validate a `logic-arithmetic` certificate given as JSON text. -/
def verifyLogicArithmeticJson (s : String) : Except String VerifiedLogicArithmetic := do
  let j ← Json.parse s
  verifyLogicArithmetic (← fromJson? (α := LogicArithmeticLit) j)

end Englib.Cert
