/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Electronics.Equivalence
import Englib.Electronics.ArithAdder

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

* `Cert.VerifiedLogicArithmetic.holds`, and `holds_exactly` when the two sides always differ
  by less than the modulus (then "modulo `M`" means "exactly").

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

/-- An adder claim (untrusted): the gates between the words `a`, `b` (and a carry in) and the
sum `s` (and a carry out) add, `s + 2^n · cout = a + b + cin`. Checked by an LRAT proof that
they give the same outputs as a ripple-carry adder built by the checker. -/
structure ArithAdderLit where
  /-- The first word, least significant bit first. -/
  a : Array String
  /-- The second word (as long as `a`). -/
  b : Array String
  /-- The carry in, if any. -/
  cin : Option String := none
  /-- The sum (as long as `a`). -/
  s : Array String
  /-- The carry out, if any. -/
  cout : Option String := none
  /-- The gate outputs between the inputs and the outputs (any order). -/
  cone : Array String
  /-- The multiple of `s + 2^n · cout − a − b − cin` subtracted (default 1). -/
  scale : Option Int := none
  /-- The LRAT proof that the cone and the ripple-carry adder agree, as text. -/
  proof : String
  deriving FromJson, ToJson

/-- A step (untrusted): replace the net by its gate, or by the rule if one is given; or use an
adder claim. -/
structure ArithStepLit where
  /-- The net replaced (not used with `adder`). -/
  net : Option String := none
  /-- The rule (left out: the net's gate). -/
  rule : Option ArithRuleLit := none
  /-- An adder claim, used instead of a net. -/
  adder : Option ArithAdderLit := none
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
  steps : List Netlist.Arith.Step2
  /-- **Proof**: the check. -/
  ok : Netlist.Arith.arithOk2 C lhs rhs M steps = true

/-- **The netlist computes the formula**: for every input and state, and any values on the
nets that obey every gate, `M` divides `left side − right side` (with `M = 0`: the two sides
are equal). -/
theorem VerifiedLogicArithmetic.holds (V : VerifiedLogicArithmetic) {x st w : ℕ → Bool}
    (hw : V.C.Consistent x st w) :
    (V.M : ℤ) ∣ (V.lhs.map (Netlist.Arith.Term.val w)).sum -
      (V.rhs.map (Netlist.Arith.Term.val w)).sum :=
  Netlist.Arith.arith2_sound V.ok hw

/-- **Exactly, when the values cannot reach the modulus**: if `exactOk` passes (the two sides
always differ by less than `M`), the formula holds exactly, not only modulo `M`. -/
theorem VerifiedLogicArithmetic.holds_exactly (V : VerifiedLogicArithmetic)
    (he : Netlist.Arith.exactOk V.lhs V.rhs V.M = true) {x st w : ℕ → Bool}
    (hw : V.C.Consistent x st w) :
    (V.lhs.map (Netlist.Arith.Term.val w)).sum = (V.rhs.map (Netlist.Arith.Term.val w)).sum :=
  Netlist.Arith.exact_of_dvd he (V.holds hw)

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
  let gateOf (what n : String) : Except String ℕ := do
    let i ← net what n
    unless C.base ≤ i do throw s!"{what}: {n} is not driven by a gate"
    pure (i - C.base)
  let steps ← c.steps.toList.mapM fun st => do
    match st.adder with
    | some ad => do
      let what := "steps, adder"
      let a ← ad.a.toList.mapM (net what)
      let b ← ad.b.toList.mapM (net what)
      let s ← ad.s.toList.mapM (net what)
      let cin ← ad.cin.mapM (net what)
      let cout ← ad.cout.mapM (net what)
      let cone ← ad.cone.toList.mapM (gateOf what)
      let proof ← (parseLRAT ad.proof).mapError (s!"{what}, proof: " ++ ·)
      let cl : Netlist.Arith.AdderClaim :=
        ⟨a, b, cin, s, cout, cone.mergeSort, ad.scale.getD 1, proof⟩
      pure (Netlist.Arith.Step2.adder cl)
    | none => do
    let some name := st.net | throw "steps: give a net or an adder"
    let y ← net "steps" name
    match st.rule with
    | none => pure (.base (y, none))
    | some r => do
      let what := s!"steps, rule for {name}"
      let poly ← r.poly.toList.mapM fun t => do
        let ns ← t.nets.toList.mapM (net what)
        pure (t.coeff, ns.foldl (fun m i => Netlist.Arith.munion m [i]) [])
      let leaves ← r.leaves.toList.mapM (net what)
      let cone ← r.cone.toList.mapM (gateOf what)
      let rule : Netlist.Arith.Rule :=
        { net := y, poly := Netlist.Arith.pnorm poly, leaves, cone := cone.mergeSort }
      pure (.base (y, some rule))
  let ga := C.gates.toArray
  for st in steps do
    match st with
    | .base (y, some rule) =>
      unless Netlist.Arith.ruleOk ga C.base rule do
        throw s!"steps: the rule for {names.getD y "?"} does not hold on its cone of gates"
    | .base (_, none) => pure ()
    | .adder cl =>
      let n := cl.s.length
      let first := names.getD (cl.s.headD 0) "?"
      let what := s!"steps, adder with sum from {first}"
      unless n > 0 && cl.a.length == n && cl.b.length == n do
        throw s!"{what}: a, b and s must have the same length, above 0"
      unless Netlist.Arith.copyOk C cl do
        throw s!"{what}: the cone is not closed (a gate reads a net that is neither an input of \
          the adder nor in the cone), or an output is not in the cone"
      unless Netlist.Arith.rcaOk n cl.cin.isSome cl.cout.isSome do
        throw s!"{what}: the reference ripple-carry adder of {n} bits fails its own check"
      unless Netlist.equivOk (Netlist.Arith.coneCircuit C cl)
          (Netlist.Arith.rca n cl.cin.isSome cl.cout.isSome) cl.proof do
        throw s!"{what}: the proof does not show that the cone and a ripple-carry adder give \
          the same outputs (the cone is not an adder, or the proof is for another formula)"
      unless Netlist.Arith.adderOk C M cl do
        throw s!"{what}: without a carry out the sum holds only modulo 2^{n}; the formula's \
          modulus must divide scale · 2^{n}"
  if h : Netlist.Arith.arithOk2 C lhs rhs M steps = true then
    pure { C, lhs, rhs, M, steps, ok := h }
  else
    let r := Netlist.Arith.reduce C (Netlist.Arith.pmod M
      (steps.foldl (Netlist.Arith.step2 C ga) (Netlist.Arith.specPoly lhs rhs)))
    let left := r.filter fun t => !decide ((M : ℤ) ∣ t.1)
    throw s!"the formula does not follow from the gates: after replacing every gate, \
      {left.length} terms remain (for example {left.take 3}); either the netlist does not \
      compute the formula, or the formula is written wrongly"

/-- Validate a `logic-arithmetic` certificate given as JSON text. -/
def verifyLogicArithmeticJson (s : String) : Except String VerifiedLogicArithmetic := do
  let j ← Json.parse s
  verifyLogicArithmetic (← fromJson? (α := LogicArithmeticLit) j)

end Englib.Cert
