/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Equivalence
public import Englib.Electronics.ArithAdder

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

@[expose] public section

open Englib.Run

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
  deriving ToJson

instance : FromJson ArithTermLit where
  fromJson? j := do
    pure { coeff := ← getOpt j "coeff" none, words := ← getOpt j "words" #[] }

/-- A term of a rule's polynomial (untrusted): a constant times a product of nets. -/
structure ArithPolyTermLit where
  /-- The constant. -/
  coeff : Int
  /-- The nets multiplied together (none: the term is the constant). -/
  nets : Array String := #[]
  deriving ToJson

instance : FromJson ArithPolyTermLit where
  fromJson? j := do
    pure { coeff := ← j.getObjValAs? _ "coeff", nets := ← getOpt j "nets" #[] }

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
  deriving ToJson

instance : FromJson LogicArithmeticLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", source := ← getOpt j "source" none
           netlist := ← j.getObjValAs? _ "netlist", lhs := ← j.getObjValAs? _ "lhs"
           rhs := ← j.getObjValAs? _ "rhs", modulusBits := ← getOpt j "modulusBits" none
           steps := ← getOpt j "steps" #[] }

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

/-- Items joined as in a sentence: `x`, `x and y`, `x, y and z`. -/
def andList : List String → String
  | [] => ""
  | [x] => x
  | xs => s!"{", ".intercalate xs.dropLast} and {xs.getLast!}"

/-- A word as text: `a` when its nets are `a[0], a[1], …` in order, else its first and last
net (`t3…t9`). -/
def wordText (names : Array String) (W : Netlist.Arith.Word) : String :=
  let parts := W.nets.map fun i => splitBit (names.getD i "?")
  match parts.head? with
  | some (base, _) =>
    if parts.zipIdx.all (fun ((b, j), k) => b == base && j == some k) then base
    else match W.nets.head?, W.nets.getLast? with
      | some a, some b =>
        if a == b then names.getD a "?" else s!"{names.getD a "?"}…{names.getD b "?"}"
      | _, _ => "(no bits)"
  | none => "(no bits)"

/-- Why a rule fails, in words: the first cone gate that reads an unknown net, or the first
values of the leaves for which the polynomial and the net differ. -/
def ruleFailure (C : Netlist.Circuit) (names : Array String) (r : Netlist.Arith.Rule) : String :=
  let ga := C.gates.toArray
  let nm (i : ℕ) := names.getD i "?"
  match Netlist.Arith.coneKnown ga C.base r.leaves r.cone with
  | none => "its cone is not closed: a gate in it reads a net that is neither a leaf nor an \
      earlier gate of the cone"
  | some known =>
    if !known.contains r.net then s!"the net {nm r.net} is not in its cone"
    else match r.poly.find? (fun t => !t.2.all known.contains) with
    | some t => s!"its polynomial uses {t.2.map nm}, which is not in its cone"
    | none =>
      let bad := (Netlist.Circuit.allBits r.leaves.length).find? fun bits =>
        let v := Netlist.Arith.coneEval ga C.base r.leaves bits r.cone
        Netlist.Arith.pval v r.poly != Netlist.Arith.bv (v r.net)
      match bad with
      | none => "it fails"
      | some bits =>
        let v := Netlist.Arith.coneEval ga C.base r.leaves bits r.cone
        let leaves := (r.leaves.zip bits).map fun (i, b) => s!"{nm i} = {if b then 1 else 0}"
        s!"when {andList leaves}, the gates give {nm r.net} = {Netlist.Arith.bv (v r.net)} \
          but the rule says {Netlist.Arith.pval v r.poly}"

/-- An input for which the formula is false, found from what is left after the rewriting:
take a term with the fewest nets, set those nets to 1 and every other input to 0. Only that
term then counts, and its coefficient is not a multiple of `M`, so the two sides differ. The
netlist is simulated on that input to give the values of the words and the wrong output
bits. `none` if the leftover still has nets driven by gates (it should not). -/
def arithCounterexample (C : Netlist.Circuit) (names : Array String)
    (lhs rhs : List Netlist.Arith.Term) (M : ℕ) (left : Netlist.Arith.Poly) : Option String :=
  match (left.mergeSort fun a b => a.2.length ≤ b.2.length).head? with
  | none => none
  | some t =>
    if !t.2.all (· < C.base) then none else
    let x := (List.range C.nIn).map fun i => t.2.contains i
    let st := (List.range C.nFF).map fun j => t.2.contains (C.nIn + j)
    let a := C.fill x st
    let w : ℕ → Bool := (a.getD · false)
    let L := (lhs.map (Netlist.Arith.Term.val w)).sum
    let R := (rhs.map (Netlist.Arith.Term.val w)).sum
    if decide ((M : ℤ) ∣ L - R) then none else
    let ins := onesText ((List.range C.nIn).map (names.getD · "?")) x
    let words := ((lhs ++ rhs).flatMap (·.words)).foldl (fun acc W =>
      let txt := s!"{wordText names W} = {W.val w}"
      if W.nets.all (· < C.nIn) || acc.contains txt then acc else acc ++ [txt]) []
    let gives := if words.isEmpty then "" else s!" the netlist gives {andList words}, so"
    let modText := if M = 0 then "" else s!" (and not even modulo {M})"
    let wrong := match lhs with
      | [⟨1, [W]⟩] =>
        if W.signed then "" else
        let n := W.nets.length
        let want := R % (2 ^ n : ℤ)
        let bad := (W.nets.zipIdx).filterMap fun (i, k) =>
          let should := want / 2 ^ k % 2 == 1
          if w i != should then
            some s!"{names.getD i "?"} = {if w i then 1 else 0} (should be \
              {if should then 1 else 0})"
          else none
        if bad.isEmpty then "" else s!" Wrong output bits: {", ".intercalate bad}."
      | _ => ""
    some s!"the formula is false when {ins}:{gives} the left side is {L} but the right side \
      is {R}{modText}.{wrong}"

/-- Bits from a number, least significant first. -/
def numBits (v n : ℕ) : List Bool := (List.range n).map fun k => v / 2 ^ k % 2 == 1

/-- An input for which an adder claim's gates do not add, found by simulation: every input
when there are at most `exhaustiveBits` of them, else `tries` inputs from a fixed
pseudo-random sequence (a linear congruential generator; the constants are Knuth's MMIX
ones). Returns the claim's words and the wrong sum bits, or `none` if no input was found. -/
def adderMismatch (C : Netlist.Circuit) (names : Array String) (cl : Netlist.Arith.AdderClaim)
    (exhaustiveBits tries : ℕ) : Option String :=
  let L := Netlist.Arith.coneCircuit C cl
  let n := cl.s.length
  let k := L.nIn
  let mul : ℕ := 6364136223846793005
  let inc : ℕ := 1442695040888963407
  let seeds : List ℕ := if k ≤ exhaustiveBits then List.range (2 ^ k)
    else ((List.range tries).foldl (fun (acc : List ℕ × ℕ) _ =>
      let nx := (acc.2 * mul + inc) % 2 ^ 64
      (acc.1 ++ [nx % 2 ^ k], nx)) ([], 1)).1
  let check (v : ℕ) : Option String :=
    let x := numBits v k
    let a := L.fill x []
    let got := L.outs.map (a.getD · false)
    let av := (List.range n).foldl (fun s i => s + (if x.getD i false then 2 ^ i else 0)) 0
    let bv := (List.range n).foldl (fun s i => s + (if x.getD (n + i) false then 2 ^ i else 0)) 0
    let ci := if cl.cin.isSome && x.getD (2 * n) false then 1 else 0
    let want := numBits (av + bv + ci) (n + 1)
    let bad := (cl.outs.zip (got.zip want)).filterMap fun (o, g, w) =>
      if g != w then some s!"{names.getD o "?"} = {if g then 1 else 0} (should be \
        {if w then 1 else 0})" else none
    if bad.isEmpty then none else
      let cinText := if cl.cin.isSome then s!", carry in {ci}" else ""
      some s!"for {wordText names ⟨cl.a, false⟩} = {av} and {wordText names ⟨cl.b, false⟩} = \
        {bv}{cinText}, the sum should be {av + bv + ci}, but the gates give \
        {", ".intercalate bad}"
  seeds.findSome? check

/-- Inputs of an adder claim tried one by one when there are at most this many. -/
def adderExhaustiveBits : ℕ := 16

/-- Pseudo-random inputs tried on larger adder claims. -/
def adderTries : ℕ := 4096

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
        throw s!"steps: the rule for {names.getD y "?"} is wrong: \
          {ruleFailure C names rule}"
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
        match adderMismatch C names cl adderExhaustiveBits adderTries with
        | some why => throw s!"{what}: these gates do not add: {why}"
        | none => throw s!"{what}: the proof is wrong: it does not show that these gates add. \
            Yet none of {adderTries} tested inputs gives a wrong sum, so the proof may be made \
            for other gates"
      unless Netlist.Arith.adderOk C M cl do
        throw s!"{what}: without a carry out the sum holds only modulo 2^{n}; the formula's \
          modulus must divide scale · 2^{n}"
  if h : Netlist.Arith.arithOk2 C lhs rhs M steps = true then
    pure { C, lhs, rhs, M, steps, ok := h }
  else
    let r := Netlist.Arith.reduce C (Netlist.Arith.pmod M
      (steps.foldl (Netlist.Arith.step2 C ga) (Netlist.Arith.specPoly lhs rhs)))
    let left := r.filter fun t => !decide ((M : ℤ) ∣ t.1)
    match arithCounterexample C names lhs rhs M left with
    | some why => throw why
    | none =>
      let show1 (t : ℤ × List ℕ) := s!"{t.1}·{t.2.map (names.getD · "?")}"
      throw s!"the formula does not follow from the gates: after replacing every gate, \
        {left.length} terms are left (for example {(left.take 3).map show1}). Either the \
        netlist does not compute the formula, or the formula is written wrongly"

/-- Validate a `logic-arithmetic` certificate given as JSON text. -/
def verifyLogicArithmeticJson (s : String) : Except String VerifiedLogicArithmetic := do
  let j ← Json.parse s
  verifyLogicArithmetic (← fromJson? (α := LogicArithmeticLit) j)

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsArithmetic

open Englib.Run Englib.Cert

/-- Checks `logic-arithmetic` certificates. -/
def checkLogicArithmetic : KindCheck := .custom fun kind contents report => do
  match verifyLogicArithmeticJson contents with
  | .ok V =>
    let evidence := ["the netlist was read correctly from the design (the extraction \
        step)",
      "the formula says what the design should do (its specification)",
      "timing, voltage levels and loading are not checked"]
    let modText := if V.M = 0 then "exactly"
      else if Netlist.Arith.exactOk V.lhs V.rhs V.M then
        s!"exactly (it holds modulo {V.M}, and the two sides always differ by less than \
          that)"
      else s!"modulo {V.M}"
    report true [("kind", kind), ("verdict", "computes the formula"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.C.gates.length} gates, {V.C.nIn} inputs: the formula holds {modText} " ++
        s!"for every input, by algebra; evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "logic-arithmetic", check := checkLogicArithmetic }]

end Englib.Cert.Kinds.ElectronicsArithmetic
