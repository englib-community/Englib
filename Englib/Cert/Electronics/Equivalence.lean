/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Netlist
public import Englib.Electronics.SeqEquivalence
public import Std.Tactic.BVDecide.LRAT.Parser

/-!
# Logic-equivalence certificates (JSON)

A `logic-equivalence` certificate gives two netlists (for example a design before and after
synthesis, or a design and a reference) and an LRAT proof from a SAT solver. The checker builds
the miter of the two netlists itself and checks the proof with Lean's verified LRAT checker. It
then proves that the two netlists give the same outputs and the same next state for every
input and state.

```json
{ "kind": "logic-equivalence",
  "left":  {"inputs": ["a", "b"], "outputs": ["y"],
            "gates": [{"id": "g1", "type": "nand", "inputs": ["a", "b"], "output": "y"}]},
  "right": {"inputs": ["a", "b"], "outputs": ["y"],
            "gates": [{"id": "h1", "type": "and", "inputs": ["a", "b"], "output": "t"},
                      {"id": "h2", "type": "not", "inputs": ["t"], "output": "y"}]},
  "proof": "…LRAT text…" }
```

The two netlists must have the same inputs, matched by name. Outputs are matched by name when
both netlists use the same output names, else in their order; flip-flops by `id` when both use
the same ids, else in their order (`alignNetlist`).

**After reset.** With `depth` (a number `k`) and `stepProof`, the claim changes: the two
netlists, started from their reset states (the `init` of each flip-flop), give the same outputs
at every clock step, for every input sequence. The flip-flops need not match: the two may
store their state differently. `proof` is then the base of k-induction (no difference in the
first `k` steps after reset) and `stepProof` the step (`k` steps that agree are followed by one
that agrees), see `Netlist.seq_equivalent`.

## Main definitions

* `Cert.LogicEquivalenceLit`, `Cert.VerifiedLogicEquivalence`, `Cert.VerifiedSeqEquivalence`,
  `Cert.verifyLogicEquivalenceJson`.
* `Cert.parseLRAT`: the LRAT text format.

## Main statements

* `Cert.VerifiedLogicEquivalence.equivalent`, `Cert.VerifiedSeqEquivalence.equivalent`.

## Tags

certificate, JSON, equivalence checking, SAT, LRAT
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A netlist (untrusted): the parts of a `logic-schematic` certificate. -/
structure NetlistLit where
  /-- The input nets. -/
  inputs : Array String
  /-- The output nets. -/
  outputs : Array String
  /-- The gates. -/
  gates : Array LogicGateLit
  /-- The D flip-flops (none if left out). -/
  flipFlops : Option (Array FlipFlopLit) := none
  deriving FromJson, ToJson

/-- A literal of an invariant clause (untrusted): a net of one netlist and a value. -/
structure InvLitLit where
  /-- `"left"` or `"right"`. -/
  side : String
  /-- The net's name. -/
  net : String
  /-- 0 or 1. -/
  value : ℕ
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure LogicEquivalenceLit where
  /-- Must be `"logic-equivalence"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The first netlist. -/
  left : NetlistLit
  /-- The second netlist. -/
  right : NetlistLit
  /-- The LRAT proof that the miter has no solution, as text; after reset, the base proof. -/
  proof : String
  /-- After reset: the depth `k` of k-induction. Left out: the two are compared state by
  state, with the flip-flops matched. -/
  depth : Option ℕ := none
  /-- After reset: the LRAT proof of the step. -/
  stepProof : Option String := none
  /-- After reset, optional: an invariant, as clauses (each a list of literals; a clause holds
  when one of its nets has its value). It must hold at reset and stay true at each step; it
  lets the step leave out states that are never reached. -/
  invariant : Option (Array (Array InvLitLit)) := none
  deriving FromJson, ToJson

/-- A checked certificate. -/
structure VerifiedLogicEquivalence where
  /-- The first netlist. -/
  L : Netlist.Circuit
  /-- The second netlist. -/
  R : Netlist.Circuit
  /-- The proof. -/
  proof : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- **Proof**: the check. -/
  ok : Netlist.equivOk L R proof = true

/-- **The two netlists do the same**: for every input and state, and any values on the nets
that obey every gate of each, the outputs and the next state agree. -/
theorem VerifiedLogicEquivalence.equivalent (V : VerifiedLogicEquivalence) {x st wL wR : ℕ → Bool}
    (hL : V.L.Consistent x st wL) (hR : V.R.Consistent x st wR) :
    (V.L.outs ++ V.L.ffD).map wL = (V.R.outs ++ V.R.ffD).map wR :=
  Netlist.equivalent V.ok hL hR

/-- A checked certificate after reset (k-induction). -/
structure VerifiedSeqEquivalence where
  /-- The first netlist. -/
  L : Netlist.Circuit
  /-- The second netlist. -/
  R : Netlist.Circuit
  /-- The depth of k-induction. -/
  k : ℕ
  /-- The reset states of the two netlists. -/
  reset : List Bool × List Bool
  /-- The invariant (empty for plain k-induction). -/
  inv : List Netlist.InvClause
  /-- The base proof. -/
  pb : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- The step proof. -/
  ps : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- **Proof**: the two checks. -/
  ok : Netlist.seqOk L R k reset inv pb ps = true

/-- **The two netlists do the same after reset**: for every input sequence, runs started in
the reset states give the same outputs at every clock step (and the invariant holds). -/
theorem VerifiedSeqEquivalence.equivalent (V : VerifiedSeqEquivalence) {x wL wR : ℕ → ℕ → Bool}
    (hL : V.L.Steps x wL) (hR : V.R.Steps x wR)
    (h0L : ∀ j < V.L.nFF, wL 0 (V.L.nIn + j) = V.reset.1.getD j false)
    (h0R : ∀ j < V.R.nFF, wR 0 (V.R.nIn + j) = V.reset.2.getD j false) :
    ∀ t, V.L.outs.map (wL t) = V.R.outs.map (wR t) :=
  fun t => (Netlist.seq_equivalent V.ok hL hR h0L h0R t).1

/-- Read an LRAT proof, in the text or the binary format, with the parser that comes with Lean
(compiled, so fast on large proofs). -/
def parseLRAT (text : String) : Except String (Array Std.Tactic.BVDecide.LRAT.IntAction) :=
  Std.Tactic.BVDecide.LRAT.parseLRATProof text.toUTF8

/-- The same names, each once, in any order. -/
def sameNames (a b : Array String) : Bool :=
  a.size == b.size && a.all b.contains && b.all a.contains &&
    a.toList.Nodup

/-- The right netlist with its inputs, outputs and flip-flops put in the left one's order:
inputs by name (they must have the same names); outputs by name when both have the same output
names, else unchanged; flip-flops by `id` when both have the same ids, else unchanged. -/
def alignNetlist (l r : NetlistLit) : Except String NetlistLit := do
  unless sameNames l.inputs r.inputs do
    throw s!"the two netlists must have the same inputs (by name): {l.inputs} and {r.inputs}"
  let outputs := if sameNames l.outputs r.outputs then l.outputs else r.outputs
  let lf := l.flipFlops.getD #[]
  let rf := r.flipFlops.getD #[]
  let flipFlops :=
    if !rf.isEmpty && sameNames (lf.map (·.id)) (rf.map (·.id)) then
      some (lf.filterMap fun f => rf.find? (·.id = f.id))
    else r.flipFlops
  pure { r with inputs := l.inputs, outputs, flipFlops }

/-- The reset state of a netlist: the `init` of each flip-flop. -/
def resetBits (what : String) (ffs : Array FlipFlopLit) : Except String (List Bool) :=
  ffs.toList.mapM fun f => match f.init with
    | some 0 => pure false
    | some 1 => pure true
    | some v => throw s!"{what}, flip-flop {f.id}: init must be 0 or 1, not {v}"
    | none => throw s!"{what}, flip-flop {f.id}: give its value after reset (init), needed \
        to compare after reset"

/-- Test inputs of `k` bits: all of them when `k ≤ exhaustiveBits`, else `tries` from a fixed
pseudo-random sequence (a linear congruential generator with Knuth's MMIX constants). Used only
to explain a refusal, never to accept. -/
def testInputs (k exhaustiveBits tries : ℕ) : List (List Bool) :=
  let toBits (v : ℕ) := (List.range k).map fun i => v / 2 ^ i % 2 == 1
  if k ≤ exhaustiveBits then (List.range (2 ^ k)).map toBits
  else
    let mul : ℕ := 6364136223846793005
    let inc : ℕ := 1442695040888963407
    let next (x : ℕ) : ℕ := (x * mul + inc) % 2 ^ 64
    -- one draw gives 32 good bits (the high half); take as many draws as `k` needs
    let draws := k / 32 + 1
    ((List.range tries).foldl (fun (acc : List (List Bool) × ℕ) _ =>
      let (bits, x) := (List.range draws).foldl (fun (p : List Bool × ℕ) _ =>
        let y := next p.2
        (p.1 ++ (List.range 32).map (fun i => y / 2 ^ (32 + i) % 2 == 1), y)) ([], acc.2)
      (acc.1 ++ [bits.take k], x)) ([], 1)).1

/-- Inputs tried one by one, to explain a refusal, when there are at most this many. -/
def explainExhaustiveBits : ℕ := 16

/-- Pseudo-random inputs (or input sequences) tried, to explain a refusal, otherwise. -/
def explainTries : ℕ := 4096

/-- The outputs (by name) on which two lists of values differ, in words. -/
def outputsDiffer (names : List String) (l r : List Bool) : List String :=
  let bit (b : Bool) := if b then "1" else "0"
  ((names.zip (l.zip r))).filterMap fun (n, a, b) =>
    if a != b then some s!"{n} is {bit a} on the left but {bit b} on the right" else none

/-- Why two netlists are not shown equal, found by simulation: an input (and state) for which
their outputs or next states differ, or a note that none was found. -/
def combDifference (L R : Netlist.Circuit) (namesL : Array String) : String := Id.run do
  let ins := (List.range L.nIn).map (namesL.getD · "?")
  let sts := (List.range L.nFF).map fun j => s!"state bit {j}"
  let outN := L.outs.map (namesL.getD · "?")
  for bits in testInputs (L.nIn + L.nFF) explainExhaustiveBits explainTries do
    let x := bits.take L.nIn
    let st := bits.drop L.nIn
    let a := L.fill x st
    let b := R.fill x st
    let lo := (L.outs ++ L.ffD).map (a.getD · false)
    let ro := (R.outs ++ R.ffD).map (b.getD · false)
    if lo != ro then
      let why := outputsDiffer (outN ++ (List.range L.nFF).map fun j => s!"next state bit {j}")
        lo ro
      return s!"the two netlists are not the same: with {onesText (ins ++ sts) bits}, \
        {sentenceList why}"
  return s!"the proof is wrong: it does not show that the netlists always agree. Yet none of \
    {explainTries} tested inputs makes them differ, so the proof may be made for other netlists"

/-- States explored, at most, when looking for the shortest input sequence that shows a
problem. -/
def explainStates : ℕ := 4096

/-- Input sequences as text, with equal steps that follow each other put together:
`steps 1 to 10: en = 1; step 11: en = 0`. -/
def stepsText (ins : List String) (xs : List (List Bool)) : String :=
  let texts := xs.map (onesText ins)
  let groups := texts.foldl (fun (acc : List (String × ℕ × ℕ)) t =>
    match acc.getLast? with
    | some (u, a, b) =>
      if u == t then acc.dropLast ++ [(u, a, b + 1)] else acc ++ [(t, b + 1, b + 1)]
    | none => [(t, 1, 1)]) []
  "; ".intercalate (groups.map fun (t, a, b) =>
    if a == b then s!"step {a}: {t}" else s!"steps {a} to {b}: {t}")

/-- The shortest input sequence (at most `maxSteps` steps) for which `step` reports a problem,
by exploring the states breadth first from `init` (each state once, at most `explainStates`).
`step` gives the problem at this step, if any, and the next state. -/
def shortestProblem {σ : Type} [BEq σ] [Hashable σ] (inputs : List (List Bool)) (init : σ)
    (maxSteps : ℕ) (step : σ → List Bool → Option String × σ) :
    Option (List (List Bool) × String) := Id.run do
  let mut frontier : Array (σ × List (List Bool)) := #[(init, [])]
  let mut seen : Std.HashSet σ := ({} : Std.HashSet σ).insert init
  for _ in [0:maxSteps] do
    let mut next : Array (σ × List (List Bool)) := #[]
    for (st, xs) in frontier do
      for x in inputs do
        let (problem, st') := step st x
        if let some p := problem then return some (xs ++ [x], p)
        if !seen.contains st' && seen.size < explainStates then
          seen := seen.insert st'
          next := next.push (st', xs ++ [x])
    if next.isEmpty then return none
    frontier := next
  return none

/-- Clock steps simulated after reset to explain a refusal (at least the proof's depth): an
invariant can hold in the first steps and fail later. -/
def explainSteps : ℕ := 32

/-- Why two netlists with flip-flops are not shown equal after reset, found by simulation from
reset: a sequence of inputs after which the outputs differ, or after which an invariant clause
is false, or a note that none was found. -/
def seqDifference (L R : Netlist.Circuit) (namesL namesR : Array String) (k : ℕ)
    (reset : List Bool × List Bool) (inv : List (List (Bool × ℕ × Bool))) : String := Id.run do
  let ins := (List.range L.nIn).map (namesL.getD · "?")
  let outN := L.outs.map (namesL.getD · "?")
  let steps := max k explainSteps
  let step (st : List Bool × List Bool) (x : List Bool) : Option String × (List Bool × List Bool) :=
    let a := L.fill x st.1
    let b := R.fill x st.2
    let lo := L.outs.map (a.getD · false)
    let ro := R.outs.map (b.getD · false)
    let next := (L.ffD.map (a.getD · false), R.ffD.map (b.getD · false))
    if lo != ro then (some s!"the two netlists are not the same: \
      {sentenceList (outputsDiffer outN lo ro)}", next) else
    match inv.find? (fun cl => !cl.any fun (side, n, v) =>
        (if side then b.getD n false else a.getD n false) == v) with
    | some cl =>
      let nm (side : Bool) (n : ℕ) :=
        s!"{if side then "right" else "left"} {(if side then namesR else namesL).getD n "?"}"
      let clauseText := " or ".intercalate (cl.map fun (side, n, v) =>
        s!"{nm side n} = {if v then 1 else 0}")
      (some s!"the invariant is false: its clause \"{clauseText}\" fails", next)
    | none => (none, next)
  match shortestProblem (testInputs L.nIn explainExhaustiveBits explainTries) reset steps step with
  | some (xs, p) => return s!"{p} at clock step {xs.length} after reset. Inputs used: \
      {stepsText ins xs}"
  | none => return s!"the proof is wrong: it does not show that the netlists agree in the \
      first {k} clock steps after reset. Yet no input sequence of up to {steps} clock steps \
      tried makes them differ or the invariant fail, so the proof may be made for other \
      netlists"

/-- Validate a raw `logic-equivalence` certificate: state by state (`.inl`) or after reset
(`.inr`). -/
def verifyLogicEquivalence (c : LogicEquivalenceLit) :
    Except String (VerifiedLogicEquivalence ⊕ VerifiedSeqEquivalence) := do
  unless c.kind = "logic-equivalence" do
    throw s!"kind: expected \"logic-equivalence\", got \"{c.kind}\""
  let (L, namesL, _) ← (readNetlist c.left.inputs c.left.outputs c.left.gates
    (c.left.flipFlops.getD #[])).mapError (s!"left: " ++ ·)
  let r ← alignNetlist c.left c.right
  let (R, namesR, _) ← (readNetlist r.inputs r.outputs r.gates
    (r.flipFlops.getD #[])).mapError (s!"right: " ++ ·)
  if let some k := c.depth then
    unless L.outs.length = R.outs.length do
      throw s!"the two netlists must have the same number of outputs ({L.outs.length} and \
        {R.outs.length})"
    let rL ← resetBits "left" (c.left.flipFlops.getD #[])
    let rR ← resetBits "right" (r.flipFlops.getD #[])
    let some sp := c.stepProof
      | throw "stepProof: needed with depth (the step of k-induction)"
    let numL : Std.HashMap String ℕ := namesL.zipIdx.foldl (fun m e => m.insert e.1 e.2) {}
    let numR : Std.HashMap String ℕ := namesR.zipIdx.foldl (fun m e => m.insert e.1 e.2) {}
    let inv ← (c.invariant.getD #[]).toList.mapM fun cl => cl.toList.mapM fun l => do
      let some v := (match l.value with | 0 => some false | 1 => some true | _ => none)
        | throw s!"invariant: value must be 0 or 1, not {l.value}"
      match l.side with
      | "left" => match numL[l.net]? with
        | some i => pure (false, i, v)
        | none => throw s!"invariant: the left netlist has no net {l.net}"
      | "right" => match numR[l.net]? with
        | some i => pure (true, i, v)
        | none => throw s!"invariant: the right netlist has no net {l.net}"
      | sd => throw s!"invariant: side must be \"left\" or \"right\", not \"{sd}\""
    let pb ← (parseLRAT c.proof).mapError ("proof: " ++ ·)
    let ps ← (parseLRAT sp).mapError ("stepProof: " ++ ·)
    unless Netlist.unrollOk L R k (some (rL, rR)) inv [] (List.range k) pb do
      throw (seqDifference L R namesL namesR k (rL, rR) inv)
    if h : Netlist.seqOk L R k (rL, rR) inv pb ps = true then
      return .inr ⟨L, R, k, (rL, rR), inv, pb, ps, h⟩
    else
      throw s!"stepProof is wrong: it does not show that when the netlists agree for {k} \
        clock steps in a row, they also agree at the next step. This often means they agree \
        only from reset: add an invariant (a fact true in every state reached after reset)"
  unless L.nFF = R.nFF do
    throw s!"the two netlists must have the same number of flip-flops ({L.nFF} and {R.nFF})"
  unless L.outs.length = R.outs.length do
    throw s!"the two netlists must have the same number of outputs ({L.outs.length} and \
      {R.outs.length})"
  let proof ← parseLRAT c.proof
  if h : Netlist.equivOk L R proof = true then
    pure (.inl ⟨L, R, proof, h⟩)
  else
    throw (combDifference L R namesL)

/-- Parse a JSON string and `verifyLogicEquivalence` it. -/
def verifyLogicEquivalenceJson (s : String) :
    Except String (VerifiedLogicEquivalence ⊕ VerifiedSeqEquivalence) := do
  let j ← Json.parse s
  let c ← fromJson? (α := LogicEquivalenceLit) j
  verifyLogicEquivalence c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsEquivalence

open Englib.Run Englib.Cert

/-- Checks `logic-equivalence` certificates. -/
def checkLogicEquivalence : KindCheck := .custom fun kind contents report => do
  match verifyLogicEquivalenceJson contents with
  | .ok (.inl V) =>
    let evidence := ["the two netlists were read correctly from the designs (the \
        extraction step)",
      "the flip-flops of the two netlists are matched as given",
      "timing, voltage levels and loading are not checked"]
    report true [("kind", kind), ("verdict", "equivalent"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.L.gates.length} and {V.R.gates.length} gates, {V.L.nIn} inputs, " ++
        s!"{V.L.nFF} flip-flops: the same outputs and next state for every input and " ++
        s!"state, by a checked SAT proof of {V.proof.size} steps; " ++
        s!"evidence still needed: {evidence})")
  | .ok (.inr V) =>
    let evidence := ["the two netlists were read correctly from the designs (the \
        extraction step)",
      "the flip-flops really start in the reset values given",
      "timing, voltage levels and loading are not checked"]
    report true [("kind", kind), ("verdict", "equivalent after reset"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.L.gates.length} and {V.R.gates.length} gates, {V.L.nFF} and " ++
        s!"{V.R.nFF} flip-flops: the same outputs at every clock step after reset, for " ++
        s!"every input sequence, by k-induction with k = {V.k}" ++
        (if V.inv.isEmpty then "" else s!" and an invariant of {V.inv.length} clauses") ++
        s!" (checked SAT proofs of " ++
        s!"{V.pb.size} and {V.ps.size} steps); evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "logic-equivalence", check := checkLogicEquivalence }]

end Englib.Cert.Kinds.ElectronicsEquivalence
