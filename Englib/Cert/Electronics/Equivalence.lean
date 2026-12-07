/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Electronics.Netlist
import Englib.Electronics.SeqEquivalence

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

open Lean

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
  /-- The base proof. -/
  pb : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- The step proof. -/
  ps : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- **Proof**: the two checks. -/
  ok : Netlist.seqOk L R k reset pb ps = true

/-- **The two netlists do the same after reset**: for every input sequence, runs started in
the reset states give the same outputs at every clock step. -/
theorem VerifiedSeqEquivalence.equivalent (V : VerifiedSeqEquivalence) {x wL wR : ℕ → ℕ → Bool}
    (hL : V.L.Steps x wL) (hR : V.R.Steps x wR)
    (h0L : ∀ j < V.L.nFF, wL 0 (V.L.nIn + j) = V.reset.1.getD j false)
    (h0R : ∀ j < V.R.nFF, wR 0 (V.R.nIn + j) = V.reset.2.getD j false) :
    ∀ t, V.L.outs.map (wL t) = V.R.outs.map (wR t) :=
  Netlist.seq_equivalent V.ok hL hR h0L h0R

/-- Read an integer. -/
def parseIntTok (t : String) : Except String Int :=
  match t.toInt? with
  | some i => pure i
  | none => throw s!"proof: \"{t}\" is not a number"

/-- Read an LRAT proof in text form: lines `id literals 0 hints 0` (a new clause, checked by
unit propagation; no literals: the empty clause) and `id d ids 0` (deletions). RAT steps
(negative hints) are refused. -/
def parseLRAT (text : String) : Except String (Array Std.Tactic.BVDecide.LRAT.IntAction) := do
  let mut out : Array Std.Tactic.BVDecide.LRAT.IntAction := #[]
  for line in text.splitOn "\n" do
    let toks := (line.splitOn " ").filter (· ≠ "")
    if toks.isEmpty || toks[0]! = "c" then continue
    let id ← parseIntTok toks[0]!
    if toks.length > 1 && toks[1]! = "d" then
      let ids ← (toks.drop 2).mapM parseIntTok
      out := out.push (.del (ids.filter (· ≠ 0) |>.map Int.toNat).toArray)
      continue
    let nums ← (toks.drop 1).mapM parseIntTok
    let lits := nums.takeWhile (· ≠ 0)
    let hints := (nums.drop (lits.length + 1)).takeWhile (· ≠ 0)
    if hints.any (· < 0) then
      throw s!"proof, step {id}: a RAT step; only RUP steps are read (CaDiCaL writes them \
        with --lrat)"
    let hs := (hints.map Int.toNat).toArray
    if lits.isEmpty then
      out := out.push (.addEmpty id.toNat hs)
    else
      out := out.push (.addRup id.toNat lits.toArray hs)
  pure out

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

/-- Validate a raw `logic-equivalence` certificate: state by state (`.inl`) or after reset
(`.inr`). -/
def verifyLogicEquivalence (c : LogicEquivalenceLit) :
    Except String (VerifiedLogicEquivalence ⊕ VerifiedSeqEquivalence) := do
  unless c.kind = "logic-equivalence" do
    throw s!"kind: expected \"logic-equivalence\", got \"{c.kind}\""
  let (L, _, _) ← (readNetlist c.left.inputs c.left.outputs c.left.gates
    (c.left.flipFlops.getD #[])).mapError (s!"left: " ++ ·)
  let r ← alignNetlist c.left c.right
  let (R, _, _) ← (readNetlist r.inputs r.outputs r.gates
    (r.flipFlops.getD #[])).mapError (s!"right: " ++ ·)
  if let some k := c.depth then
    unless L.outs.length = R.outs.length do
      throw s!"the two netlists must have the same number of outputs ({L.outs.length} and \
        {R.outs.length})"
    let rL ← resetBits "left" (c.left.flipFlops.getD #[])
    let rR ← resetBits "right" (r.flipFlops.getD #[])
    let some sp := c.stepProof
      | throw "stepProof: needed with depth (the step of k-induction)"
    let pb ← (parseLRAT c.proof).mapError ("proof: " ++ ·)
    let ps ← (parseLRAT sp).mapError ("stepProof: " ++ ·)
    unless Netlist.unrollOk L R k (some (rL, rR)) [] (List.range k) pb do
      throw s!"proof: it does not show that the outputs agree in the first {k} clock steps \
        after reset (the LRAT check failed). Either they differ, or the proof is not for \
        this formula"
    if h : Netlist.seqOk L R k (rL, rR) pb ps = true then
      return .inr ⟨L, R, k, (rL, rR), pb, ps, h⟩
    else
      throw s!"stepProof: it does not show that {k} clock steps that agree are followed by one \
        that agrees (the LRAT check failed)"
  unless L.nFF = R.nFF do
    throw s!"the two netlists must have the same number of flip-flops ({L.nFF} and {R.nFF})"
  unless L.outs.length = R.outs.length do
    throw s!"the two netlists must have the same number of outputs ({L.outs.length} and \
      {R.outs.length})"
  let proof ← parseLRAT c.proof
  if h : Netlist.equivOk L R proof = true then
    pure (.inl ⟨L, R, proof, h⟩)
  else
    throw "the proof does not show that the two netlists always agree (the LRAT check \
      failed). Either the netlists differ for some input, or the proof is not for this miter"

/-- Parse a JSON string and `verifyLogicEquivalence` it. -/
def verifyLogicEquivalenceJson (s : String) :
    Except String (VerifiedLogicEquivalence ⊕ VerifiedSeqEquivalence) := do
  let j ← Json.parse s
  let c ← fromJson? (α := LogicEquivalenceLit) j
  verifyLogicEquivalence c

end Englib.Cert
