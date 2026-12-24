/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Grammar
public import Englib.Core.LR1.Defs
public import Std.Data.HashSet

/-!
# Context-free grammars: LR(1) (JSON)

The certificate kind `cfg-lr1` (`Englib.Core.LR1`): an LR(1) automaton of a grammar, with the
nullable nonterminals and `FIRST`, so that the grammar has no conflicts and is unambiguous.

```json
{ "kind": "cfg-lr1",
  "grammar": { "terminals": ["num", "+"], "nonterminals": ["E"], "start": "E",
               "productions": [ {"lhs": "E", "rhs": ["E", "+", "num"]},
                                {"lhs": "E", "rhs": ["num"]} ] },
  "first": [ {"symbol": "E", "tokens": ["num"]} ],
  "states": [
    { "items": [ {"production": 0, "dot": 0, "lookaheads": ["+"], "end": true},
                 {"production": 1, "dot": 0, "lookaheads": ["+"], "end": true} ],
      "goto": [ {"symbol": "E", "state": 1}, {"symbol": "num", "state": 2} ] },
    ... ] }
```

State 0 is the initial state. An item gives a production, the place of the dot (the number of
symbols before it) and its lookaheads: tokens, and `"end": true` for the end of the input. The
checker builds the parsing table from the items (shift on a token after the dot, reduce on the
lookaheads of an item with the dot at the end, accept at the end of the input in the state
reached from state 0 by the start symbol) and reports any conflict; then it verifies the
closure and the transitions of every item.

## Main definitions

* `Cert.CfgLR1Lit`, `Cert.verifyCfgLR1Json`.

## Main statements

* `Cert.lr1Of_memSound`: the fast membership test agrees with the items.
* In `Englib.Cert.Core.LR1.Meaning`: `Cert.VerifiedCfgLR1.unambiguous`.

## Tags

certificate, JSON, grammar, context-free, ambiguity, LR(1), LALR(1), parser
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Grammar

/-- An item of a state: production, the number of symbols before the dot, and lookaheads. -/
structure CfgItemLit where
  /-- The production. -/
  production : Nat
  /-- How many symbols of its right side are before the dot. -/
  dot : Nat
  /-- The lookahead tokens. -/
  lookaheads : Array String
  /-- The end of the input is a lookahead too (absent: no). -/
  «end» : Option Bool := none
  deriving FromJson, ToJson

/-- A transition of a state: on a symbol (token or nonterminal), to a state. -/
structure CfgGotoLit where
  /-- The symbol. -/
  symbol : String
  /-- The state reached (a number, counted from 0). -/
  state : Nat
  deriving FromJson, ToJson

/-- A state of the automaton: its items and transitions. -/
structure CfgStateLit where
  /-- The items. -/
  items : Array CfgItemLit
  /-- The transitions. -/
  goto : Array CfgGotoLit
  deriving FromJson, ToJson

/-- Raw (untrusted) `cfg-lr1` certificate. -/
structure CfgLR1Lit where
  /-- Must be `"cfg-lr1"`. -/
  kind : String
  /-- The grammar. -/
  grammar : CfgLit
  /-- The nullable nonterminals. -/
  nullable : Array String
  /-- `FIRST` of each nonterminal (those not listed: empty). -/
  first : Array CfgSetLit
  /-- The states; state 0 is the initial state. -/
  states : Array CfgStateLit
  /-- A name for the grammar (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A number for each symbol, to key the transitions. -/
def symCode : Sym → Nat
  | .t a => 2 * a
  | .n A => 2 * A + 1

/-- Insert every pair of a list into a set. -/
def insertAll (l : List (Nat × Item)) (m : Std.HashSet (Nat × Item)) :
    Std.HashSet (Nat × Item) :=
  l.foldl (·.insert ·) m

/-- What the set holds was inserted, or was there before. -/
theorem insertAll_contains : ∀ (l : List (Nat × Item)) (m : Std.HashSet (Nat × Item))
    (e : Nat × Item), (insertAll l m).contains e = true → e ∈ l ∨ m.contains e = true
  | [], _, _, h => Or.inr h
  | x :: l, m, e, h => by
    rcases insertAll_contains l (m.insert x) e h with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rw [Std.HashSet.contains_insert] at h
      rcases Bool.or_eq_true_iff.1 h with h | h
      · left
        rw [beq_iff_eq] at h
        simp [h]
      · exact Or.inr h

/-- The items of groups, one by one. -/
def Items.flat (l : List Items) : List Item :=
  l.flatMap fun g => g.las.map fun la => ⟨g.prod, g.dot, la⟩

/-- The pairs (state, item) of an automaton. -/
def itemPairs (items : Array (List Items)) : List (Nat × Item) :=
  (List.range items.size).flatMap fun s =>
    (items.getD s []).flatMap fun g => g.las.map fun la => (s, ⟨g.prod, g.dot, la⟩)

/-- The automaton and sets of a certificate as an `LR1`. -/
def lr1Of (null : Array Bool) (first : Array (Array Bool)) (prodsOf : Array (List Nat))
    (items : Array (List Items)) (goto : Std.HashMap (Nat × Nat) Nat)
    (table : Std.HashMap (Nat × Option Nat) Action) : LR1 :=
  let set := insertAll (itemPairs items) ∅
  { null := fun A => null.getD A false
    first := fun A b => (first.getD A #[]).getD b false
    prodsOf := fun A => prodsOf.getD A []
    nS := items.size
    items := fun s => items.getD s []
    mem := fun s it => set.contains (s, it)
    goto := fun s X => goto[(s, symCode X)]?
    action := fun s la => table.getD (s, la) .error
    init := 0 }

/-- The fast membership test agrees with the items. -/
theorem lr1Of_memSound (null : Array Bool) (first : Array (Array Bool))
    (prodsOf : Array (List Nat)) (items : Array (List Items))
    (goto : Std.HashMap (Nat × Nat) Nat)
    (table : Std.HashMap (Nat × Option Nat) Action) :
    (lr1Of null first prodsOf items goto table).MemSound := by
  intro s it h
  rcases insertAll_contains _ _ _ h with h | h
  · simp only [itemPairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨s', hs', g, hg, la, hla, rfl, rfl⟩ := h
    exact ⟨hs', g, hg, rfl, rfl, hla⟩
  · simp at h

/-- A verified `cfg-lr1` certificate. -/
structure VerifiedCfgLR1 where
  /-- The grammar. -/
  G : Cfg
  /-- The start symbol. -/
  start : Nat
  /-- The automaton and sets. -/
  c : LR1
  /-- **Proof**: the LR(1) check passes. -/
  ok : c.check G start = true
  /-- **Proof**: the membership test agrees with the items. -/
  sound : c.MemSound

/-- An item as text, `[A → α • β, la]`. -/
def CfgNamed.itemText (g : CfgNamed) (it : Item) : String :=
  let rhs := (g.G.rhs it.prod).map g.symName
  let parts := rhs.take it.dot ++ ["•"] ++ rhs.drop it.dot
  s!"[{g.lit.nonterminals.getD (g.G.lhs it.prod) "?"} → {" ".intercalate parts}, \
    {g.laText it.la}] (production {it.prod})"

/-- An action as text. -/
def CfgNamed.actText (g : CfgNamed) : Action → String
  | .shift => "shift"
  | .reduce p => s!"reduce by {g.prodText p}"
  | .accept => "accept"
  | .error => "error"

/-- Why the LR(1) check fails (for messages). -/
def cfgLR1Error (g : CfgNamed) (c : LR1) : String := Id.run do
  let G := g.G
  let d := c.sets
  let nm (A : Nat) := g.lit.nonterminals.getD A "?"
  for p in [0:G.prods.size] do
    let γ := G.rhs p
    if d.nullSeq γ && !c.null (G.lhs p) then
      return s!"production {g.prodText p} may derive the empty string, so {nm (G.lhs p)} must \
        be nullable"
    for b in [0:G.nT] do
      if d.firstSeq γ b && !c.first (G.lhs p) b then
        return s!"FIRST({nm (G.lhs p)}) must contain {g.laText (some b)} (production \
          {g.prodText p})"
  for p in c.prodsOf g.start do
    if !c.mem c.init ⟨p, 0, none⟩ then
      return s!"state 0 must contain {g.itemText ⟨p, 0, none⟩}"
  for s in [0:c.nS] do
    for it in Items.flat (c.items s) do
      if c.itemOk G s it then continue
      match (G.rhs it.prod).drop it.dot with
      | [] => pure ()
      | X :: δ =>
        match c.goto s X with
        | none =>
          return s!"state {s} has {g.itemText it} but no transition on {g.symName X}"
        | some s' =>
          let it' : Item := ⟨it.prod, it.dot + 1, it.la⟩
          if !c.mem s' it' then
            return s!"state {s'}, reached from state {s} on {g.symName X}, must contain \
              {g.itemText it'}"
        if let .n B := X then
          for p in c.prodsOf B do
            for la in lookaheads G do
              if c.nextOk δ it.la la && !c.mem s ⟨p, 0, la⟩ then
                return s!"state {s} must contain {g.itemText ⟨p, 0, la⟩}, from the closure \
                  of {g.itemText it}"
      return s!"state {s}: {g.itemText it} is not consistent with the automaton"
  return "the check failed"

/-- Validate a raw `cfg-lr1` certificate. -/
def verifyCfgLR1 (cert : CfgLR1Lit) : Except String VerifiedCfgLR1 := do
  unless cert.kind = "cfg-lr1" do throw s!"kind: expected \"cfg-lr1\", got \"{cert.kind}\""
  let g ← cfgNamed cert.grammar
  let G := g.G
  let (null, first) ← cfgNullFirst g cert.nullable cert.first
  let nS := cert.states.size
  if nS = 0 then throw "states: none given (state 0 is the initial state)"
  let mut prodsOf : Array (List Nat) := Array.replicate G.nN []
  for p in [0:G.prods.size] do
    prodsOf := prodsOf.modify (G.lhs p) (p :: ·)
  -- the items and transitions
  let mut items : Array (List Items) := #[]
  let mut goto : Std.HashMap (Nat × Nat) Nat := {}
  for st in cert.states, s in [0:nS] do
    let mut l : Array Items := #[]
    for it in st.items, i in [0:st.items.size] do
      let w := s!"states[{s}].items[{i}]"
      unless it.production < G.prods.size do
        throw s!"{w}.production: {it.production} is not a production"
      unless it.dot ≤ (G.rhs it.production).length do
        throw s!"{w}.dot: {it.dot} is past the end of production {g.prodText it.production}"
      let mut las : Array (Option Nat) := if it.end == some true then #[none] else #[]
      for t in it.lookaheads, k in [0:it.lookaheads.size] do
        las := las.push (some (← g.tok s!"{w}.lookaheads[{k}]" t))
      l := l.push ⟨it.production, it.dot, las.toList⟩
    items := items.push l.toList
    for e in st.goto, i in [0:st.goto.size] do
      let w := s!"states[{s}].goto[{i}]"
      let X : Sym ← match g.nIdx[e.symbol]?, g.tIdx[e.symbol]? with
        | some B, _ => pure (.n B)
        | none, some a => pure (.t a)
        | none, none => throw s!"{w}.symbol: \"{e.symbol}\" is not a symbol of the grammar"
      unless e.state < nS do throw s!"{w}.state: {e.state} is not a state"
      if let some t := goto[(s, symCode X)]? then
        if t != e.state then
          throw s!"{w}: state {s} has two transitions on {e.symbol} (to {t} and {e.state})"
      goto := goto.insert (s, symCode X) e.state
  -- the parsing table, and its conflicts
  let some acc := goto[(0, symCode (.n g.start))]? |
    throw s!"state 0 has no transition on the start symbol {cert.grammar.start}"
  let mut table : Std.HashMap (Nat × Option Nat) Action := ({} : Std.HashMap _ _).insert
    (acc, none) .accept
  let mut conflicts : Array String := #[]
  let mut nConflicts := 0
  for l in items, s in [0:nS] do
    for it in Items.flat l do
      let want : Option (Option Nat × Action) := match (G.rhs it.prod).drop it.dot with
        | [] => some (it.la, .reduce it.prod)
        | .t b :: _ => some (some b, .shift)
        | .n _ :: _ => none
      if let some (la, a) := want then
        match table[(s, la)]? with
        | none => table := table.insert (s, la) a
        | some a' =>
          if a' != a then
            nConflicts := nConflicts + 1
            if conflicts.size < 10 then
              conflicts := conflicts.push s!"state {s}, lookahead {g.laText la}: \
                {g.actText a'} or {g.actText a} (item {g.itemText it})"
  unless conflicts.isEmpty do
    throw s!"not LR(1) with this automaton: {nConflicts} conflicts: \
      {"; ".intercalate conflicts.toList}{if nConflicts > 10 then "; …" else ""}"
  let c := lr1Of null first prodsOf items goto table
  if h : c.check G g.start = true then
    return ⟨G, g.start, c, h, lr1Of_memSound null first prodsOf items goto table⟩
  else throw (cfgLR1Error g c)

/-- `verifyCfgLR1` of a certificate's JSON value. -/
def verifyCfgLR1OfJson (j : Json) : Except String VerifiedCfgLR1 := do
  verifyCfgLR1 (← fromJson? (α := CfgLR1Lit) j)

/-- Parse a JSON string and `verifyCfgLR1` it. -/
def verifyCfgLR1Json (s : String) : Except String VerifiedCfgLR1 := do
  verifyCfgLR1 (← fromJson? (α := CfgLR1Lit) (← Json.parse s))

end Englib.Cert

/-! ### Command-line checker

The handler of this module's certificate kind, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreLR1

open Englib.Run Englib.Cert

/-- Checks `cfg-lr1` certificates. -/
def checkCfgLR1 : KindCheck := .json fun j => do
  let V ← verifyCfgLR1OfJson j
  pure ("unambiguous",
    s!"  (LR(1): every string of tokens has at most one parse tree; {V.G.prods.size} \
      productions, {V.c.nS} states; ",
    ["the grammar is over tokens: the lexer (how characters become tokens, whether keywords \
       are reserved) is not checked",
      "precedence or associativity declarations of a parser generator are outside the grammar: \
       a grammar that needs them has conflicts and fails",
      "the grammar describes the language intended (a question of review)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cfg-lr1", check := checkCfgLR1 }]

end Englib.Cert.Kinds.CoreLR1
