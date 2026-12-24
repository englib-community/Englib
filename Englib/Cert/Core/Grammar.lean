/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Grammar.Defs
public import Std.Data.HashMap

/-!
# Context-free grammars: ambiguity and LL(1) (JSON)

Two certificate kinds about a context-free grammar over tokens (`Englib.Core.Grammar`):

* `cfg-ambiguous`: a string of tokens with two different leftmost derivations, so the grammar
  is ambiguous;
* `cfg-ll1`: the nullable nonterminals, the sets `FIRST` and `FOLLOW`, and the LL(1) table, so
  the grammar is LL(1) and unambiguous;
* `cfg-useful`: for each nonterminal a production that derives tokens (with ranks) and one that
  reaches it from the start (with depths), so every production is used in some derivation.

```json
{ "kind": "cfg-ll1",
  "grammar": { "terminals": ["num", "+", "(", ")"], "nonterminals": ["E", "R"],
               "start": "E",
               "productions": [ {"lhs": "E", "rhs": ["num", "R"]},
                                {"lhs": "E", "rhs": ["(", "E", ")", "R"]},
                                {"lhs": "R", "rhs": ["+", "E"]}, {"lhs": "R", "rhs": []} ] },
  "nullable": ["R"],
  "first": [ {"symbol": "E", "tokens": ["num", "("]}, {"symbol": "R", "tokens": ["+"]} ],
  "follow": [ {"symbol": "E", "tokens": [")"], "end": true}, ... ],
  "table": [ {"symbol": "E", "token": "num", "production": 0}, ...,
             {"symbol": "R", "end": true, "production": 3} ] }
```

`cfg-ambiguous` gives the grammar, `"string"` (the tokens) and `"derivations"`: two lists of
production numbers (counted from 0), each the productions of a leftmost derivation in order.

## Main definitions

* `Cert.CfgLit`, `Cert.verifyCfgLL1Json`, `Cert.verifyCfgAmbiguousJson`,
  `Cert.verifyCfgUsefulJson`.

## Main statements

* In `Englib.Cert.Core.Grammar.Meaning`: `Cert.VerifiedCfgLL1.unambiguous`,
  `Cert.VerifiedCfgAmbiguous.ambiguous`, `Cert.VerifiedCfgUseful.useful`.

## Tags

certificate, JSON, grammar, context-free, ambiguity, LL(1), parser
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.Grammar

/-- A production: its left side and the names of the symbols of its right side. -/
structure CfgProdLit where
  /-- The nonterminal on the left. -/
  lhs : String
  /-- The symbols on the right (empty for an empty production). -/
  rhs : Array String
  deriving FromJson, ToJson

/-- A grammar: its terminals (tokens), nonterminals, start symbol and productions. -/
structure CfgLit where
  /-- The names of the tokens. -/
  terminals : Array String
  /-- The names of the nonterminals. -/
  nonterminals : Array String
  /-- The start symbol (a nonterminal). -/
  start : String
  /-- The productions, numbered from 0. -/
  productions : Array CfgProdLit
  deriving FromJson, ToJson

/-- A set of tokens for a nonterminal (`end`: the end of the input belongs to it too). -/
structure CfgSetLit where
  /-- The nonterminal. -/
  symbol : String
  /-- The tokens. -/
  tokens : Array String
  /-- The end of the input (for `FOLLOW`; absent: no). -/
  «end» : Option Bool := none
  deriving FromJson, ToJson

/-- An entry of the LL(1) table: nonterminal, lookahead (a token, or the end), production. -/
structure CfgTableLit where
  /-- The nonterminal. -/
  symbol : String
  /-- The lookahead token (absent for the end of the input). -/
  token : Option String := none
  /-- The lookahead is the end of the input (absent: no). -/
  «end» : Option Bool := none
  /-- The production to expand with. -/
  production : Nat
  deriving FromJson, ToJson

/-- Raw (untrusted) `cfg-ll1` certificate. -/
structure CfgLL1Lit where
  /-- Must be `"cfg-ll1"`. -/
  kind : String
  /-- The grammar. -/
  grammar : CfgLit
  /-- The nullable nonterminals. -/
  nullable : Array String := #[]
  /-- `FIRST` of each nonterminal (those not listed: empty). -/
  first : Array CfgSetLit := #[]
  /-- `FOLLOW` of each nonterminal (those not listed: empty). -/
  follow : Array CfgSetLit := #[]
  /-- The LL(1) table. -/
  table : Array CfgTableLit := #[]
  /-- A name for the grammar (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A nonterminal with a production and a rank (`productive`) or a depth (`reachable`). -/
structure CfgUseLit where
  /-- The nonterminal. -/
  symbol : String
  /-- The production: one of the nonterminal (`productive`), or one in whose right side it
  appears (`reachable`). -/
  production : Nat
  /-- The rank (`productive`) or the depth (`reachable`). -/
  rank : Nat
  deriving FromJson, ToJson

/-- Raw (untrusted) `cfg-useful` certificate. -/
structure CfgUsefulLit where
  /-- Must be `"cfg-useful"`. -/
  kind : String
  /-- The grammar. -/
  grammar : CfgLit
  /-- For each nonterminal, a production of it whose nonterminals have lower ranks. -/
  productive : Array CfgUseLit := #[]
  /-- For each nonterminal other than the start, a production in whose right side it appears,
  whose left side has a lower depth (the field `rank` holds the depth). -/
  reachable : Array CfgUseLit := #[]
  /-- A name for the grammar (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- Raw (untrusted) `cfg-ambiguous` certificate. -/
structure CfgAmbiguousLit where
  /-- Must be `"cfg-ambiguous"`. -/
  kind : String
  /-- The grammar. -/
  grammar : CfgLit
  /-- The string of tokens. -/
  string : Array String
  /-- Two leftmost derivations, as production numbers. -/
  derivations : Array (Array Nat)
  /-- A name for the grammar (optional). -/
  name : Option String := none
  deriving FromJson, ToJson

/-- A grammar with its names. -/
structure CfgNamed where
  /-- The grammar. -/
  G : Cfg
  /-- The start symbol. -/
  start : Nat
  /-- Token number of each terminal name. -/
  tIdx : Std.HashMap String Nat
  /-- Number of each nonterminal name. -/
  nIdx : Std.HashMap String Nat
  /-- The raw grammar (names). -/
  lit : CfgLit

/-- The name of a symbol. -/
def CfgNamed.symName (g : CfgNamed) : Sym → String
  | .t a => g.lit.terminals.getD a "?"
  | .n A => g.lit.nonterminals.getD A "?"

/-- A production as text, `A → x y`. -/
def CfgNamed.prodText (g : CfgNamed) (p : Nat) : String :=
  let rhs := g.G.rhs p
  s!"{p}: {g.lit.nonterminals.getD (g.G.lhs p) "?"} → \
    {if rhs.isEmpty then "ε" else " ".intercalate (rhs.map g.symName)}"

/-- A lookahead as text. -/
def CfgNamed.laText (g : CfgNamed) : Option Nat → String
  | some b => s!"'{g.lit.terminals.getD b "?"}'"
  | none => "the end of the input"

/-- Number the names of a grammar and check them. -/
def cfgNamed (c : CfgLit) : Except String CfgNamed := do
  let mut tIdx : Std.HashMap String Nat := {}
  for s in c.terminals, i in [0:c.terminals.size] do
    if tIdx.contains s then throw s!"grammar.terminals[{i}]: \"{s}\" is listed twice"
    tIdx := tIdx.insert s i
  let mut nIdx : Std.HashMap String Nat := {}
  for s in c.nonterminals, i in [0:c.nonterminals.size] do
    if nIdx.contains s then throw s!"grammar.nonterminals[{i}]: \"{s}\" is listed twice"
    if tIdx.contains s then
      throw s!"grammar.nonterminals[{i}]: \"{s}\" is also a terminal"
    nIdx := nIdx.insert s i
  let some st := nIdx[c.start]? |
    throw s!"grammar.start: \"{c.start}\" is not a nonterminal"
  let mut prods : Array (Nat × List Sym) := #[]
  for pr in c.productions, i in [0:c.productions.size] do
    let some A := nIdx[pr.lhs]? |
      throw s!"grammar.productions[{i}].lhs: \"{pr.lhs}\" is not a nonterminal"
    let mut rhs : Array Sym := #[]
    for s in pr.rhs, k in [0:pr.rhs.size] do
      match nIdx[s]?, tIdx[s]? with
      | some B, _ => rhs := rhs.push (.n B)
      | none, some a => rhs := rhs.push (.t a)
      | none, none =>
        throw s!"grammar.productions[{i}].rhs[{k}]: \"{s}\" is neither a terminal nor a \
          nonterminal"
    prods := prods.push (A, rhs.toList)
  return ⟨⟨c.terminals.size, c.nonterminals.size, prods⟩, st, tIdx, nIdx, c⟩

/-! ### `cfg-ll1` -/

/-- A verified `cfg-ll1` certificate. -/
structure VerifiedCfgLL1 where
  /-- The grammar. -/
  G : Cfg
  /-- The start symbol. -/
  start : Nat
  /-- The sets and the table. -/
  c : LL1
  /-- **Proof**: the LL(1) check passes. -/
  ok : c.check G start = true

/-- The number of a nonterminal, or an error naming the field `what`. -/
def CfgNamed.sym (g : CfgNamed) (what s : String) : Except String Nat := match g.nIdx[s]? with
  | some A => pure A
  | none => throw s!"{what}: \"{s}\" is not a nonterminal"

/-- The number of a token, or an error naming the field `what`. -/
def CfgNamed.tok (g : CfgNamed) (what s : String) : Except String Nat := match g.tIdx[s]? with
  | some a => pure a
  | none => throw s!"{what}: \"{s}\" is not a terminal"

/-- The nullable nonterminals and `FIRST` of a certificate, as arrays. -/
def cfgNullFirst (g : CfgNamed) (nullable : Array String) (firstLit : Array CfgSetLit) :
    Except String (Array Bool × Array (Array Bool)) := do
  let mut null := Array.replicate g.G.nN false
  for s in nullable, i in [0:nullable.size] do
    null := null.set! (← g.sym s!"nullable[{i}]" s) true
  let mut first := Array.replicate g.G.nN (Array.replicate g.G.nT false)
  for e in firstLit, i in [0:firstLit.size] do
    let A ← g.sym s!"first[{i}].symbol" e.symbol
    if e.end == some true then throw s!"first[{i}].end: FIRST holds tokens only"
    for s in e.tokens, k in [0:e.tokens.size] do
      let b ← g.tok s!"first[{i}].tokens[{k}]" s
      first := first.modify A (·.set! b true)
  return (null, first)

/-- The sets and table of a certificate, as arrays. -/
def cfgSets (g : CfgNamed) (cert : CfgLL1Lit) :
    Except String (Array Bool × Array (Array Bool) × Array (Array Bool) ×
      Array (Array (Option Nat))) := do
  let nN := g.G.nN
  let nT := g.G.nT
  let sym := g.sym
  let tok := g.tok
  let (null, first) ← cfgNullFirst g cert.nullable cert.first
  let mut follow := Array.replicate nN (Array.replicate (nT + 1) false)
  for e in cert.follow, i in [0:cert.follow.size] do
    let A ← sym s!"follow[{i}].symbol" e.symbol
    if e.end == some true then follow := follow.modify A (·.set! 0 true)
    for s in e.tokens, k in [0:e.tokens.size] do
      let b ← tok s!"follow[{i}].tokens[{k}]" s
      follow := follow.modify A (·.set! (b + 1) true)
  let mut table := Array.replicate nN (Array.replicate (nT + 1) (none : Option Nat))
  for e in cert.table, i in [0:cert.table.size] do
    let A ← sym s!"table[{i}].symbol" e.symbol
    let col ← match e.token, e.end == some true with
      | some s, false => do pure ((← tok s!"table[{i}].token" s) + 1)
      | none, true => pure 0
      | _, _ => throw s!"table[{i}]: give either token or end"
    unless e.production < g.G.prods.size do
      throw s!"table[{i}].production: {e.production} is not a production"
    table := table.modify A (·.set! col (some e.production))
  return (null, first, follow, table)

/-- The sets as functions. -/
def cfgLL1Of (null : Array Bool) (first follow : Array (Array Bool))
    (table : Array (Array (Option Nat))) : LL1 where
  null A := null.getD A false
  first A b := (first.getD A #[]).getD b false
  follow A la := (follow.getD A #[]).getD (match la with | none => 0 | some b => b + 1) false
  table A la := (table.getD A #[]).getD (match la with | none => 0 | some b => b + 1) none

/-- Why the LL(1) check fails (for messages). -/
def cfgLL1Error (g : CfgNamed) (c : LL1) : String := Id.run do
  let G := g.G
  let nm (A : Nat) := g.lit.nonterminals.getD A "?"
  for p in [0:G.prods.size] do
    let A := G.lhs p
    let γ := G.rhs p
    if c.nullSeq γ && !c.null A then
      return s!"production {g.prodText p} may derive the empty string, so {nm A} must be \
        nullable"
    for b in [0:G.nT] do
      if c.firstSeq γ b && !c.first A b then
        return s!"FIRST({nm A}) must contain {g.laText (some b)} (production {g.prodText p})"
    for i in [0:γ.length] do
      if let some (.n X) := γ[i]? then
        let δ := γ.drop (i + 1)
        for b in [0:G.nT] do
          if c.firstSeq δ b && !c.follow X (some b) then
            return s!"FOLLOW({nm X}) must contain {g.laText (some b)} (production \
              {g.prodText p})"
        if c.nullSeq δ then
          for la in lookaheads G do
            if c.follow A la && !c.follow X la then
              return s!"FOLLOW({nm X}) must contain {g.laText la}, which follows {nm A} \
                (production {g.prodText p})"
  if !c.follow g.start none then
    return s!"FOLLOW({nm g.start}) must contain the end of the input"
  let mut conflicts : Array String := #[]
  for p in [0:G.prods.size] do
    for la in lookaheads G do
      if c.predict G p la && c.table (G.lhs p) la != some p then
        let other := match c.table (G.lhs p) la with
          | some q => s!"the table gives {g.prodText q}"
          | none => "the table has no entry"
        conflicts := conflicts.push s!"{g.laText la} predicts {g.prodText p}, but {other}"
  if conflicts.isEmpty then return "the check failed"
  let shown := conflicts.extract 0 10
  return s!"not LL(1) with these sets: {conflicts.size} lookaheads predict a production that the \
    table does not give (two productions of one nonterminal share a lookahead): \
    {"; ".intercalate shown.toList}{if conflicts.size > 10 then "; …" else ""}"

/-- Validate a raw `cfg-ll1` certificate. -/
def verifyCfgLL1 (cert : CfgLL1Lit) : Except String VerifiedCfgLL1 := do
  unless cert.kind = "cfg-ll1" do throw s!"kind: expected \"cfg-ll1\", got \"{cert.kind}\""
  let g ← cfgNamed cert.grammar
  let (null, first, follow, table) ← cfgSets g cert
  let c := cfgLL1Of null first follow table
  if h : c.check g.G g.start = true then return ⟨g.G, g.start, c, h⟩
  else throw (cfgLL1Error g c)

/-- `verifyCfgLL1` of a certificate's JSON value. -/
def verifyCfgLL1OfJson (j : Json) : Except String VerifiedCfgLL1 := do
  verifyCfgLL1 (← fromJson? (α := CfgLL1Lit) j)

/-- Parse a JSON string and `verifyCfgLL1` it. -/
def verifyCfgLL1Json (s : String) : Except String VerifiedCfgLL1 := do
  verifyCfgLL1 (← fromJson? (α := CfgLL1Lit) (← Json.parse s))

/-! ### `cfg-ambiguous` -/

/-- A verified `cfg-ambiguous` certificate. -/
structure VerifiedCfgAmbiguous where
  /-- The grammar. -/
  G : Cfg
  /-- The start symbol. -/
  start : Nat
  /-- The string. -/
  w : List Nat
  /-- The two derivations. -/
  q₁ : List Nat
  /-- The other derivation. -/
  q₂ : List Nat
  /-- **Proof**: they differ. -/
  ne : q₁ ≠ q₂
  /-- **Proof**: the first derives the string. -/
  h₁ : derive G [.n start] q₁ = some w
  /-- **Proof**: so does the second. -/
  h₂ : derive G [.n start] q₂ = some w

/-- Validate a raw `cfg-ambiguous` certificate. -/
def verifyCfgAmbiguous (cert : CfgAmbiguousLit) : Except String VerifiedCfgAmbiguous := do
  unless cert.kind = "cfg-ambiguous" do
    throw s!"kind: expected \"cfg-ambiguous\", got \"{cert.kind}\""
  let g ← cfgNamed cert.grammar
  let mut w : Array Nat := #[]
  for s in cert.string, k in [0:cert.string.size] do
    match g.tIdx[s]? with
    | some a => w := w.push a
    | none => throw s!"string[{k}]: \"{s}\" is not a terminal"
  unless cert.derivations.size = 2 do throw "derivations: give two"
  let q₁ := cert.derivations[0]!.toList
  let q₂ := cert.derivations[1]!.toList
  if hne : q₁ = q₂ then throw "derivations: the two are the same" else
  for q in [q₁, q₂], i in [0:2] do
    match derive g.G [.n g.start] q with
    | none => throw s!"derivations[{i}]: not a leftmost derivation from {cert.grammar.start} \
        (a production of another nonterminal, or too few or too many)"
    | some v =>
      unless v = w.toList do
        throw s!"derivations[{i}]: derives \
          \"{" ".intercalate (v.map fun a => cert.grammar.terminals.getD a "?")}\", not the string"
  if h₁ : derive g.G [.n g.start] q₁ = some w.toList then
    if h₂ : derive g.G [.n g.start] q₂ = some w.toList then
      return ⟨g.G, g.start, w.toList, q₁, q₂, hne, h₁, h₂⟩
  throw "derivations: the check failed"

/-- `verifyCfgAmbiguous` of a certificate's JSON value. -/
def verifyCfgAmbiguousOfJson (j : Json) : Except String VerifiedCfgAmbiguous := do
  verifyCfgAmbiguous (← fromJson? (α := CfgAmbiguousLit) j)

/-- Parse a JSON string and `verifyCfgAmbiguous` it. -/
def verifyCfgAmbiguousJson (s : String) : Except String VerifiedCfgAmbiguous := do
  verifyCfgAmbiguous (← fromJson? (α := CfgAmbiguousLit) (← Json.parse s))

/-! ### `cfg-useful` -/

/-- A verified `cfg-useful` certificate. -/
structure VerifiedCfgUseful where
  /-- The grammar. -/
  G : Cfg
  /-- The start symbol. -/
  start : Nat
  /-- The productions and ranks. -/
  c : Useful
  /-- **Proof**: the usefulness check passes. -/
  ok : c.check G start = true

/-- The entries of a list (`productive` or `reachable`) as two arrays indexed by nonterminal:
the production (default: none, a number past the last production) and the rank. -/
def cfgUseArrays (g : CfgNamed) (what : String) (es : Array CfgUseLit) :
    Except String (Array Nat × Array Nat) := do
  let mut prod := Array.replicate g.G.nN g.G.prods.size
  let mut rank := Array.replicate g.G.nN 0
  for e in es, i in [0:es.size] do
    let some A := g.nIdx[e.symbol]? |
      throw s!"{what}[{i}].symbol: \"{e.symbol}\" is not a nonterminal"
    prod := prod.set! A e.production
    rank := rank.set! A e.rank
  return (prod, rank)

/-- Why the usefulness check fails (for messages): the nonterminals whose entries fail. -/
def cfgUsefulError (g : CfgNamed) (c : Useful) : String := Id.run do
  let G := g.G
  let nm (A : Nat) := g.lit.nonterminals.getD A "?"
  let mut prodBad : Array String := #[]
  let mut reachBad : Array String := #[]
  for A in [0:G.nN] do
    unless c.prodOk G A do
      let p := c.prodOf A
      prodBad := prodBad.push <|
        if p ≥ G.prods.size then s!"{nm A} (no production given)"
        else if G.lhs p != A then s!"{nm A} (production {g.prodText p} is not one of {nm A})"
        else s!"{nm A} (production {g.prodText p} uses a nonterminal of rank at least \
          {c.rank A})"
    unless c.reachOk G g.start A do
      let p := c.parent A
      reachBad := reachBad.push <|
        if p ≥ G.prods.size then s!"{nm A} (no production given)"
        else if !(G.rhs p).contains (.n A) then
          s!"{nm A} (it is not in the right side of {g.prodText p})"
        else s!"{nm A} (the left side of {g.prodText p} has depth at least {c.depth A})"
  let show1 (xs : Array String) : String :=
    s!"{"; ".intercalate (xs.extract 0 10).toList}{if xs.size > 10 then "; …" else ""}"
  let count (xs : Array String) : String :=
    if xs.size = 1 then "1 nonterminal" else s!"{xs.size} nonterminals"
  let part1 := if prodBad.isEmpty then [] else
    [s!"{count prodBad} not shown to derive a string of tokens: {show1 prodBad}"]
  let part2 := if reachBad.isEmpty then [] else
    [s!"{count reachBad} not shown reachable from {nm g.start}: {show1 reachBad}"]
  let parts := part1 ++ part2
  if parts.isEmpty then "the check failed" else "; ".intercalate parts

/-- Validate a raw `cfg-useful` certificate. -/
def verifyCfgUseful (cert : CfgUsefulLit) : Except String VerifiedCfgUseful := do
  unless cert.kind = "cfg-useful" do
    throw s!"kind: expected \"cfg-useful\", got \"{cert.kind}\""
  let g ← cfgNamed cert.grammar
  let (prodOf, rank) ← cfgUseArrays g "productive" cert.productive
  let (parent, depth) ← cfgUseArrays g "reachable" cert.reachable
  let c : Useful := { prodOf := fun A => prodOf.getD A g.G.prods.size,
                      rank := fun A => rank.getD A 0,
                      parent := fun A => parent.getD A g.G.prods.size,
                      depth := fun A => depth.getD A 0 }
  if h : c.check g.G g.start = true then return ⟨g.G, g.start, c, h⟩
  else throw (cfgUsefulError g c)

/-- `verifyCfgUseful` of a certificate's JSON value. -/
def verifyCfgUsefulOfJson (j : Json) : Except String VerifiedCfgUseful := do
  verifyCfgUseful (← fromJson? (α := CfgUsefulLit) j)

/-- Parse a JSON string and `verifyCfgUseful` it. -/
def verifyCfgUsefulJson (s : String) : Except String VerifiedCfgUseful := do
  verifyCfgUseful (← fromJson? (α := CfgUsefulLit) (← Json.parse s))

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreGrammar

open Englib.Run Englib.Cert

/-- Checks `cfg-ll1` certificates. -/
def checkCfgLL1 : KindCheck := .json fun j => do
  let V ← verifyCfgLL1OfJson j
  pure ("unambiguous",
    s!"  (LL(1): every string of tokens has at most one parse tree; {V.G.prods.size} \
      productions; ",
    ["the grammar is over tokens: the lexer (how characters become tokens, whether keywords \
       are reserved) is not checked",
      "precedence or associativity declarations of a parser generator are outside the grammar",
      "the grammar describes the language intended (a question of review)"])

/-- Checks `cfg-ambiguous` certificates. -/
def checkCfgAmbiguous : KindCheck := .json fun j => do
  let V ← verifyCfgAmbiguousOfJson j
  pure ("ambiguous",
    s!"  (a string of {V.w.length} tokens has two parse trees; ",
    ["a parser may still read it one way, by rules outside the grammar (precedence, the order \
       of alternatives, a longest match)"])

/-- Checks `cfg-useful` certificates. -/
def checkCfgUseful : KindCheck := .json fun j => do
  let V ← verifyCfgUsefulOfJson j
  pure ("useful",
    s!"  (every one of the {V.G.prods.size} productions is used in some derivation of a string \
      of tokens: no useless or unreachable rule; ",
    ["the grammar is over tokens: tokens that no production uses are not reported",
      "the grammar describes the language intended (a question of review)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cfg-ll1", check := checkCfgLL1 },
  { kind := "cfg-ambiguous", check := checkCfgAmbiguous },
  { kind := "cfg-useful", check := checkCfgUseful }]

end Englib.Cert.Kinds.CoreGrammar
