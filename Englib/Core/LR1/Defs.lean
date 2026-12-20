/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Grammar.Defs

/-!
# LR(1) automata: definitions

The definitions of `Englib.Core.LR1` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Grammar

/-- An LR(1) item `[A → α • β, la]`: production `prod`, the dot after its first `dot` symbols,
and the lookahead `la` (a token, or `none` for the end of the input). -/
structure Item where
  /-- The production. -/
  prod : Nat
  /-- How many symbols of its right side are before the dot. -/
  dot : Nat
  /-- The lookahead: the token expected after the production, or `none` for the end. -/
  la : Option Nat
  deriving DecidableEq, Hashable, Repr

/-- The items of a state with one production and dot, `[A → α • β, la]` for each lookahead `la`
of `las`: they are checked together. -/
structure Items where
  /-- The production. -/
  prod : Nat
  /-- How many symbols of its right side are before the dot. -/
  dot : Nat
  /-- The lookaheads. -/
  las : List (Option Nat)

/-- What an LR parser does in a state, given the lookahead. -/
inductive Action where
  /-- Read the token and push the state reached by it. -/
  | shift
  /-- Replace the right side of production `p`, on top of the stack, by its left side. -/
  | reduce (p : Nat)
  /-- Stop: the input is a sentence of the grammar. -/
  | accept
  /-- Stop: the input is not a sentence (or the table has no entry). -/
  | error
  deriving DecidableEq, Repr

/-- An LR(1) automaton with the sets that justify it: the nullable nonterminals and `FIRST`
(the checker needs them only to contain the true ones), the productions of each nonterminal,
the states with their items, the transitions, the parsing table and the initial state. The
parsing table is a function, so a state has one action per lookahead: no conflicts. -/
structure LR1 where
  /-- `A` may derive the empty string. -/
  null : Nat → Bool
  /-- Token `b` may begin a string derived from `A`. -/
  first : Nat → Nat → Bool
  /-- The productions of each nonterminal (the checker verifies that none is missing). -/
  prodsOf : Nat → List Nat
  /-- The number of states. -/
  nS : Nat
  /-- The items of each state, grouped by production and dot. -/
  items : Nat → List Items
  /-- Whether a state has an item: the same as membership in `items`, but fast. -/
  mem : Nat → Item → Bool
  /-- The transitions: the state reached from a state by a symbol. -/
  goto : Nat → Sym → Option Nat
  /-- The parsing table: the action of a state for a lookahead. -/
  action : Nat → Option Nat → Action
  /-- The initial state. -/
  init : Nat

namespace LR1

variable (c : LR1) (G : Cfg)

/-- The sets of `c` as LL(1) sets (without `FOLLOW` and table), to reuse their definitions. -/
def sets : LL1 := { null := c.null, first := c.first, follow := fun _ _ => false,
                    table := fun _ _ => none }

/-- The lookahead `la` may come after the symbols `δ` followed by the lookahead `a`: it may begin
a string derived from `δ`, or `δ` may vanish and `la` is `a`. -/
def nextOk (δ : List Sym) (a la : Option Nat) : Bool :=
  match la with
  | some b => c.sets.firstSeq δ b || (c.sets.nullSeq δ && a == some b)
  | none => c.sets.nullSeq δ && a == none

/-- `prodsOf A` holds every production of `A` (others are harmless: their items would fail). -/
def prodsOfOk : Bool :=
  (List.range G.prods.size).all fun p => (c.prodsOf (G.lhs p)).contains p

/-- The closure of an item `[A → α • B δ, a]` of state `s`: every `[B → • γ, la]` with `la` able
to come after `δ a` is in `s`. -/
def closureOk (s B : Nat) (δ : List Sym) (a : Option Nat) : Bool :=
  let las := (lookaheads G).filter (c.nextOk δ a)
  (c.prodsOf B).all fun p => las.all fun la => c.mem s ⟨p, 0, la⟩

/-- An item of state `s` is consistent with the automaton: its production exists; if the dot is
at the end, the table reduces by it on its lookahead; otherwise the symbol after the dot leads to
a state with the dot moved over it, a token after the dot is shifted, and a nonterminal after
the dot has its closure in `s`. -/
def itemOk (s : Nat) (it : Item) : Bool :=
  decide (it.prod < G.prods.size) && decide (it.dot ≤ (G.rhs it.prod).length) &&
    match (G.rhs it.prod).drop it.dot with
    | [] => c.action s it.la == .reduce it.prod
    | X :: δ =>
      (match c.goto s X with
        | some s' => c.mem s' ⟨it.prod, it.dot + 1, it.la⟩
        | none => false) &&
      match X with
      | .t b => c.action s (some b) == .shift
      | .n B => c.closureOk G s B δ it.la

/-- The items of a group of state `s` are consistent with the automaton (as `itemOk` says, for
each lookahead), with `FIRST` of what follows the nonterminal after the dot computed once. -/
def itemsOk (s : Nat) (g : Items) : Bool :=
  decide (g.prod < G.prods.size) && decide (g.dot ≤ (G.rhs g.prod).length) &&
    match (G.rhs g.prod).drop g.dot with
    | [] => g.las.all fun la => c.action s la == .reduce g.prod
    | X :: δ =>
      (match c.goto s X with
        | some s' => g.las.all fun la => c.mem s' ⟨g.prod, g.dot + 1, la⟩
        | none => false) &&
      match X with
      | .t b => c.action s (some b) == .shift
      | .n B =>
        let fs := (List.range G.nT).filter (c.sets.firstSeq δ)
        let vanish := c.sets.nullSeq δ
        (c.prodsOf B).all fun p =>
          fs.all (fun b => c.mem s ⟨p, 0, some b⟩) &&
            (!vanish || g.las.all fun la => c.mem s ⟨p, 0, la⟩)

/-- The initial state holds `[S → • γ, end]` for every production of the start symbol `S`, and
the state reached from it by `S` accepts at the end of the input. -/
def initOk (start : Nat) : Bool :=
  (c.prodsOf start).all (fun p => c.mem c.init ⟨p, 0, none⟩) &&
    match c.goto c.init (.n start) with
    | some g => c.action g none == .accept
    | none => false

/-- **The LR(1) check**: the grammar is well formed, the sets are closed under its productions,
`prodsOf` is right, every group of items of every state is consistent, and the initial state
starts the start symbol and accepts after it. Since the table is a function, passing means no
conflicts. -/
def check (start : Nat) : Bool :=
  G.wf start && c.sets.nullOk G && c.sets.firstOk G && c.prodsOfOk G &&
    (List.range c.nS).all (fun s => (c.items s).all (c.itemsOk G s)) && c.initOk start

/-- `mem` agrees with `items` and names only states of the automaton (the checker builds `mem`
from `items`, so this holds by construction). -/
def MemSound : Prop :=
  ∀ s it, c.mem s it = true → s < c.nS ∧
    ∃ g ∈ c.items s, g.prod = it.prod ∧ g.dot = it.dot ∧ it.la ∈ g.las

end LR1

end Grammar

end Englib
