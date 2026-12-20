/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Context-free grammars: definitions

The definitions of `Englib.Core.Grammar` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Grammar

/-- A symbol of a grammar: terminal `t a` or nonterminal `n A`, numbered from 0. -/
inductive Sym where
  /-- Terminal number `a` (a token). -/
  | t (a : Nat)
  /-- Nonterminal number `A`. -/
  | n (A : Nat)
  deriving DecidableEq, Repr

/-- A context-free grammar over tokens: `nT` terminals, `nN` nonterminals, and productions
`A → X₁ … Xₖ` (left side, right side), numbered by their place in `prods`. -/
structure Cfg where
  /-- The number of terminals. -/
  nT : Nat
  /-- The number of nonterminals. -/
  nN : Nat
  /-- The productions: left side and right side. -/
  prods : Array (Nat × List Sym)

namespace Cfg

variable (G : Cfg)

/-- The left side of production `p`. -/
def lhs (p : Nat) : Nat := (G.prods.getD p (0, [])).1

/-- The right side of production `p`. -/
def rhs (p : Nat) : List Sym := (G.prods.getD p (0, [])).2

/-- A symbol names a terminal or nonterminal of the grammar. -/
def symOk : Sym → Bool
  | .t a => decide (a < G.nT)
  | .n A => decide (A < G.nN)

/-- Every production uses symbols of the grammar, and `start` is a nonterminal of it. -/
def wf (start : Nat) : Bool :=
  decide (start < G.nN) && G.prods.all fun q => decide (q.1 < G.nN) && q.2.all G.symOk

end Cfg

/-- **A leftmost derivation**: from the symbols `st` (left first), expanding the leftmost
nonterminal by the productions `ps` in order, the tokens derived, or `none` if `ps` does not fit
(a production of another nonterminal, too few or too many productions). -/
def derive (G : Cfg) : List Sym → List Nat → Option (List Nat)
  | [], [] => some []
  | [], _ :: _ => none
  | .t a :: st, ps => (derive G st ps).map (a :: ·)
  | .n _ :: _, [] => none
  | .n A :: st, p :: ps =>
    if p < G.prods.size ∧ G.lhs p = A then derive G (G.rhs p ++ st) ps else none
termination_by st ps => (ps.length, st.length)

/-- Sets for an LL(1) proof: the nullable nonterminals, `FIRST(A)` (the tokens that can begin a
string derived from `A`), `FOLLOW(A)` (`some b`: token `b` can follow `A`; `none`: the end of
the input can), and the LL(1) table (`A` and a lookahead to a production). The checker needs
the sets only to contain the true ones. -/
structure LL1 where
  /-- `A` may derive the empty string. -/
  null : Nat → Bool
  /-- Token `b` may begin a string derived from `A`. -/
  first : Nat → Nat → Bool
  /-- The lookahead (a token, or `none` for the end) may follow `A`. -/
  follow : Nat → Option Nat → Bool
  /-- The production to expand `A` with, given the lookahead. -/
  table : Nat → Option Nat → Option Nat

namespace LL1

variable (c : LL1)

/-- A symbol may derive the empty string (never a terminal). -/
def symNull : Sym → Bool
  | .t _ => false
  | .n A => c.null A

/-- Token `b` may begin a string derived from a symbol. -/
def symFirst : Sym → Nat → Bool
  | .t a, b => a == b
  | .n A, b => c.first A b

/-- Every symbol of a sequence may derive the empty string. -/
def nullSeq (γ : List Sym) : Bool := γ.all c.symNull

/-- Token `b` may begin a string derived from a sequence of symbols. -/
def firstSeq : List Sym → Nat → Bool
  | [], _ => false
  | X :: γ, b => c.symFirst X b || (c.symNull X && firstSeq γ b)

/-- Production `p` is predicted by the lookahead `la`: `la` may begin a string derived from its
right side, or the right side may vanish and `la` may follow its left side. -/
def predict (G : Cfg) (p : Nat) : Option Nat → Bool
  | some b => c.firstSeq (G.rhs p) b || (c.nullSeq (G.rhs p) && c.follow (G.lhs p) (some b))
  | none => c.nullSeq (G.rhs p) && c.follow (G.lhs p) none

end LL1

/-- The lookaheads: the end of the input and every token. -/
def lookaheads (G : Cfg) : List (Option Nat) := none :: (List.range G.nT).map some

namespace LL1

variable (c : LL1) (G : Cfg)

/-- A production whose right side may vanish has a nullable left side. -/
def nullOk : Bool := G.prods.all fun q => !c.nullSeq q.2 || c.null q.1

/-- What may begin the right side of a production may begin its left side. -/
def firstOk : Bool :=
  G.prods.all fun q => (List.range G.nT).all fun b => !c.firstSeq q.2 b || c.first q.1 b

/-- For `A → β X δ`: what may begin `δ` may follow `X`, and if `δ` may vanish, what may follow
`A` may follow `X`. -/
def followOk : Bool :=
  G.prods.all fun q => (List.range q.2.length).all fun i =>
    match q.2[i]? with
    | some (.n X) =>
      let δ := q.2.drop (i + 1)
      (List.range G.nT).all (fun b => !c.firstSeq δ b || c.follow X (some b)) &&
        (!c.nullSeq δ || (lookaheads G).all fun la => !c.follow q.1 la || c.follow X la)
    | _ => true

/-- Every lookahead that predicts a production leads to it in the table: so no two productions
of a nonterminal share a lookahead. -/
def tableOk : Bool :=
  (List.range G.prods.size).all fun p =>
    (lookaheads G).all fun la => !c.predict G p la || c.table (G.lhs p) la == some p

/-- **The LL(1) check**: the grammar is well formed, the sets are closed under its productions,
the end of the input may follow `start`, and the table is consistent. -/
def check (start : Nat) : Bool :=
  G.wf start && c.nullOk G && c.firstOk G && c.followOk G && c.follow start none && c.tableOk G

end LL1

/-- A certificate that every production is **useful**: for each nonterminal `A`, a production
`prodOf A` of `A` whose right side has only terminals and nonterminals of lower `rank` (so `A`
derives a string of tokens), and, for each nonterminal other than the start, a production
`parent A` whose right side contains `A` and whose left side has a lower `depth` (so `A` is
reachable from the start). -/
structure Useful where
  /-- A production of `A` that derives a string of tokens. -/
  prodOf : Nat → Nat
  /-- The rank of `A`: the nonterminals in the right side of `prodOf A` have lower ranks. -/
  rank : Nat → Nat
  /-- A production in whose right side `A` appears (any value for the start). -/
  parent : Nat → Nat
  /-- The depth of `A`: the left side of `parent A` has a lower depth. -/
  depth : Nat → Nat

namespace Useful

variable (c : Useful) (G : Cfg)

/-- `prodOf A` is a production of `A` whose nonterminals have lower ranks than `A`. -/
def prodOk (A : Nat) : Bool :=
  let p := c.prodOf A
  decide (p < G.prods.size) && G.lhs p == A &&
    (G.rhs p).all fun
      | .t _ => true
      | .n B => decide (c.rank B < c.rank A)

/-- `A` is the start, or appears in the right side of `parent A`, whose left side has a lower
depth. -/
def reachOk (start A : Nat) : Bool :=
  A == start ||
    let p := c.parent A
    decide (p < G.prods.size) && decide (c.depth (G.lhs p) < c.depth A) &&
      (G.rhs p).contains (.n A)

/-- **The usefulness check**: the grammar is well formed, every nonterminal derives a string of
tokens, and every nonterminal is reachable from `start`. Linear in the size of the grammar. -/
def check (start : Nat) : Bool :=
  G.wf start && (List.range G.nN).all (c.prodOk G) && (List.range G.nN).all (c.reachOk G start)

end Useful

end Grammar

end Englib
