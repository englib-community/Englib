/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.LR1.Defs
public import Englib.Core.Grammar

/-!
# Context-free grammars: LR(1)

An **LR(1)** grammar is one that a shift-reduce parser reads from left to right, deciding each
step from its state and the next token: the grammars of most programming and configuration
languages, which parser generators (Yacc, Bison and their successors) turn into tables. Many
are not LL(1), for instance those with left-recursive productions such as `E → E + T`.

A certificate gives the automaton of such a parser: its states, each with its LR(1) items
`[A → α • β, la]`, its transitions, and the nullable nonterminals and `FIRST` sets. The checker
verifies that the initial state holds the productions of the start symbol, that every item
leads to its successor through the transitions, that the closure of every item is in its state,
and that the parsing table it builds from the items has one action per state and lookahead (no
shift-reduce or reduce-reduce conflict). The sets and states may be larger than the true ones:
canonical LR(1) and LALR(1) automata both pass when they have no conflict.

Then every string of tokens has **at most one leftmost derivation** (`LR1.unambiguous`), the
same `Unambiguous` as for LL(1) certificates. The proof follows the parser: each derivation of a
string gives a run of the parser that ends by accepting it with that derivation on its stack, and
the parser is deterministic, so two derivations of one string are equal.

LR(1) is a sufficient condition only: an unambiguous grammar may have conflicts (and then fails
the check without being ambiguous).

## Main definitions

* `Grammar.LR1.step`, `Grammar.LR1.exec`: the shift-reduce parser of the automaton, keeping on
  its stack the leftmost derivation of each symbol.

## Main statements

* `Grammar.LR1.parse`: **every leftmost derivation of a string is found by the parser**.
* `Grammar.LR1.unambiguous`: **if the LR(1) check passes, every string of tokens has at most one
  leftmost derivation**, hence at most one parse tree.

## Implementation notes

The parser here is the proof's: the checker never runs it. The parse tree of a symbol is kept as
its leftmost derivation (the productions of its nodes in preorder), which a reduction builds from
the derivations of the symbols it replaces.

## Summary

- Contents: LR(1) items and automata, shift-reduce parsing, conflicts
- Results: **an LR(1) (or LALR(1)) automaton without conflicts proves a grammar unambiguous**
-/

@[expose] public section

namespace Englib

namespace Grammar

variable {G : Cfg}

/-- A derivation of two sequences one after the other splits into a derivation of each. -/
theorem derive_split : ∀ (β rest : List Sym) (ps w : List Nat),
    derive G (β ++ rest) ps = some w → ∃ ps₁ ps₂ w₁ w₂, ps = ps₁ ++ ps₂ ∧ w = w₁ ++ w₂ ∧
      derive G β ps₁ = some w₁ ∧ derive G rest ps₂ = some w₂
  | [], rest, ps, w, h => ⟨[], ps, [], w, rfl, rfl, derive_nil_nil, h⟩
  | .t a :: β, rest, ps, w, h => by
    rw [List.cons_append, derive_t] at h
    obtain ⟨w', h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨ps₁, ps₂, w₁, w₂, rfl, rfl, h₁, h₂⟩ := derive_split β rest ps w' h'
    exact ⟨ps₁, ps₂, a :: w₁, w₂, rfl, rfl, by rw [derive_t, h₁]; rfl, h₂⟩
  | .n _ :: _, _, [], _, h => by simp [derive_n_nil] at h
  | .n A :: β, rest, p :: ps, w, h => by
    rw [List.cons_append, derive_n_cons] at h
    split_ifs at h with hp
    rw [← List.append_assoc] at h
    obtain ⟨ps₁, ps₂, w₁, w₂, rfl, rfl, h₁, h₂⟩ := derive_split (G.rhs p ++ β) rest ps w h
    exact ⟨p :: ps₁, ps₂, w₁, w₂, rfl, rfl, by rw [derive_n_cons_of _ _ hp]; exact h₁, h₂⟩
termination_by β _ ps => (ps.length, β.length)

namespace LR1

variable (c : LR1) (G)

/-- A configuration of the parser: the stack, top first, of states with the leftmost derivation
of the symbol that led to each (empty for a token and for the bottom), and the input left. -/
abbrev Config := List (Nat × List Nat) × List Nat

/-- **One step of the parser**: in the state on top of the stack, with the next token (or the
end) as lookahead, shift the token, or reduce by a production (pop one entry per symbol of its
right side, push the state reached by its left side with the derivation built from theirs), or
stop (accept, error, or a missing transition). -/
def step : Config → Option Config
  | ([], _) => none
  | ((s, x) :: stk, inp) =>
    match c.action s inp.head? with
    | .shift =>
      match inp with
      | b :: rest => (c.goto s (.t b)).map fun s' => ((s', []) :: (s, x) :: stk, rest)
      | [] => none
    | .reduce p =>
      match ((s, x) :: stk).drop (G.rhs p).length with
      | (s₀, y) :: stk' =>
        (c.goto s₀ (.n (G.lhs p))).map fun s' =>
          ((s', p :: ((((s, x) :: stk).take (G.rhs p).length).reverse.flatMap Prod.snd)) ::
            (s₀, y) :: stk', inp)
      | [] => none
    | .accept => none
    | .error => none

/-- `n` steps of the parser, or `none` if it stops before. -/
def exec : Nat → Config → Option Config
  | 0, C => some C
  | n + 1, C => (c.step G C).bind (exec n)

variable {c G}

/-- Running `n + m` steps is running `n` steps, then `m`. -/
lemma exec_add (n m : Nat) (C : Config) :
    c.exec G (n + m) C = (c.exec G n C).bind (c.exec G m) := by
  induction n generalizing C with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, exec, exec, Option.bind_assoc]
    congr 1
    funext D
    exact ih D

/-- **The parser is deterministic**: two runs from one configuration that both stop, stop at the
same configuration. -/
theorem exec_det : ∀ (n m : Nat) (C A B : Config), c.exec G n C = some A → c.step G A = none →
    c.exec G m C = some B → c.step G B = none → A = B
  | 0, 0, C, A, B, hA, _, hB, _ => by simp only [exec, Option.some.injEq] at hA hB; rw [← hA, hB]
  | 0, m + 1, C, A, B, hA, hsA, hB, _ => by
    simp only [exec, Option.some.injEq] at hA
    subst hA
    simp [exec, hsA] at hB
  | n + 1, 0, C, A, B, hA, _, hB, hsB => by
    simp only [exec, Option.some.injEq] at hB
    subst hB
    simp [exec, hsB] at hA
  | n + 1, m + 1, C, A, B, hA, hsA, hB, hsB => by
    simp only [exec] at hA hB
    cases hC : c.step G C with
    | none => simp [hC] at hA
    | some D =>
      rw [hC, Option.bind_some] at hA hB
      exact exec_det n m D A B hA hsA hB hsB

/-- One step as a run. -/
lemma exec_one {C D : Config} (h : c.step G C = some D) : c.exec G 1 C = some D := by
  simp [exec, h]

/-- A reduction by `p` when the top of the stack holds one entry per symbol of its right side
above `(s, x)`. -/
lemma step_reduce {s₂ : Nat} {x₂ : List Nat} {tail : List (Nat × List Nat)} {inp : List Nat}
    {p s s₃ : Nat} {x : List Nat} {stk pushed : List (Nat × List Nat)}
    (ha : c.action s₂ inp.head? = .reduce p) (hstk : (s₂, x₂) :: tail = pushed ++ (s, x) :: stk)
    (hl : pushed.length = (G.rhs p).length) (hg : c.goto s (.n (G.lhs p)) = some s₃) :
    c.step G ((s₂, x₂) :: tail, inp) =
      some ((s₃, p :: pushed.reverse.flatMap Prod.snd) :: (s, x) :: stk, inp) := by
  simp only [step, ha, hstk]
  rw [List.drop_left' hl, List.take_left' hl]
  simp [hg]

/-! ### What the check gives -/

variable {start : Nat}

/-- The parts of the LR(1) check. -/
lemma check_parts (h : c.check G start = true) :
    G.wf start = true ∧ c.sets.nullOk G = true ∧ c.sets.firstOk G = true ∧
      c.prodsOfOk G = true ∧
      (List.range c.nS).all (fun s => (c.items s).all (c.itemsOk G s)) = true ∧
      c.initOk start = true := by
  simpa [check, Bool.and_eq_true, and_assoc] using h

/-- A group of items that passes gives items that pass one by one. -/
lemma itemOk_of_itemsOk {s : Nat} {g : Items} {la : Option Nat} (h : c.itemsOk G s g = true)
    (hla : la ∈ g.las) : c.itemOk G s ⟨g.prod, g.dot, la⟩ = true := by
  simp only [itemsOk, Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  simp only [itemOk, Bool.and_eq_true]
  refine ⟨⟨h₁, h₂⟩, ?_⟩
  generalize (G.rhs g.prod).drop g.dot = l at h₃ ⊢
  cases l with
  | nil =>
    simp only [List.all_eq_true] at h₃
    exact h₃ la hla
  | cons X δ =>
    simp only [Bool.and_eq_true] at h₃ ⊢
    obtain ⟨hg, hX⟩ := h₃
    refine ⟨?_, ?_⟩
    · cases hgo : c.goto s X with
      | none => simp [hgo] at hg
      | some s' =>
        simp only [hgo, List.all_eq_true] at hg ⊢
        exact hg la hla
    · cases X with
      | t b => exact hX
      | n B =>
        simp only [closureOk, List.all_eq_true, List.mem_filter]
        simp only [List.all_eq_true, Bool.and_eq_true, List.mem_filter, List.mem_range,
          Bool.or_eq_true, Bool.not_eq_true'] at hX
        intro p hp la' ⟨hla', hn⟩
        obtain ⟨hfs, hv⟩ := hX p hp
        cases la' with
        | none =>
          simp only [nextOk, Bool.and_eq_true, beq_iff_eq] at hn
          obtain ⟨hnull, rfl⟩ := hn
          rcases hv with hv | hv
          · simp [hnull] at hv
          · exact hv _ hla
        | some b =>
          simp only [nextOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hn
          rcases hn with hn | ⟨hnull, rfl⟩
          · have hb : b < G.nT := by simpa [lookaheads] using hla'
            exact hfs b ⟨hb, hn⟩
          · rcases hv with hv | hv
            · simp [hnull] at hv
            · exact hv _ hla

/-- Every item of a state passes `itemOk` when the check passes. -/
lemma item_ok (h : c.check G start = true) (hm : c.MemSound) {s : Nat} {it : Item}
    (hit : c.mem s it = true) : c.itemOk G s it = true := by
  obtain ⟨hs, g, hg, hp, hd, hla⟩ := hm s it hit
  have := (check_parts h).2.2.2.2.1
  simp only [List.all_eq_true, List.mem_range] at this
  have := itemOk_of_itemsOk (this s hs g hg) hla
  rw [hp, hd] at this
  exact this

/-- Every production is among the productions of its left side. -/
lemma mem_prodsOf (h : c.check G start = true) {p : Nat} (hp : p < G.prods.size) :
    p ∈ c.prodsOf (G.lhs p) := by
  have := (check_parts h).2.2.2.1
  simp only [prodsOfOk, List.all_eq_true, List.mem_range, List.contains_iff_mem] at this
  exact this p hp

/-- The productions use symbols of the grammar. -/
lemma wf_prods (h : c.check G start = true) :
    G.prods.all (fun q => decide (q.1 < G.nN) && q.2.all G.symOk) = true := by
  have := (check_parts h).1
  simp only [Cfg.wf, Bool.and_eq_true] at this
  exact this.2

/-- The right side of a production uses symbols of the grammar. -/
lemma rhs_ok (h : c.check G start = true) {p : Nat} (hp : p < G.prods.size) :
    (G.rhs p).all G.symOk = true := by
  have := prods_all (wf_prods h) hp
  simp only [Bool.and_eq_true] at this
  exact this.2

/-- The lookahead after a derivation of `γ` followed by input that may come after `δ a` may come
after `γ δ a`. -/
lemma nextOk_append (h : c.check G start = true) {γ δ : List Sym} {ps w r : List Nat}
    {a : Option Nat} (hγ : γ.all G.symOk = true) (hd : derive G γ ps = some w)
    (hn : c.nextOk δ a r.head? = true) : c.nextOk (γ ++ δ) a (w ++ r).head? = true := by
  have hp := check_parts h
  obtain ⟨h₁, h₂⟩ := LL1.derive_first (c := c.sets) (wf_prods h) hp.2.1 hp.2.2.1 γ ps w hγ hd
  cases w with
  | cons b w =>
    have := h₁ b w rfl
    simp [nextOk, LL1.firstSeq_append, this]
  | nil =>
    have hnull := h₂ rfl
    simp only [List.nil_append] at hn ⊢
    cases hr : r.head? with
    | none =>
      simp only [nextOk, hr, LL1.nullSeq_append, hnull, Bool.true_and] at hn ⊢
      exact hn
    | some b =>
      simp only [nextOk, hr, LL1.firstSeq_append, LL1.nullSeq_append, hnull,
        Bool.true_and] at hn ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hn ⊢
      tauto

/-- The head of a list followed by more is the same as with one element after it. -/
lemma head_append_singleton {α : Type} (l : List α) (a : α) (m : List α) :
    (l ++ a :: m).head? = (l ++ [a]).head? := by
  cases l <;> simp

/-! ### The run of a derivation -/

/-- **The parser follows a derivation**: from a state with an item `[A → α • γ δ, la]`, a
derivation `ps` of `w` from `γ`, followed by input `r` that may come after `δ la`, makes the
parser read `w` and push one entry per symbol of `γ`, whose derivations together are `ps`, with
the dot moved over `γ` in the item of the new top state. -/
theorem run (h : c.check G start = true) (hm : c.MemSound) :
    ∀ (γ : List Sym) (ps w : List Nat), derive G γ ps = some w →
      ∀ (s : Nat) (x : List Nat) (stk : List (Nat × List Nat)) (r : List Nat) (it : Item)
        (δ : List Sym), c.mem s it = true → (G.rhs it.prod).drop it.dot = γ ++ δ →
        c.nextOk δ it.la r.head? = true → (∀ b ∈ r, b < G.nT) →
        ∃ n pushed, c.exec G n ((s, x) :: stk, w ++ r) = some (pushed ++ (s, x) :: stk, r) ∧
          pushed.length = γ.length ∧ pushed.reverse.flatMap Prod.snd = ps ∧
          ∀ s' x', (pushed ++ [(s, x)]).head? = some (s', x') →
            c.mem s' ⟨it.prod, it.dot + γ.length, it.la⟩ = true
  | [], ps, w, hd, s, x, stk, r, it, δ, hmem, _, _, _ => by
    cases ps with
    | cons _ _ => simp [derive_nil_cons] at hd
    | nil =>
      rw [derive_nil_nil] at hd
      cases hd
      refine ⟨0, [], by simp [exec], rfl, rfl, fun s' x' hs => ?_⟩
      simp only [List.nil_append, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simpa using hmem
  | .t b :: γ, ps, w, hd, s, x, stk, r, it, δ, hmem, hdrop, hnext, hr => by
    rw [derive_t] at hd
    obtain ⟨w', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
    have hok := item_ok h hm hmem
    simp only [itemOk, hdrop, List.cons_append, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨-, hgo, hsh⟩ := hok
    cases hg : c.goto s (.t b) with
    | none => simp [hg] at hgo
    | some s₁ =>
      simp only [hg] at hgo
      have hdrop' : (G.rhs it.prod).drop (it.dot + 1) = γ ++ δ := by
        rw [← List.drop_drop, hdrop]; rfl
      obtain ⟨n, pushed, hex, hlen, hflat, htop⟩ :=
        run h hm γ ps w' hd' s₁ [] ((s, x) :: stk) r ⟨it.prod, it.dot + 1, it.la⟩ δ hgo hdrop'
          hnext hr
      have hst : c.step G ((s, x) :: stk, (b :: w') ++ r) =
          some ((s₁, []) :: (s, x) :: stk, w' ++ r) := by
        simp [step, hsh, hg]
      refine ⟨1 + n, pushed ++ [(s₁, [])], ?_, by simp [hlen], by simp [hflat], ?_⟩
      · rw [exec_add, exec_one hst, Option.bind_some, hex]
        simp
      · intro s' x' hs
        rw [List.append_assoc, List.singleton_append, head_append_singleton] at hs
        have := htop s' x' hs
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
  | .n _ :: _, [], _, hd, _, _, _, _, _, _, _, _, _, _ => by simp [derive_n_nil] at hd
  | .n A :: γ, p :: ps, w, hd, s, x, stk, r, it, δ, hmem, hdrop, hnext, hr => by
    rw [derive_n_cons] at hd
    split_ifs at hd with hp
    obtain ⟨hpn, hA⟩ := hp
    obtain ⟨ps₁, ps₂, w₁, w₂, hps, rfl, hd₁, hd₂⟩ := derive_split (G.rhs p) γ ps w hd
    have hok := item_ok h hm hmem
    simp only [itemOk, hdrop, List.cons_append, Bool.and_eq_true] at hok
    obtain ⟨⟨hip, -⟩, hgo, hcl⟩ := hok
    -- the symbols after the dot are symbols of the grammar
    have hall : (Sym.n A :: (γ ++ δ)).all G.symOk = true := by
      rw [← List.cons_append, ← hdrop]
      have := rhs_ok h (of_decide_eq_true hip)
      simp only [List.all_eq_true] at this ⊢
      exact fun X hX => this X (List.mem_of_mem_drop hX)
    have hγ : γ.all G.symOk = true := by
      simp only [List.all_cons, List.all_append, Bool.and_eq_true] at hall
      exact hall.2.1
    -- the lookahead after the right side of `p`
    have hw₂ : ∀ b ∈ w₂ ++ r, b < G.nT := by
      intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact derive_lt (wf_prods h) γ ps₂ w₂ hγ hd₂ b hb
      · exact hr b hb
    have hla : (w₂ ++ r).head? ∈ lookaheads G := by
      cases hh : (w₂ ++ r).head? with
      | none => simp [lookaheads]
      | some b =>
        have : b < G.nT := hw₂ b (List.mem_of_head? hh)
        simp [lookaheads, this]
    have hn₁ := nextOk_append h hγ hd₂ hnext
    have hmem₁ : c.mem s ⟨p, 0, (w₂ ++ r).head?⟩ = true := by
      simp only [closureOk, List.all_eq_true, List.mem_filter] at hcl
      exact hcl p (hA ▸ mem_prodsOf h hpn) _ ⟨hla, hn₁⟩
    obtain ⟨n₁, pushed₁, hex₁, hlen₁, hflat₁, htop₁⟩ :=
      run h hm (G.rhs p) ps₁ w₁ hd₁ s x stk (w₂ ++ r) ⟨p, 0, (w₂ ++ r).head?⟩ [] hmem₁
        (by simp) (by cases (w₂ ++ r).head? <;> simp [nextOk, LL1.nullSeq, LL1.firstSeq])
        hw₂
    -- the reduction by `p`
    cases hg : c.goto s (.n A) with
    | none => simp [hg] at hgo
    | some s₃ =>
      simp only [hg] at hgo
      obtain ⟨⟨s₂, x₂⟩, tail, hstk⟩ : ∃ e tail, pushed₁ ++ (s, x) :: stk = e :: tail := by
        cases pushed₁ with
        | nil => exact ⟨(s, x), stk, rfl⟩
        | cons e l => exact ⟨e, l ++ (s, x) :: stk, rfl⟩
      have hmem₂ := htop₁ s₂ x₂ (by
        rw [← head_append_singleton pushed₁ (s, x) stk, hstk]; rfl)
      have hred := item_ok h hm hmem₂
      simp only [itemOk, Nat.zero_add, List.drop_length, Bool.and_eq_true, beq_iff_eq] at hred
      have hst := step_reduce (c := c) (G := G) (inp := w₂ ++ r) hred.2 hstk.symm hlen₁
        (by rw [hA, hg])
      rw [hflat₁] at hst
      have hdrop' : (G.rhs it.prod).drop (it.dot + 1) = γ ++ δ := by
        rw [← List.drop_drop, hdrop]; rfl
      obtain ⟨n₂, pushed₂, hex₂, hlen₂, hflat₂, htop₂⟩ :=
        run h hm γ ps₂ w₂ hd₂ s₃ (p :: ps₁) ((s, x) :: stk) r ⟨it.prod, it.dot + 1, it.la⟩ δ hgo
          hdrop' hnext hr
      refine ⟨n₁ + 1 + n₂, pushed₂ ++ [(s₃, p :: ps₁)], ?_, by simp [hlen₂], by simp [hflat₂, hps],
        ?_⟩
      · rw [exec_add, exec_add, List.append_assoc, hex₁, Option.bind_some, hstk,
          exec_one hst, Option.bind_some, hex₂]
        simp
      · intro s' x' hs
        rw [List.append_assoc, List.singleton_append, head_append_singleton] at hs
        have := htop₂ s' x' hs
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
termination_by γ ps => (ps.length, γ.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp)
    | (apply Prod.Lex.left; subst_vars; simp; omega)

/-- **The parser finds every derivation**: a leftmost derivation `q` of `w` from the start
symbol makes the parser, from its initial state, stop with `q` on its stack and nothing left to
read. -/
theorem parse (h : c.check G start = true) (hm : c.MemSound) {q w : List Nat}
    (hd : derive G [.n start] q = some w) : ∃ n g,
      c.exec G n ([(c.init, [])], w) = some ([(g, q), (c.init, [])], []) ∧
        c.step G ([(g, q), (c.init, [])], []) = none := by
  cases q with
  | nil => simp [derive_n_nil] at hd
  | cons p ps =>
    rw [derive_n_cons] at hd
    split_ifs at hd with hp
    obtain ⟨hpn, hS⟩ := hp
    rw [List.append_nil] at hd
    have hinit := (check_parts h).2.2.2.2.2
    simp only [initOk, Bool.and_eq_true, List.all_eq_true] at hinit
    obtain ⟨hstart, hacc⟩ := hinit
    have hmem : c.mem c.init ⟨p, 0, none⟩ = true := hstart p (hS ▸ mem_prodsOf h hpn)
    obtain ⟨n, pushed, hex, hlen, hflat, htop⟩ :=
      run h hm (G.rhs p) ps w hd c.init [] [] [] ⟨p, 0, none⟩ [] hmem (by simp)
        (by simp [nextOk, LL1.nullSeq]) (by simp)
    cases hg : c.goto c.init (.n start) with
    | none => simp [hg] at hacc
    | some g =>
      simp only [hg, beq_iff_eq] at hacc
      obtain ⟨⟨s₂, x₂⟩, tail, hstk⟩ : ∃ e tail, pushed ++ [(c.init, [])] = e :: tail := by
        cases pushed with
        | nil => exact ⟨(c.init, []), [], rfl⟩
        | cons e l => exact ⟨e, l ++ [(c.init, [])], rfl⟩
      have hmem₂ := htop s₂ x₂ (by rw [hstk]; rfl)
      have hred := item_ok h hm hmem₂
      simp only [itemOk, Nat.zero_add, List.drop_length, Bool.and_eq_true, beq_iff_eq] at hred
      have hst := step_reduce (c := c) (G := G) (inp := []) (stk := []) hred.2 hstk.symm hlen
        (by rw [hS, hg])
      rw [hflat] at hst
      refine ⟨n + 1, g, ?_, by simp [step, hacc]⟩
      rw [exec_add, List.append_nil] at *
      rw [hex, Option.bind_some, hstk, exec_one hst]

/-- **If the LR(1) check passes, the grammar is unambiguous**: every string of tokens has at
most one leftmost derivation from the start symbol, hence at most one parse tree. -/
theorem unambiguous (h : c.check G start = true) (hm : c.MemSound) : Unambiguous G start := by
  intro q₁ q₂ w h₁ h₂
  obtain ⟨n₁, g₁, he₁, hs₁⟩ := parse h hm h₁
  obtain ⟨n₂, g₂, he₂, hs₂⟩ := parse h hm h₂
  have := exec_det n₁ n₂ _ _ _ he₁ hs₁ he₂ hs₂
  simp only [Prod.mk.injEq, List.cons.injEq] at this
  exact this.1.1.2

/-- An LR(1) grammar has no ambiguity witness. -/
theorem not_ambiguous_of_check (h : c.check G start = true) (hm : c.MemSound) :
    ¬ Ambiguous G start :=
  not_ambiguous (unambiguous h hm)

end LR1

end Grammar

end Englib
