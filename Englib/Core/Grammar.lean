/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Grammar.Defs
public import Mathlib.Data.List.Basic

/-!
# Context-free grammars: ambiguity and LL(1)

A context-free grammar describes a language (G-code, a PLC language, a modelling language, a
configuration file) over tokens: productions `A → X₁ … Xₖ` from a start symbol. It is
**ambiguous** if some string of tokens has two parse trees, that is two different leftmost
derivations (`derive`): then a parser must choose one by rules outside the grammar, and two
tools may read the same text differently. Whether a grammar is ambiguous cannot be decided in
general (Cantor 1962; Floyd 1962), but each answer has a certificate:

* **ambiguous**: a string with two leftmost derivations, which the checker replays;
* **unambiguous**, when the grammar is LL(1): the nullable nonterminals, the sets `FIRST` and
  `FOLLOW`, and the LL(1) table. The checker verifies that the sets are closed under the
  productions (so they contain the true ones, whatever produced them) and that each lookahead
  that predicts a production leads to it in the table (so no two productions of a nonterminal
  share a lookahead). Then every string has at most one leftmost derivation (`unambiguous`).

LL(1) is a sufficient condition only: an unambiguous grammar that is not LL(1) fails the check
without being ambiguous.

## Main definitions

* `Grammar.Ambiguous`, `Grammar.Unambiguous`: of a grammar from a start symbol.

## Main statements

* `Grammar.LL1.unambiguous`: **if the LL(1) check passes, every string of tokens has at most one
  leftmost derivation**, hence at most one parse tree.
* `Grammar.not_ambiguous_of_check`: an LL(1) grammar has no ambiguity witness.

## Implementation notes

A parse tree is identified with its leftmost derivation, the productions of its nodes in
preorder; the two determine each other. The grammar is over tokens: how characters become
tokens (the lexer, and whether keywords are reserved) is not checked here.

## Summary

- Contents: context-free grammars, leftmost derivations, ambiguity witnesses, LL(1) sets and
  tables
- Results: **an LL(1) certificate proves a grammar unambiguous**; two derivations prove it
  ambiguous
-/

@[expose] public section

namespace Englib

namespace Grammar

/-- A grammar is **ambiguous** from `S` if some string of tokens has two different leftmost
derivations from `S`. -/
def Ambiguous (G : Cfg) (S : Nat) : Prop :=
  ∃ q₁ q₂ w, q₁ ≠ q₂ ∧ derive G [.n S] q₁ = some w ∧ derive G [.n S] q₂ = some w

/-- A grammar is **unambiguous** from `S` if every string of tokens has at most one leftmost
derivation from `S`. -/
def Unambiguous (G : Cfg) (S : Nat) : Prop :=
  ∀ q₁ q₂ w, derive G [.n S] q₁ = some w → derive G [.n S] q₂ = some w → q₁ = q₂

theorem not_ambiguous {G : Cfg} {S : Nat} (h : Unambiguous G S) : ¬ Ambiguous G S := by
  rintro ⟨q₁, q₂, w, hne, h₁, h₂⟩
  exact hne (h q₁ q₂ w h₁ h₂)

variable {G : Cfg}

lemma prods_all {f : Nat × List Sym → Bool} (h : G.prods.all f = true) {p : Nat}
    (hp : p < G.prods.size) : f (G.lhs p, G.rhs p) = true := by
  have := (Array.all_eq_true.1 h) p hp
  simpa [Cfg.lhs, Cfg.rhs, Array.getD_eq_getD_getElem?, hp] using this

/-! ### Derivations -/

lemma derive_nil_nil : derive G [] [] = some [] := by simp [derive]

lemma derive_nil_cons (p : Nat) (q : List Nat) : derive G [] (p :: q) = none := by
  simp [derive]

lemma derive_t (a : Nat) (st : List Sym) (q : List Nat) :
    derive G (.t a :: st) q = (derive G st q).map (a :: ·) := by
  rw [derive]

lemma derive_n_nil (A : Nat) (st : List Sym) : derive G (.n A :: st) [] = none := by
  simp [derive]

lemma derive_n_cons (A : Nat) (st : List Sym) (p : Nat) (q : List Nat) :
    derive G (.n A :: st) (p :: q) =
      if p < G.prods.size ∧ G.lhs p = A then derive G (G.rhs p ++ st) q else none := by
  rw [derive]

/-- The tokens derived from symbols of the grammar are tokens of the grammar. -/
theorem derive_lt (hG : G.prods.all (fun q => decide (q.1 < G.nN) && q.2.all G.symOk) = true) :
    ∀ (st : List Sym) (q w : List Nat), st.all G.symOk = true → derive G st q = some w →
      ∀ b ∈ w, b < G.nT
  | [], [], w, _, h, b, hb => by
    rw [derive_nil_nil] at h; cases h; simp at hb
  | [], _ :: _, _, _, h, _, _ => by simp [derive_nil_cons] at h
  | .t a :: st, q, w, hs, h, b, hb => by
    rw [derive_t] at h
    obtain ⟨w', h', rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [List.all_cons, Bool.and_eq_true, Cfg.symOk, decide_eq_true_eq] at hs
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hs.1
    · exact derive_lt hG st q w' hs.2 h' b hb
  | .n _ :: _, [], _, _, h, _, _ => by simp [derive_n_nil] at h
  | .n A :: st, p :: q, w, hs, h, b, hb => by
    rw [derive_n_cons] at h
    split_ifs at h with hp
    have hq := prods_all hG hp.1
    simp only [Bool.and_eq_true] at hq
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact derive_lt hG (G.rhs p ++ st) q w (by simp [List.all_append, hq.2, hs.2]) h b hb
termination_by st q => (q.length, st.length)

/-! ### Sets -/

namespace LL1

variable (c : LL1)

lemma nullSeq_append (γ δ : List Sym) :
    c.nullSeq (γ ++ δ) = (c.nullSeq γ && c.nullSeq δ) := by
  simp [nullSeq, List.all_append]

lemma firstSeq_append (γ δ : List Sym) (b : Nat) :
    c.firstSeq (γ ++ δ) b = (c.firstSeq γ b || (c.nullSeq γ && c.firstSeq δ b)) := by
  induction γ with
  | nil => simp [firstSeq, nullSeq]
  | cons X γ ih =>
    simp only [List.cons_append, firstSeq, ih, nullSeq, List.all_cons]
    cases c.symFirst X b <;> cases c.symNull X <;> simp

variable {c}

/-- What a derivation gives starts as the sets say: the first token is in `FIRST`, and an empty
string comes only from nullable symbols. -/
theorem derive_first (hG : G.prods.all (fun q => decide (q.1 < G.nN) && q.2.all G.symOk) = true)
    (hn : c.nullOk G = true) (hf : c.firstOk G = true) :
    ∀ (st : List Sym) (q w : List Nat), st.all G.symOk = true → derive G st q = some w →
      (∀ b w', w = b :: w' → c.firstSeq st b = true) ∧ (w = [] → c.nullSeq st = true)
  | [], [], w, _, h => by
    rw [derive_nil_nil] at h; cases h; simp [nullSeq]
  | [], _ :: _, _, _, h => by simp [derive_nil_cons] at h
  | .t a :: st, q, w, _, h => by
    rw [derive_t] at h
    obtain ⟨w', _, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨fun b w'' hw => ?_, fun hw => by simp at hw⟩
    cases hw
    simp [firstSeq, symFirst]
  | .n _ :: _, [], _, _, h => by simp [derive_n_nil] at h
  | .n A :: st, p :: q, w, hs, h => by
    rw [derive_n_cons] at h
    split_ifs at h with hp
    obtain ⟨hp, hA⟩ := hp
    have hq := prods_all hG hp
    simp only [Bool.and_eq_true] at hq
    simp only [List.all_cons, Bool.and_eq_true] at hs
    have hr : (G.rhs p ++ st).all G.symOk = true := by simp [List.all_append, hq.2, hs.2]
    obtain ⟨ih1, ih2⟩ := derive_first hG hn hf (G.rhs p ++ st) q w hr h
    have hnull := prods_all hn hp
    have hfirst := prods_all hf hp
    simp only [hA] at hnull hfirst
    refine ⟨fun b w' hw => ?_, fun hw => ?_⟩
    · have h1 := ih1 b w' hw
      rw [firstSeq_append] at h1
      have hb : b < G.nT := derive_lt hG _ q w hr h b (by simp [hw])
      simp only [firstSeq, symFirst, symNull]
      rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
      · simp only [List.all_eq_true, List.mem_range] at hfirst
        have := hfirst b hb
        simp [h1] at this
        simp [this]
      · simp only [Bool.and_eq_true] at h1
        simp only [Bool.or_eq_true_iff, Bool.not_eq_true'] at hnull
        rcases hnull with hnull | hnull
        · simp [hnull] at h1
        · simp [hnull, h1.2]
    · have h2 := ih2 hw
      rw [nullSeq_append] at h2
      simp only [Bool.and_eq_true] at h2
      simp only [Bool.or_eq_true_iff, Bool.not_eq_true'] at hnull
      rcases hnull with hnull | hnull
      · simp [h2.1] at hnull
      · simp only [nullSeq, List.all_cons, symNull, hnull, Bool.true_and]
        exact h2.2
termination_by st q => (q.length, st.length)

/-! ### The context of a stack -/

/-- What may follow each nonterminal of a stack does follow it in `FOLLOW`: what may begin the
rest of the stack, and the end of the input if the rest may vanish. -/
def Ctx (c : LL1) (G : Cfg) (st : List Sym) : Prop :=
  ∀ i X, st[i]? = some (.n X) →
    (∀ b, b < G.nT → c.firstSeq (st.drop (i + 1)) b = true → c.follow X (some b) = true) ∧
      (c.nullSeq (st.drop (i + 1)) = true → c.follow X none = true)

lemma ctx_tail {Y : Sym} {st : List Sym} (h : Ctx c G (Y :: st)) : Ctx c G st := by
  intro i X hi
  exact h (i + 1) X (by simpa using hi)

lemma mem_lookaheads_some {b : Nat} (hb : b < G.nT) : some b ∈ lookaheads G := by
  simp [lookaheads, hb]

lemma ctx_expand (hfo : c.followOk G = true) {p : Nat} (hp : p < G.prods.size) {A : Nat}
    (hA : G.lhs p = A) {st : List Sym} (h : Ctx c G (.n A :: st)) :
    Ctx c G (G.rhs p ++ st) := by
  intro i X hi
  have h0 := h 0 A rfl
  by_cases hlt : i < (G.rhs p).length
  · rw [List.getElem?_append_left hlt] at hi
    have hd : (G.rhs p ++ st).drop (i + 1) = (G.rhs p).drop (i + 1) ++ st :=
      List.drop_append_of_le_length (by omega)
    rw [hd]
    have hq := prods_all hfo hp
    simp only [List.all_eq_true, List.mem_range] at hq
    have hi' := hq i hlt
    simp only [hi, hA, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true_iff,
      Bool.not_eq_true'] at hi'
    obtain ⟨hF, hN⟩ := hi'
    refine ⟨fun b hb h1 => ?_, fun h1 => ?_⟩
    · rw [firstSeq_append] at h1
      rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
      · rcases hF b (List.mem_range.2 hb) with h2 | h2
        · simp [h1] at h2
        · exact h2
      · simp only [Bool.and_eq_true] at h1
        rcases hN with h2 | h2
        · simp [h1.1] at h2
        · rcases h2 (some b) (mem_lookaheads_some hb) with h3 | h3
          · simp [h0.1 b hb h1.2] at h3
          · exact h3
    · rw [nullSeq_append] at h1
      simp only [Bool.and_eq_true] at h1
      rcases hN with h2 | h2
      · simp [h1.1] at h2
      · rcases h2 none (by simp [lookaheads]) with h3 | h3
        · simp [h0.2 h1.2] at h3
        · exact h3
  · have hle : (G.rhs p).length ≤ i := by omega
    rw [List.getElem?_append_right hle] at hi
    have hd : (G.rhs p ++ st).drop (i + 1) = st.drop (i + 1 - (G.rhs p).length) := by
      rw [List.drop_append]
      simp [List.drop_eq_nil_of_le (show (G.rhs p).length ≤ i + 1 by omega)]
    rw [hd]
    have := h (i - (G.rhs p).length + 1) X (by simpa using hi)
    simpa [show i - (G.rhs p).length + 1 = i + 1 - (G.rhs p).length by omega] using this

/-! ### Uniqueness -/

/-- **In an LL(1) context, the derivation of a string is unique.** -/
theorem uniq (hG : G.prods.all (fun q => decide (q.1 < G.nN) && q.2.all G.symOk) = true)
    (hn : c.nullOk G = true) (hf : c.firstOk G = true) (hfo : c.followOk G = true)
    (ht : c.tableOk G = true) :
    ∀ (st : List Sym) (q₁ q₂ w : List Nat), st.all G.symOk = true → Ctx c G st →
      derive G st q₁ = some w → derive G st q₂ = some w → q₁ = q₂
  | [], [], [], _, _, _, _, _ => rfl
  | [], [], _ :: _, _, _, _, _, h₂ => by simp [derive_nil_cons] at h₂
  | [], _ :: _, _, _, _, _, h₁, _ => by simp [derive_nil_cons] at h₁
  | .t a :: st, q₁, q₂, w, hs, hc, h₁, h₂ => by
    rw [derive_t] at h₁ h₂
    obtain ⟨w₁, h₁', rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨w₂, h₂', hw⟩ := Option.map_eq_some_iff.1 h₂
    cases hw
    simp only [List.all_cons, Bool.and_eq_true] at hs
    exact uniq hG hn hf hfo ht st q₁ q₂ w₁ hs.2 (ctx_tail hc) h₁' h₂'
  | .n _ :: _, [], _, _, _, _, h₁, _ => by simp [derive_n_nil] at h₁
  | .n _ :: _, _ :: _, [], _, _, _, _, h₂ => by simp [derive_n_nil] at h₂
  | .n A :: st, p₁ :: r₁, p₂ :: r₂, w, hs, hc, h₁, h₂ => by
    rw [derive_n_cons] at h₁ h₂
    split_ifs at h₁ with hp₁
    split_ifs at h₂ with hp₂
    simp only [List.all_cons, Bool.and_eq_true] at hs
    have h0 := hc 0 A rfl
    -- the lookahead predicts the production used
    have pred : ∀ p, p < G.prods.size → G.lhs p = A → ∀ r, derive G (G.rhs p ++ st) r = some w →
        G.lhs p = A ∧ c.table A w.head? = some p := by
      intro p hp hA r h
      have hq := prods_all hG hp
      simp only [Bool.and_eq_true] at hq
      have hr : (G.rhs p ++ st).all G.symOk = true := by simp [List.all_append, hq.2, hs.2]
      obtain ⟨f1, f2⟩ := derive_first hG hn hf _ r w hr h
      have hpr : c.predict G p w.head? = true := by
        cases hw : w with
        | nil =>
          have := f2 hw
          rw [nullSeq_append] at this
          simp only [Bool.and_eq_true] at this
          simp [predict, this.1, hA, h0.2 this.2]
        | cons b w' =>
          have hb : b < G.nT := derive_lt hG _ r w hr h b (by simp [hw])
          have := f1 b w' hw
          rw [firstSeq_append] at this
          simp only [List.head?_cons, predict, hA]
          rcases Bool.or_eq_true_iff.1 this with h3 | h3
          · simp [h3]
          · simp only [Bool.and_eq_true] at h3
            simp [h3.1, h0.1 b hb h3.2]
      have hmem : w.head? ∈ lookaheads G := by
        cases hw : w with
        | nil => simp [lookaheads]
        | cons b w' =>
          exact mem_lookaheads_some (derive_lt hG _ r w hr h b (by simp [hw]))
      have htab := (List.all_eq_true.1 ht) p (List.mem_range.2 hp)
      have := (List.all_eq_true.1 htab) _ hmem
      simp only [hpr, Bool.not_true, Bool.false_or, beq_iff_eq, hA] at this
      exact ⟨hA, this⟩
    have e₁ := (pred p₁ hp₁.1 hp₁.2 r₁ h₁).2
    have e₂ := (pred p₂ hp₂.1 hp₂.2 r₂ h₂).2
    have hpp : p₁ = p₂ := by rw [e₁] at e₂; exact Option.some.inj e₂
    subst hpp
    have hq := prods_all hG hp₁.1
    simp only [Bool.and_eq_true] at hq
    have hr : (G.rhs p₁ ++ st).all G.symOk = true := by simp [List.all_append, hq.2, hs.2]
    rw [uniq hG hn hf hfo ht _ r₁ r₂ w hr (ctx_expand hfo hp₁.1 hp₁.2 hc) h₁ h₂]
termination_by st q₁ => (q₁.length, st.length)

/-- **If the LL(1) check passes, the grammar is unambiguous from `start`**: every string of
tokens has at most one leftmost derivation, hence at most one parse tree. -/
theorem unambiguous {start : Nat} (h : c.check G start = true) : Unambiguous G start := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hw, hn⟩, hf⟩, hfo⟩, hs⟩, ht⟩ := h
  simp only [Cfg.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
  intro q₁ q₂ w h₁ h₂
  refine uniq hw.2 hn hf hfo ht [.n start] q₁ q₂ w (by simp [Cfg.symOk, hw.1]) ?_ h₁ h₂
  intro i X hi
  cases i with
  | zero =>
    cases hi
    exact ⟨fun b _ hb => by simp [firstSeq] at hb, fun _ => hs⟩
  | succ i => simp at hi

end LL1

/-- An LL(1) grammar has no ambiguity witness. -/
theorem not_ambiguous_of_check {c : LL1} {start : Nat} (h : c.check G start = true) :
    ¬ Ambiguous G start :=
  not_ambiguous (LL1.unambiguous h)

end Grammar

end Englib
