/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFast
public import Englib.Core.NeuralNet.GraphVnnlib.Defs
public import Englib.Core.NeuralNet.Onnx
public import Englib.Core.NeuralNet.Vnnlib

/-!
# VNN-LIB properties of networks from ONNX files

A property in the format VNN-LIB (https://www.vnnlib.org) speaks of the inputs and the outputs of
one or several networks. This module checks that no input meets it, for networks given as operations
of ONNX (`Englib.Core.NeuralNet.Onnx`): convolutions, residual connections, pooling, sigmoids and so
on, and several networks side by side.

**The model.** `Formula.HoldsR` is the meaning of an assertion over the real numbers: `X_i` is entry
`i` of the vector of all the inputs, `Y_j` entry `j` of the values that the property names, one
after the other (the outputs, and any inner tensor of version 2.0 of the format). The property of a
query is that no real input meets every assertion with the values that the networks give it.

**The check.** Inputs that an assertion says are equal become one. The assertions are put in
disjunctive normal form (`Vnnlib.Formula.dnf`). For each disjunct, the atoms on the inputs give a
box, also those that compare two inputs; the other atoms cannot all hold, by a proof tree of
`Englib.Core.NeuralNet.GraphProof`.

## Main definitions

* `GraphVnnlib.HoldsR`: what a formula says of real inputs and outputs.
* `GraphVnnlib.Problem`, `GraphVnnlib.unsatB`: networks and assertions, and the check.

## Main statements

* `GraphVnnlib.unsat_sound`: **if the check passes, no real input meets all the assertions with the
  values that the networks give it**.

## Implementation notes

Values are over the real numbers, without rounding. A strict bound on an input counts as not strict
in the box, which can only add inputs. Each input needs bounds on both sides in each disjunct.

## Tags

VNN-LIB, ONNX, neural network, disjunctive normal form, several networks

## Summary

- Contents: properties of networks from ONNX files, one or several, as VNN-LIB writes them
- Results: **a passing check shows that no real input meets all the assertions with the values that
  the networks give it**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphVnnlib

open Farkas (Key Form AnyClaim evalTerms)
open Vnnlib (Term Formula Atom conj mkClaim scale norm dense fill atomDnf)
open GraphProof (Tree exactA dotR rowL)
open Onnx (Part graphOf total namedR)

/-! ### The meaning of a formula -/

/-- The value of a term for real inputs `x` and outputs `y`. -/
noncomputable def evalR (x y : ℕ → ℝ) : Term → ℝ
  | .num q => q
  | .inp i => x i
  | .out j => y j
  | .add s t => evalR x y s + evalR x y t
  | .neg s => -evalR x y s
  | .mul s t => evalR x y s * evalR x y t
  | .div s t => evalR x y s / evalR x y t

/-- **What a formula says** of real inputs `x` and outputs `y`. -/
def HoldsR (x y : ℕ → ℝ) : Formula → Prop
  | .tru => True
  | .fls => False
  | .le s t => evalR x y s ≤ evalR x y t
  | .lt s t => evalR x y s < evalR x y t
  | .and f g => HoldsR x y f ∧ HoldsR x y g
  | .or f g => HoldsR x y f ∨ HoldsR x y g

lemma conj_iff (x y : ℕ → ℝ) (fs : List Formula) :
    HoldsR x y (conj fs) ↔ ∀ f ∈ fs, HoldsR x y f := by
  induction fs with
  | nil => simp [conj, HoldsR]
  | cons f fs ih =>
    rw [show conj (f :: fs) = .and f (conj fs) from rfl, HoldsR, ih]
    simp

/-! ### Linear forms over the reals -/

/-- The value of the variable `k`: `(0, i)` is the input `X_i`, any other `(_, j)` the output
`Y_j`. -/
def envR (x y : ℕ → ℝ) (k : Key) : ℝ := if k.1 = 0 then x k.2 else y k.2

/-- `Σ c · V(key)` over a list of terms. -/
noncomputable def termsR (V : Key → ℝ) (L : List (Key × ℚ)) : ℝ :=
  (L.map fun p => (p.2 : ℝ) * V p.1).sum

/-- The value of a linear form. -/
noncomputable def formR (V : Key → ℝ) (f : Form) : ℝ := termsR V f.coef + f.const

variable (V : Key → ℝ)

lemma termsR_append (L M : List (Key × ℚ)) : termsR V (L ++ M) = termsR V L + termsR V M := by
  simp [termsR]

lemma termsR_cons (p : Key × ℚ) (L : List (Key × ℚ)) :
    termsR V (p :: L) = p.2 * V p.1 + termsR V L := by simp [termsR]

lemma termsR_scale (a : ℚ) (L : List (Key × ℚ)) :
    termsR V (L.map fun p => (p.1, a * p.2)) = a * termsR V L := by
  induction L with
  | nil => simp [termsR]
  | cons p L ih => rw [List.map_cons, termsR_cons, termsR_cons, ih]; push_cast; ring

lemma formR_scale (a : ℚ) (f : Form) : formR V (scale a f) = a * formR V f := by
  simp only [formR, scale, termsR_scale]; push_cast; ring

lemma termsR_combine : ∀ L : List (Key × ℚ), termsR V (Farkas.combine L) = termsR V L
  | [] => by simp [Farkas.combine]
  | [p] => by simp [Farkas.combine]
  | p :: q :: r => by
    rw [Farkas.combine]
    split_ifs with h
    · rw [termsR_combine ((p.1, p.2 + q.2) :: r), termsR_cons, termsR_cons, termsR_cons, h]
      push_cast; ring
    · rw [termsR_cons, termsR_combine (q :: r), ← termsR_cons]
  termination_by L => L.length

lemma termsR_filter (q : Key × ℚ → Bool) (L : List (Key × ℚ)) :
    termsR V (L.filter q) + termsR V (L.filter fun p => !q p) = termsR V L := by
  induction L with
  | nil => simp [termsR]
  | cons p L ih => cases h : q p <;> simp only [List.filter_cons, h, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, ite_false, termsR_cons] <;> linarith

lemma formR_norm (f : Form) : formR V (norm f) = formR V f := by
  have h := termsR_filter V (·.2 != 0)
    (Farkas.combine (f.coef.mergeSort fun a b => Farkas.keyLe a.1 b.1))
  have h0 : ∀ L : List (Key × ℚ), termsR V (L.filter fun p => !(p.2 != 0)) = 0 := by
    intro L
    induction L with
    | nil => simp [termsR]
    | cons p L ih =>
      by_cases hp : p.2 = 0
      · simp [hp, termsR_cons, ih]
      · simpa [List.filter_cons, hp] using ih
  have hs : termsR V (f.coef.mergeSort fun a b => Farkas.keyLe a.1 b.1) = termsR V f.coef :=
    ((List.mergeSort_perm _ _).map _).sum_eq
  rw [h0, add_zero, termsR_combine, hs] at h
  simp only [formR, Vnnlib.norm, h]

lemma formR_const {f : Form} (h : f.coef.isEmpty = true) : formR V f = f.const := by
  simp [formR, List.isEmpty_iff.1 h, termsR]

/-- The linear form of a term has its value. -/
theorem lin_evalR (x y : ℕ → ℝ) :
    ∀ (t : Term) (f : Form), t.lin = some f → formR (envR x y) f = evalR x y t
  | .num q, f, h => by
    simp only [Term.lin, Option.some.injEq] at h
    subst h; simp [formR, termsR, evalR]
  | .inp i, f, h => by
    simp only [Term.lin, Option.some.injEq] at h
    subst h; simp [formR, termsR, evalR, envR]
  | .out j, f, h => by
    simp only [Term.lin, Option.some.injEq] at h
    subst h; simp [formR, termsR, evalR, envR]
  | .add s t, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have h1 := lin_evalR x y s a ha
    have h2 := lin_evalR x y t b hb
    simp only [formR, termsR_append, evalR] at h1 h2 ⊢
    push_cast; linarith
  | .neg s, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [formR_scale, lin_evalR x y s a ha, evalR]; push_cast; ring
  | .mul s t, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have h1 := lin_evalR x y s a ha
    have h2 := lin_evalR x y t b hb
    split_ifs at h with ca cb
    · obtain rfl := Option.some.inj h
      rw [formR_scale, h2, evalR, ← h1, formR_const _ ca]
    · obtain rfl := Option.some.inj h
      rw [formR_scale, h1, evalR, ← h2, formR_const _ cb]; ring
  | .div s t, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have h1 := lin_evalR x y s a ha
    have h2 := lin_evalR x y t b hb
    split_ifs at h with cb
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true] at cb
    rw [formR_scale, h1, evalR, ← h2, formR_const _ cb.1]; push_cast; ring

/-! ### The normal form -/

/-- The atom holds for the real values `V`. -/
def AtomR (a : Atom) : Prop := if a.strict then 0 < formR V a.f else 0 ≤ formR V a.f

lemma AtomR.nonneg {V : Key → ℝ} {a : Atom} (h : AtomR V a) : 0 ≤ formR V a.f := by
  unfold AtomR at h; split_ifs at h with hs
  · exact h.le
  · exact h

lemma atomDnf_soundR {s t : Term} {strict : Bool} {D : List (List Atom)}
    (h : atomDnf s t strict = some D) {x y : ℕ → ℝ}
    (hs : if strict then evalR x y s < evalR x y t else evalR x y s ≤ evalR x y t) :
    ∃ c ∈ D, ∀ a ∈ c, AtomR (envR x y) a := by
  simp only [atomDnf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, g, hg, h⟩ := h
  have h1 := lin_evalR x y s f hf
  have h2 := lin_evalR x y t g hg
  set k : Form := norm ⟨g.coef ++ (scale (-1) f).coef, g.const - f.const⟩ with hk
  have hv : formR (envR x y) k = evalR x y t - evalR x y s := by
    have h3 := formR_scale (envR x y) (-1) f
    rw [hk, formR_norm, ← h1, ← h2]
    simp only [formR, termsR_append] at h3 ⊢
    have h4 : (scale (-1) f).const = -1 * f.const := rfl
    rw [h4] at h3
    push_cast at h3 ⊢; linarith
  cases strict
  · simp only [Bool.false_eq_true, ite_false, Option.pure_def] at h hs
    split_ifs at h with he hc
    · obtain rfl := Option.some.inj h
      exact ⟨[], by simp, by simp⟩
    · refine absurd (decide_eq_true ?_) hc
      have := formR_const (envR x y) he
      exact_mod_cast (by linarith : (0 : ℝ) ≤ k.const)
    · obtain rfl := Option.some.inj h
      refine ⟨_, List.mem_cons_self .., fun a ha => ?_⟩
      obtain rfl := List.mem_singleton.1 ha
      simp only [Bool.false_eq_true, ite_false, AtomR]; linarith
  · simp only [ite_true, Option.pure_def] at h hs
    split_ifs at h with he hc
    · obtain rfl := Option.some.inj h
      exact ⟨[], by simp, by simp⟩
    · refine absurd (decide_eq_true ?_) hc
      have := formR_const (envR x y) he
      exact_mod_cast (by linarith : (0 : ℝ) < k.const)
    · obtain rfl := Option.some.inj h
      refine ⟨_, List.mem_cons_self .., fun a ha => ?_⟩
      obtain rfl := List.mem_singleton.1 ha
      simp only [ite_true, AtomR]; linarith

/-- **A formula holds only if every atom of one of its disjuncts does**, over the reals. -/
theorem dnf_soundR {x y : ℕ → ℝ} : ∀ (f : Formula) (D : List (List Atom)), f.dnf = some D →
    HoldsR x y f → ∃ c ∈ D, ∀ a ∈ c, AtomR (envR x y) a
  | .tru, D, h, _ => by
    simp only [Formula.dnf, Option.some.injEq] at h
    subst h; exact ⟨[], by simp, by simp⟩
  | .fls, _, _, hf => hf.elim
  | .le s t, D, h, hf => atomDnf_soundR h (by simpa [HoldsR] using hf)
  | .lt s t, D, h, hf => atomDnf_soundR h (by simpa [HoldsR] using hf)
  | .and f g, D, h, hf => by
    simp only [Formula.dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    obtain ⟨c, hc, h1⟩ := dnf_soundR f A hA hf.1
    obtain ⟨d, hd, h2⟩ := dnf_soundR g B hB hf.2
    refine ⟨c ++ d, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨d, hd, rfl⟩⟩, fun a ha => ?_⟩
    exact (List.mem_append.1 ha).elim (h1 a) (h2 a)
  | .or f g, D, h, hf => by
    simp only [Formula.dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    rcases hf with hf | hf
    · obtain ⟨c, hc, h1⟩ := dnf_soundR f A hA hf
      exact ⟨c, List.mem_append_left _ hc, h1⟩
    · obtain ⟨c, hc, h1⟩ := dnf_soundR g B hB hf
      exact ⟨c, List.mem_append_right _ hc, h1⟩

/-! ### Equal inputs -/

/-- Reading `R` in place of the inputs changes nothing for `x`. -/
def Same (R : Array ℕ) (x : ℕ → ℝ) : Prop := ∀ k, x (R.getD k k) = x k

lemma eqPairs_holds {x y : ℕ → ℝ} (f : Formula) (h : HoldsR x y f) :
    ∀ p ∈ eqPairs f, x p.1 = x p.2 := by
  fun_induction eqPairs f with
  | case1 i j k l hc =>
    intro p hp
    obtain ⟨rfl, rfl⟩ := hc
    obtain rfl := List.mem_singleton.1 hp
    exact le_antisymm h.1 h.2
  | case2 => intro p hp; simp at hp
  | case3 f g _ ih1 ih2 =>
    intro p hp
    exact (List.mem_append.1 hp).elim (ih1 h.1 p) (ih2 h.2 p)
  | case4 => intro p hp; simp at hp

lemma getD_setIf (R : Array ℕ) (i v k : ℕ) :
    (R.setIfInBounds i v).getD k k = if i = k ∧ i < R.size then v else R.getD k k := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = k
  · subst h1
    by_cases h2 : i < R.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

lemma Same.set {R : Array ℕ} {x : ℕ → ℝ} (h : Same R x) {i v : ℕ} (hv : x v = x i) :
    Same (R.setIfInBounds i v) x := by
  intro k
  rw [getD_setIf]
  split_ifs with hk
  · rw [hv, hk.1]
  · exact h k

lemma same_range (n : ℕ) (x : ℕ → ℝ) : Same (Array.range n) x := by
  intro k
  simp only [Array.getD_eq_getD_getElem?]
  rcases lt_or_ge k n with h | h <;> simp [h]

lemma linkOne_same {n : ℕ} {L : Array ℕ} {x : ℕ → ℝ} (h : Same L x) {p : ℕ × ℕ}
    (hp : x p.1 = x p.2) : Same (linkOne n L p) x := by
  unfold linkOne
  dsimp only
  split_ifs
  · refine h.set ?_
    rcases le_total p.1 p.2 with h1 | h1 <;> simp [h1, hp]
  · exact h

lemma aliases_same {n : ℕ} {ps : List (ℕ × ℕ)} {x : ℕ → ℝ} (h : ∀ p ∈ ps, x p.1 = x p.2) :
    Same (aliases n ps) x := by
  have h1 : ∀ (qs : List (ℕ × ℕ)) (L : Array ℕ), (∀ p ∈ qs, x p.1 = x p.2) → Same L x →
      Same (qs.foldl (linkOne n) L) x := by
    intro qs
    induction qs with
    | nil => intro L _ hL; exact hL
    | cons q qs ih =>
      intro L hq hL
      exact ih _ (fun p hp => hq p (List.mem_cons_of_mem _ hp))
        (linkOne_same hL (hq q (List.mem_cons_self ..)))
  have hL := h1 ps (Array.range n) h (same_range n x)
  unfold aliases
  dsimp only
  generalize ps.foldl (linkOne n) (Array.range n) = L at hL ⊢
  have h2 : ∀ (ks : List ℕ) (R : Array ℕ), Same R x → Same (ks.foldl (fun R k =>
      R.setIfInBounds k (R.getD (L.getD k k) (L.getD k k))) R) x := by
    intro ks
    induction ks with
    | nil => intro R hR; exact hR
    | cons k ks ih => intro R hR; exact ih _ (hR.set ((hR _).trans (hL k)))
  exact h2 _ L hL

/-- The input `x` with 0 for the entries that are not read any more. -/
noncomputable def pin (n : ℕ) (R : Array ℕ) (x : Array ℝ) : Array ℝ :=
  (Array.range n).map fun k => if R.getD k k = k then at0 x k else 0

lemma pin_at {n : ℕ} {R : Array ℕ} {x : Array ℝ} (hx : x.size = n) (h : Same R (at0 x))
    (hc : closed n R = true) (hn : ∀ k, n ≤ k → R.getD k k = k) (i : ℕ) :
    at0 (pin n R x) (R.getD i i) = at0 x i := by
  have hi : R.getD (R.getD i i) (R.getD i i) = R.getD i i := by
    rcases lt_or_ge i n with h1 | h1
    · simp only [closed, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
      exact hc i h1
    · rw [hn i h1, hn i h1]
  rw [pin, at0_rangeMap, ← h i]
  split_ifs with h1
  · rfl
  · rw [GraphProof.at0_out (x := x) (by omega)]

lemma substT_eval {R : Array ℕ} {x x' : ℕ → ℝ} (h : ∀ i, x' (R.getD i i) = x i) (y : ℕ → ℝ)
    (t : Term) : evalR x' y (substT R t) = evalR x y t := by
  induction t with
  | inp i => exact h i
  | num | out => rfl
  | add s t h1 h2 | mul s t h1 h2 | div s t h1 h2 => simp only [substT, evalR, h1, h2]
  | neg s h1 => simp only [substT, evalR, h1]

lemma substF_holds {R : Array ℕ} {x x' : ℕ → ℝ} (h : ∀ i, x' (R.getD i i) = x i) (y : ℕ → ℝ)
    (f : Formula) : HoldsR x' y (substF R f) ↔ HoldsR x y f := by
  induction f with
  | tru | fls => rfl
  | le s t | lt s t => simp only [substF, HoldsR, substT_eval h]
  | and f g h1 h2 | or f g h1 h2 => simp only [substF, HoldsR, h1, h2]

lemma substP_input {R : Array ℕ} {x x' : Array ℝ} (h : ∀ i, at0 x' (R.getD i i) = at0 x i)
    (p : Part) : (substP R p).input x' = p.input x := by
  simp only [Part.input, substP, Array.map_map]
  apply Array.ext
  · simp
  · intro i h1 h2
    simpa using h _

lemma linkOne_getD {n : ℕ} {L : Array ℕ} (h : ∀ k, n ≤ k → L.getD k k = k) (p : ℕ × ℕ) :
    ∀ k, n ≤ k → (linkOne n L p).getD k k = k := by
  intro k hk
  unfold linkOne
  dsimp only
  split_ifs with h1
  · rw [getD_setIf, ite_eq_right (by omega)]; exact h k hk
  · exact h k hk

lemma aliases_getD (n : ℕ) (ps : List (ℕ × ℕ)) : ∀ k, n ≤ k → (aliases n ps).getD k k = k := by
  have h1 : ∀ (qs : List (ℕ × ℕ)) (L : Array ℕ), (∀ k, n ≤ k → L.getD k k = k) →
      ∀ k, n ≤ k → (qs.foldl (linkOne n) L).getD k k = k := by
    intro qs
    induction qs with
    | nil => intro L hL; exact hL
    | cons q qs ih => intro L hL; exact ih _ (linkOne_getD hL q)
  have hL := h1 ps (Array.range n) fun k hk => by
    simp [Array.getD_eq_getD_getElem?, hk]
  unfold aliases
  dsimp only
  generalize ps.foldl (linkOne n) (Array.range n) = L at hL ⊢
  have h2 : ∀ (ks : List ℕ) (R : Array ℕ), (∀ k ∈ ks, k < n) → (∀ k, n ≤ k → R.getD k k = k) →
      ∀ k, n ≤ k → (ks.foldl (fun R k =>
        R.setIfInBounds k (R.getD (L.getD k k) (L.getD k k))) R).getD k k = k := by
    intro ks
    induction ks with
    | nil => intro R _ hR; exact hR
    | cons j ks ih =>
      intro R hj hR
      refine ih _ (fun k hk => hj k (List.mem_cons_of_mem _ hk)) fun k hk => ?_
      have := hj j (List.mem_cons_self ..)
      rw [getD_setIf, ite_eq_right (by omega)]; exact hR k hk
  exact h2 _ L (fun k hk => List.mem_range.1 hk) hL

/-- With equal inputs read once, there is an input that meets the new assertions with the same
values. -/
theorem reduce_holds {P : Problem} {x : Array ℝ} (hx : x.size = P.n)
    (h : ∀ f ∈ P.asserts, HoldsR (at0 x) (fun k => (namedR P.parts x).getD k 0) f) :
    ∃ x' : Array ℝ, x'.size = P.reduce.n ∧ ∀ f ∈ P.reduce.asserts,
      HoldsR (at0 x') (fun k => (namedR P.reduce.parts x').getD k 0) f := by
  have hS : Same (aliases P.n (eqPairs (conj P.asserts))) (at0 x) :=
    aliases_same (eqPairs_holds _ ((conj_iff _ _ _).2 h))
  have hn := aliases_getD P.n (eqPairs (conj P.asserts))
  unfold Problem.reduce
  dsimp only
  generalize aliases P.n (eqPairs (conj P.asserts)) = R at hS hn ⊢
  split_ifs with hR
  · exact ⟨x, hx, h⟩
  · push Not at hR
    have hc : closed P.n R = true := by simpa using hR.2
    have hp := pin_at hx hS hc hn
    have hN : namedR (P.parts.map (substP R)) (pin P.n R x) = namedR P.parts x := by
      simp only [namedR, List.flatMap_map, substP_input hp]
      rfl
    refine ⟨pin P.n R x, by simp [pin], fun f hf => ?_⟩
    dsimp only at hf ⊢
    rw [hN]
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      exact (substF_holds hp _ g).2 (h g hg)
    · obtain ⟨k, hk, hf⟩ := List.mem_flatMap.1 hf
      have hk := List.mem_range.1 hk
      split_ifs at hf with h1
      · simp at hf
      · have h0 : at0 (pin P.n R x) k = 0 := by
          rw [pin, at0_rangeMap, ite_eq_left hk, ite_eq_right h1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> simp [HoldsR, evalR, h0]

/-! ### The box -/

/-- The bounds hold for `x`. -/
def InBds (B : Bds) (x : ℕ → ℝ) : Prop :=
  ∀ j, (∀ l, B.1.getD j none = some l → (l : ℝ) ≤ x j) ∧
    ∀ u, B.2.getD j none = some u → x j ≤ (u : ℝ)

lemma termHi_le {B : Bds} {x y : ℕ → ℝ} (hB : InBds B x) {p : Key × ℚ} (hp : p.1.1 = 0) {h : ℚ}
    (hh : termHi B p = some h) : (p.2 : ℝ) * envR x y p.1 ≤ h := by
  unfold termHi at hh
  simp only [envR, hp, ite_true]
  split_ifs at hh with h1 h2
  · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hh
    push_cast
    exact mul_le_mul_of_nonneg_left ((hB _).2 u hu) (by exact_mod_cast h1.le)
  · obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 hh
    push_cast
    exact mul_le_mul_of_nonpos_left ((hB _).1 l hl) (by exact_mod_cast h2.le)
  · have : p.2 = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    obtain rfl := Option.some.inj hh
    simp [this]

lemma getD_modify (A : Array (Option ℚ)) (j k : ℕ) (f : Option ℚ → Option ℚ) :
    (A.modify j f).getD k none = if j = k ∧ j < A.size then f (A.getD k none)
      else A.getD k none := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j = k
  · subst h
    by_cases h2 : j < A.size <;> simp [h2]
  · simp [h]

lemma raise_in {B : Bds} {x : ℕ → ℝ} (hB : InBds B x) {j : ℕ} {v : ℚ} (h : (v : ℝ) ≤ x j) :
    InBds (raise B j v) x := by
  intro k
  refine ⟨fun l hl => ?_, (hB k).2⟩
  simp only [raise, getD_modify] at hl
  split_ifs at hl with hk
  · obtain ⟨rfl, -⟩ := hk
    cases ho : B.1.getD j none with
    | none => rw [ho] at hl; obtain rfl := Option.some.inj hl; exact h
    | some l0 =>
      rw [ho] at hl; obtain rfl := Option.some.inj hl
      simp only [Option.elim_some]; push_cast
      exact max_le h ((hB j).1 l0 ho)
  · exact (hB k).1 l hl

lemma lower_in {B : Bds} {x : ℕ → ℝ} (hB : InBds B x) {j : ℕ} {v : ℚ} (h : x j ≤ (v : ℝ)) :
    InBds (lower B j v) x := by
  intro k
  refine ⟨(hB k).1, fun l hl => ?_⟩
  simp only [lower, getD_modify] at hl
  split_ifs at hl with hk
  · obtain ⟨rfl, -⟩ := hk
    cases ho : B.2.getD j none with
    | none => rw [ho] at hl; obtain rfl := Option.some.inj hl; exact h
    | some l0 =>
      rw [ho] at hl; obtain rfl := Option.some.inj hl
      simp only [Option.elim_some]; push_cast
      exact le_min h ((hB j).2 l0 ho)
  · exact (hB k).2 l hl

/-- What the terms with a bound give of the others: their bounds `s`, and those without. -/
lemma rest_le {α : Type} (val : α → ℝ) : ∀ (us : List (α × Option ℚ)),
    (∀ u ∈ us, ∀ h, u.2 = some h → val u.1 ≤ h) → ∀ u ∈ us,
      ((us.filter fun u => u.2.isNone).length = 0 →
        (us.map fun u => val u.1).sum - val u.1 ≤
          ((us.map fun u => u.2.getD 0).sum : ℚ) - (u.2.getD 0 : ℚ)) ∧
      ((us.filter fun u => u.2.isNone).length = 1 → u.2 = none →
        (us.map fun u => val u.1).sum - val u.1 ≤ ((us.map fun u => u.2.getD 0).sum : ℚ))
  | [], _, u, hu => by simp at hu
  | w :: us, h, u, hu => by
    have hle : ∀ vs : List (α × Option ℚ), (∀ u ∈ vs, ∀ h, u.2 = some h → val u.1 ≤ h) →
        (vs.filter fun u => u.2.isNone).length = 0 →
          (vs.map fun u => val u.1).sum ≤ ((vs.map fun u => u.2.getD 0).sum : ℚ) := by
      intro vs
      induction vs with
      | nil => simp
      | cons v vs ih =>
        intro hv hf
        rcases hv2 : v.2 with _ | b
        · simp [hv2] at hf
        · have := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) (by
            simpa [List.filter_cons, hv2] using hf)
          have h2 := hv v (List.mem_cons_self ..) b hv2
          simp only [List.map_cons, List.sum_cons, hv2, Option.getD_some]
          push_cast at this ⊢; linarith
    have ih := rest_le val us (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have hw := h w (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    push_cast
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨fun hf => ?_, fun hf hn => ?_⟩
      · rcases h2 : u.2 with _ | b
        · simp [h2] at hf
        · have := hle us (fun u hu => h u (List.mem_cons_of_mem _ hu)) (by
            simpa [List.filter_cons, h2] using hf)
          push_cast at this; linarith
      · have := hle us (fun u hu => h u (List.mem_cons_of_mem _ hu)) (by
          simpa [List.filter_cons, hn] using hf)
        rw [hn]; push_cast at this ⊢; simp only [Option.getD_none, Rat.cast_zero]; linarith
    · obtain ⟨i1, i2⟩ := ih u hu
      refine ⟨fun hf => ?_, fun hf hn => ?_⟩
      · rcases h2 : w.2 with _ | b
        · simp [h2] at hf
        · have := i1 (by simpa [List.filter_cons, h2] using hf)
          have h3 := hw b h2
          push_cast at this; simp only [Option.getD_some]; linarith
      · rcases h2 : w.2 with _ | b
        · have h0 : (us.filter fun u => u.2.isNone).length = 0 := by
            simpa [List.filter_cons, h2] using hf
          have : u ∈ us.filter fun u => u.2.isNone := List.mem_filter.2 ⟨hu, by simp [hn]⟩
          rw [List.length_eq_zero_iff.1 h0] at this
          simp at this
        · have := i2 (by simpa [List.filter_cons, h2] using hf) hn
          have h3 := hw b h2
          push_cast at this; simp only [Option.getD_some]; linarith

theorem tighten_in {B : Bds} {x y : ℕ → ℝ} (hB : InBds B x) {a : Atom} (ha : a.onInputs = true)
    (h : AtomR (envR x y) a) : InBds (tighten B a) x := by
  have h0 := h.nonneg
  simp only [formR, termsR] at h0
  unfold tighten
  dsimp only
  set us := a.f.coef.map fun p => (p, termHi B p) with hus
  have hall : ∀ p ∈ a.f.coef, p.1.1 = 0 := by simpa [Atom.onInputs] using ha
  have hval : (a.f.coef.map fun p => (p.2 : ℝ) * envR x y p.1).sum =
      (us.map fun u => (u.1.2 : ℝ) * envR x y u.1.1).sum := by
    rw [hus, List.map_map]; rfl
  have hu : ∀ u ∈ us, ∀ h, u.2 = some h → (u.1.2 : ℝ) * envR x y u.1.1 ≤ h := by
    intro u hu h hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
    exact termHi_le hB (hall p hp) hh
  have hrest := rest_le (fun p : Key × ℚ => (p.2 : ℝ) * envR x y p.1) us hu
  have hkey : ∀ u ∈ us, u.1.1.1 = 0 := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
    exact hall p hp
  rw [hval] at h0
  generalize (us.map fun u => (u.1.2 : ℝ) * envR x y u.1.1).sum = S at h0 hrest
  generalize (us.map fun u => u.2.getD 0).sum = s at hrest ⊢
  generalize (us.filter fun u => u.2.isNone).length = free at hrest ⊢
  clear_value us
  have step : ∀ (vs : List ((Key × ℚ) × Option ℚ)), (∀ u ∈ vs, u ∈ us) → ∀ B', InBds B' x →
      InBds (vs.foldl (tightenOne a.f.const s free) B') x := by
    intro vs
    induction vs with
    | nil => intro _ B' hB'; exact hB'
    | cons u vs ih =>
      intro hvs B' hB'
      refine ih (fun v hv => hvs v (List.mem_cons_of_mem _ hv)) _ ?_
      have hmem := hvs u (List.mem_cons_self ..)
      obtain ⟨i1, i2⟩ := hrest u hmem
      have hx : envR x y u.1.1 = x u.1.1.2 := by simp [envR, hkey u hmem]
      unfold tightenOne
      dsimp only
      have main : ∀ r : ℚ, S - (u.1.2 : ℝ) * envR x y u.1.1 ≤ r →
          InBds (if 0 < u.1.2 then raise B' u.1.1.2 ((-a.f.const - r) / u.1.2)
            else if u.1.2 < 0 then lower B' u.1.1.2 ((-a.f.const - r) / u.1.2) else B') x := by
        intro r hr
        rw [hx] at hr
        split_ifs with h1 h2
        · refine raise_in hB' ?_
          have h1' : (0 : ℝ) < u.1.2 := by exact_mod_cast h1
          push_cast; rw [div_le_iff₀ h1']; linarith
        · refine lower_in hB' ?_
          have h2' : (u.1.2 : ℝ) < 0 := by exact_mod_cast h2
          push_cast; rw [le_div_iff_of_neg h2']; linarith
        · exact hB'
      rcases h2 : u.2 with _ | b
      · by_cases hf : free = 1
        · simp only [hf, ite_true]
          exact main s (i2 hf h2)
        · simp only [hf, ite_false]; exact hB'
      · by_cases hf : free = 0
        · simp only [hf, ite_true]
          have := i1 hf
          rw [h2] at this
          exact main (s - b) (by push_cast; simpa using this)
        · simp only [hf, ite_false]; exact hB'
  exact step us (fun _ h => h) B hB

lemma tighten_size (B : Bds) (a : Atom) :
    (tighten B a).1.size = B.1.size ∧ (tighten B a).2.size = B.2.size := by
  unfold tighten
  dsimp only
  generalize a.f.coef.map (fun p => (p, termHi B p)) = us
  generalize (us.map fun u => u.2.getD 0).sum = s
  generalize (us.filter fun u => u.2.isNone).length = free
  have h1 : ∀ (B : Bds) u, (tightenOne a.f.const s free B u).1.size = B.1.size ∧
      (tightenOne a.f.const s free B u).2.size = B.2.size := by
    intro B u
    unfold tightenOne
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · split_ifs <;> simp [raise, lower]
  induction us generalizing B with
  | nil => exact ⟨rfl, rfl⟩
  | cons u us ih => exact ⟨(ih _).1.trans (h1 B u).1, (ih _).2.trans (h1 B u).2⟩

lemma foldl_tighten {x y : ℕ → ℝ} : ∀ (c : List Atom) (B : Bds), InBds B x →
    (∀ a ∈ c, a.onInputs = true ∧ AtomR (envR x y) a) → InBds (c.foldl tighten B) x ∧
      (c.foldl tighten B).1.size = B.1.size ∧ (c.foldl tighten B).2.size = B.2.size
  | [], B, hB, _ => ⟨hB, rfl, rfl⟩
  | a :: c, B, hB, h => by
    obtain ⟨h1, h2⟩ := h a (List.mem_cons_self ..)
    obtain ⟨i1, i2, i3⟩ := foldl_tighten c _ (tighten_in hB h1 h2)
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨s1, s2⟩ := tighten_size B a
    exact ⟨i1, i2.trans s1, i3.trans s2⟩

/-- **The bounds of a disjunct hold** for every input that meets its atoms. -/
theorem bounds_in {n : ℕ} {c : List Atom} {x y : ℕ → ℝ} (h : ∀ a ∈ c, AtomR (envR x y) a) :
    InBds (bounds n c) x ∧ (bounds n c).1.size = n ∧ (bounds n c).2.size = n := by
  unfold bounds
  dsimp only
  have h0 : InBds (Array.replicate n none, Array.replicate n none) x := by
    have : ∀ j, (Array.replicate n (none : Option ℚ)).getD j none = none := by
      intro j
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      split_ifs <;> rfl
    intro j
    simp [this]
  have hon : ∀ a ∈ c.filter (·.onInputs), a.onInputs = true ∧ AtomR (envR x y) a := by
    intro a ha
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    exact ⟨h2, h a h1⟩
  obtain ⟨h1, h2, h3⟩ := foldl_tighten _ _ h0 hon
  simp only [Array.size_replicate] at h2 h3
  split_ifs
  · exact ⟨h1, h2, h3⟩
  · generalize (c.filter (·.onInputs)).foldl tighten _ = B at h1 h2 h3
    generalize List.range passes = ks
    induction ks generalizing B with
    | nil => exact ⟨h1, h2, h3⟩
    | cons k ks ih =>
      obtain ⟨i1, i2, i3⟩ := foldl_tighten ((c.filter (·.onInputs)).filter
        (·.f.coef.length != 1)) B h1 fun a ha => hon a (List.mem_filter.1 ha).1
      exact ih _ i1 (i2.trans h2) (i3.trans h3)

/-! ### The claims of a disjunct -/

lemma fill_sumR (y : ℕ → ℝ) (Y : Array ℝ) {m : ℕ} (hY : ∀ j < m, at0 Y j = y j) :
    ∀ (k i : ℕ) (L : List (Key × ℚ)), i + k ≤ m → (fill k i L).2 = [] →
      rowL i (fill k i L).1 Y = (L.map fun p => (p.2 : ℝ) * y p.1.2).sum
  | 0, i, L, _, h => by
    simp only [fill] at h
    simp [fill, h, rowL]
  | k + 1, i, [], hm, h => by
    have ih := fill_sumR y Y hY k (i + 1) [] (by omega) (by simpa [fill] using h)
    simp only [fill, rowL, ih]; simp
  | k + 1, i, p :: L, hm, h => by
    by_cases hp : p.1.2 = i
    · have h' : (fill k (i + 1) L).2 = [] := by simpa [fill, hp] using h
      have ih := fill_sumR y Y hY k (i + 1) L (by omega) h'
      have e : fill (k + 1) i (p :: L) =
          (p.2 :: (fill k (i + 1) L).1, (fill k (i + 1) L).2) := by simp [fill, hp]
      rw [e]
      simp only [rowL, List.map_cons, List.sum_cons, ih, hp, hY i (by omega)]
    · have h' : (fill k (i + 1) (p :: L)).2 = [] := by simpa [fill, hp] using h
      have ih := fill_sumR y Y hY k (i + 1) (p :: L) (by omega) h'
      have e : fill (k + 1) i (p :: L) =
          (0 :: (fill k (i + 1) (p :: L)).1, (fill k (i + 1) (p :: L)).2) := by simp [fill, hp]
      rw [e]
      simp only [rowL, ih]; simp

lemma dense_dotR {m : ℕ} {L : List (Key × ℚ)} {w : List ℚ} (h : dense m L = some w)
    {y : ℕ → ℝ} {Y : Array ℝ} (hY : ∀ j < m, at0 Y j = y j) :
    dotR w Y = (L.map fun p => (p.2 : ℝ) * y p.1.2).sum := by
  dsimp only [dense] at h
  split_ifs at h with hr
  obtain rfl := Option.some.inj h
  exact fill_sumR y Y hY m 0 L (by omega) (List.isEmpty_iff.1 hr)

lemma mkClaim_soundR {n m : ℕ} {a : Atom} {v : AnyClaim} (h : mkClaim n m a = some v)
    {X Y : Array ℝ} {y : ℕ → ℝ} (hY : ∀ j < m, at0 Y j = y j)
    (ha : AtomR (envR (at0 X) y) a) : ¬ GraphProof.Holds v X Y := by
  simp only [mkClaim, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨u, hu, w, hw, rfl⟩ := h
  have hs := termsR_filter (envR (at0 X) y) (fun p => p.1.1 == 0) a.f.coef
  have e1 : dotR u X = termsR (envR (at0 X) y) (a.f.coef.filter fun p => p.1.1 == 0) := by
    rw [dense_dotR hu (y := at0 X) fun _ _ => rfl, termsR]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have := (List.mem_filter.1 hp).2
    simp only [beq_iff_eq] at this
    simp [envR, this]
  have e2 : dotR w Y = termsR (envR (at0 X) y) (a.f.coef.filter fun p => !(p.1.1 == 0)) := by
    rw [dense_dotR hw hY, termsR]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have := (List.mem_filter.1 hp).2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this
    simp [envR, this]
  unfold GraphProof.Holds
  unfold AtomR formR at ha
  cases hst : a.strict
  · simp only [hst, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, not_lt] at ha ⊢
    push_cast; linarith
  · simp only [hst, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, not_le] at ha ⊢
    push_cast; linarith

lemma mapM_id_getD : ∀ (l : List (Option ℚ)) (r : List ℚ), l.mapM id = some r →
    r.length = l.length ∧ ∀ j < l.length, l.getD j none = some (r.getD j 0)
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | o :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, id] at h
    obtain ⟨q, rfl, s, hs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_id_getD l s hs
    refine ⟨by simp [h1], fun j hj => ?_⟩
    rcases j with _ | j
    · simp
    · simpa using h2 j (by simpa using hj)

lemma arr_mapM_id {A : Array (Option ℚ)} {r : Array ℚ} (h : A.mapM id = some r) :
    r.size = A.size ∧ ∀ j < A.size, A.getD j none = some (at0 r j) := by
  have h' : A.toList.mapM id = some r.toList := by
    rw [← Array.toList_mapM, h]; rfl
  obtain ⟨h1, h2⟩ := mapM_id_getD _ _ h'
  refine ⟨by simpa using h1, fun j hj => ?_⟩
  have := h2 j (by simpa using hj)
  simpa [at0, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using this

/-- **The query of a disjunct covers it**: a real input that meets, with `y`, every atom of the
disjunct lies in the box and breaks every claim. -/
theorem mkCase_soundR {ops : Array GOp} {n m : ℕ} {c : List Atom} {Q : GraphProof.Query}
    (h : mkCase ops n m c = some Q) {X Y : Array ℝ} {y : ℕ → ℝ} (hX : X.size = n)
    (hY : ∀ j < m, at0 Y j = y j) (hc : ∀ a ∈ c, AtomR (envR (at0 X) y) a) :
    Q.ops = ops ∧ BoxA Q.lo Q.hi X ∧ Q.any ≠ [] ∧ ∀ v ∈ Q.any, ¬ GraphProof.Holds v X Y := by
  simp only [mkCase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨lo, hlo, hi, hhi, any, hany, rfl⟩ := h
  obtain ⟨hB, s1, s2⟩ := bounds_in (n := n) hc
  obtain ⟨l1, l2⟩ := arr_mapM_id hlo
  obtain ⟨u1, u2⟩ := arr_mapM_id hhi
  refine ⟨rfl, ⟨by dsimp only; omega, by dsimp only; omega, fun j => ?_⟩, ?_, ?_⟩
  · dsimp only
    rcases lt_or_ge j n with hj | hj
    · exact ⟨(hB j).1 _ (l2 j (by omega)), (hB j).2 _ (u2 j (by omega))⟩
    · rw [GraphProof.at0_out (x := lo) (by omega), GraphProof.at0_out (x := hi) (by omega),
        GraphProof.at0_out (x := X) (by omega)]
      simp
  · simp only [claimsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hany
    obtain ⟨cls, hcls, rfl⟩ := hany
    dsimp only
    split_ifs with he
    · simp
    · simpa [List.isEmpty_iff] using he
  · simp only [claimsOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hany
    obtain ⟨cls, hcls, rfl⟩ := hany
    intro v hv
    dsimp only at hv
    split_ifs at hv with he
    · obtain rfl := List.mem_singleton.1 hv
      simp [GraphProof.Holds, dotR, rowL]
    · obtain ⟨a, ha, h'⟩ := Farkas.mem_of_mapM _ _ _ hcls v hv
      exact mkClaim_soundR h' hY (hc a (List.mem_filter.1 ha).1)

lemma emptyBox_falseR {Q : GraphProof.Query} {X : Array ℝ} (h : BoxA Q.lo Q.hi X) :
    emptyBox Q = false := by
  rw [Bool.eq_false_iff]
  intro he
  simp only [emptyBox, Array.any_eq_true, decide_eq_true_eq] at he
  obtain ⟨j, hj, he⟩ := he
  obtain ⟨h1, h2⟩ := h.2.2 ((Array.range Q.lo.size)[j])
  have : ((at0 Q.lo (Array.range Q.lo.size)[j] : ℚ) : ℝ) ≤
    ((at0 Q.hi (Array.range Q.lo.size)[j] : ℚ) : ℝ) := h1.trans h2
  exact absurd (by exact_mod_cast this) (not_le.2 he)

/-- **A disjunct that passes is impossible** for a real input and what the graph gives it. -/
theorem caseOk_soundR {ops : Array GOp} {n m : ℕ} {c : List Atom} {t : Option Tree}
    {tw : List (ℕ × ℕ)} (h : caseOk ops n m c t tw = true) {X : Array ℝ} {y : ℕ → ℝ}
    (hX : X.size = n)
    (hY : ∀ j < m, at0 (gEval ops.toList X) j = y j) :
    ¬ ∀ a ∈ c, AtomR (envR (at0 X) y) a := by
  intro hc
  unfold caseOk at h
  split at h
  · exact absurd h (by simp)
  · next Q hQ =>
    obtain ⟨hops, hbox, hne, hcl⟩ := mkCase_soundR hQ hX hY hc
    rw [Bool.or_eq_true, emptyBox_falseR hbox] at h
    rcases h with h | h
    · exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · obtain ⟨v, hv, h'⟩ := GraphFast.sound_any h hne hbox
        rw [hops] at h'
        exact hcl v hv h'

/-! ### Several disjuncts together -/

lemma mkCase_ops {ops : Array GOp} {n m : ℕ} {c : List Atom} {Q : GraphProof.Query}
    (h : mkCase ops n m c = some Q) : Q.ops = ops := by
  simp only [mkCase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rfl

/-- The jobs of each group have the same box, and every job is in a group. -/
lemma byBox_spec : ∀ (n : ℕ) (qs : List GraphFast.Job),
    (∀ q ∈ qs, ∃ g ∈ byBox n qs, q ∈ g) ∧ ∀ g ∈ byBox n qs, (∀ q ∈ g, q ∈ qs) ∧
      ∀ p ∈ g, ∀ q ∈ g, p.1.lo = q.1.lo ∧ p.1.hi = q.1.hi
  | 0, qs => by
    refine ⟨fun q hq => ⟨[q], List.mem_map.2 ⟨q, hq, rfl⟩, by simp⟩, fun g hg => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
    simp [hq]
  | n + 1, [] => by simp [byBox]
  | n + 1, q :: qs => by
    simp only [byBox]
    rw [List.partition_eq_filter_filter]
    obtain ⟨h1, h2⟩ := byBox_spec n (qs.filter (not ∘ fun p : GraphFast.Job =>
      decide (p.1.lo = q.1.lo ∧ p.1.hi = q.1.hi)))
    refine ⟨fun p hp => ?_, fun g hg => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
      · by_cases hc : p.1.lo = q.1.lo ∧ p.1.hi = q.1.hi
        · exact ⟨_, List.mem_cons_self .., List.mem_cons_of_mem _
            (List.mem_filter.2 ⟨hp, decide_eq_true hc⟩)⟩
        · obtain ⟨g, hg, hpg⟩ := h1 p (List.mem_filter.2 ⟨hp, by
            simp only [Function.comp_apply, decide_eq_false hc, Bool.not_false]⟩)
          exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩
    · rcases List.mem_cons.1 hg with rfl | hg
      · have same : ∀ p ∈ q :: qs.filter (fun p : GraphFast.Job =>
            decide (p.1.lo = q.1.lo ∧ p.1.hi = q.1.hi)),
            p ∈ q :: qs ∧ p.1.lo = q.1.lo ∧ p.1.hi = q.1.hi := fun p hp => by
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨List.mem_cons_self .., rfl, rfl⟩
          · obtain ⟨x1, x2⟩ := List.mem_filter.1 hp
            exact ⟨List.mem_cons_of_mem _ x1, of_decide_eq_true x2⟩
        exact ⟨fun p hp => (same p hp).1, fun p hp r hr =>
          ⟨(same p hp).2.1.trans (same r hr).2.1.symm, (same p hp).2.2.trans (same r hr).2.2.symm⟩⟩
      · obtain ⟨x1, x2⟩ := h2 g hg
        exact ⟨fun p hp => List.mem_cons_of_mem _ (List.mem_of_mem_filter (x1 p hp)), x2⟩

/-! ### The property -/

lemma unsatCore_sound {P : Problem} {ts : List (Option Tree)} {tw : List (ℕ × ℕ)}
    (h : unsatCore P ts tw = true)
    {x : Array ℝ} (hx : x.size = P.n) :
    ¬ ∀ f ∈ P.asserts, HoldsR (at0 x) (fun k => (namedR P.parts x).getD k 0) f := by
  intro hf
  unfold unsatCore at h
  split at h
  · exact absurd h (by simp)
  · next D hD =>
    dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hok, hw⟩, hl⟩, hsome⟩, hall⟩ := h
    obtain ⟨c, hc, ha⟩ := dnf_soundR _ D hD ((conj_iff _ _ _).2 hf)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < (D.zip ts).length := by rw [List.length_zip, ← hl]; simpa using hi
    have hY : ∀ j < P.m, at0 (gEval P.graph.toList x) j = (namedR P.parts x).getD j 0 :=
      Onnx.graphOf_eval (Onnx.wf_of_check hw) (by simpa [Problem.ok] using hok) hx
    have hmem := List.getElem_mem hi'
    rw [List.getElem_zip] at hmem
    have h1 := hsome _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
    dsimp only at h1
    unfold jobOf at h1
    cases hQ : mkCase P.graph P.n P.m D[i] with
    | none => simp [hQ] at h1
    | some Q =>
      obtain ⟨hops, hbox, hne, hcl⟩ := mkCase_soundR hQ hx hY ha
      simp only [hQ, emptyBox_falseR hbox, Bool.false_eq_true, ite_false] at h1
      cases ht : ts[i] with
      | none => simp [ht] at h1
      | some t =>
        -- the job of the disjunct is in one of the groups
        have hj : jobOf P.graph P.n P.m D[i] ts[i] = some (some (Q, t)) := by
          simp [jobOf, hQ, emptyBox_falseR hbox, ht]
        have hin : (Q, t) ∈ ((D.zip ts).map fun p => jobOf P.graph P.n P.m p.1 p.2).filterMap
            fun j => j.join :=
          List.mem_filterMap.2 ⟨_, List.mem_map.2 ⟨_, hmem, rfl⟩, by rw [hj]; rfl⟩
        obtain ⟨g1, g2⟩ := byBox_spec D.length (((D.zip ts).map fun p =>
          jobOf P.graph P.n P.m p.1 p.2).filterMap fun j => j.join)
        obtain ⟨g, hg, hqg⟩ := g1 _ hin
        obtain ⟨g3, g4⟩ := g2 g hg
        have hgo : ∀ q ∈ g, q.1.ops = P.graph ∧ q.1.lo = Q.lo ∧ q.1.hi = Q.hi := fun q hq => by
          refine ⟨?_, g4 q hq _ hqg⟩
          obtain ⟨j, hj1, hj2⟩ := List.mem_filterMap.1 (g3 q hq)
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hj1
          unfold jobOf at hj2
          split at hj2
          · simp at hj2
          · next Q' hQ' =>
            split_ifs at hj2
            · simp at hj2
            · cases hp : p.2 with
              | none => simp [hp] at hj2
              | some t' =>
                simp only [hp, Option.map_some, Option.join_some, Option.some.injEq] at hj2
                rw [← hj2]; exact mkCase_ops hQ'
        obtain ⟨v, hv, h'⟩ := GraphFast.jobsOk_sound hw hgo (hall g hg) hbox (Q, t) hqg hne
        exact hcl v hv h'

/-- **If the check passes, no real input meets all the assertions** with the values that the
networks give it: for every vector `x` of `n` real inputs, some assertion is false of `x` and of the
values that the property names (`Onnx.namedR`), over the real numbers. -/
theorem unsat_sound {P : Problem} {ts : List (Option Tree)} {tw : List (ℕ × ℕ)}
    (h : unsatB P ts tw = true)
    {x : Array ℝ} (hx : x.size = P.n) :
    ¬ ∀ f ∈ P.asserts, HoldsR (at0 x) (fun k => (namedR P.parts x).getD k 0) f := by
  intro hf
  obtain ⟨x', h1, h2⟩ := reduce_holds hx hf
  exact unsatCore_sound h h1 h2

end GraphVnnlib

end NeuralNet

end Englib
