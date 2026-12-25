/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Vnnlib.Defs
public import Englib.Core.NeuralNet.Farkas

/-!
# VNN-LIB properties of a ReLU network

VNN-LIB (https://www.vnnlib.org) is the property format of the neural-network verification
competition (arXiv:2301.05815): assertions, in a subset of SMT-LIB, about the inputs `X_i` and the
outputs `Y_j` of a network. In the competition's convention they describe a **counterexample**: the
property of the network holds when no input `x`, with its output `y`, meets all of them (the query
is `unsat`).

**The model.** A formula (`Formula`) is built from comparisons of terms (`Term`) with `and` and
`or`, as the file writes it, and `Formula.Holds` gives its meaning in exact arithmetic. Everything
between that meaning and the proof trees of `Englib.Core.NeuralNet.Farkas` is proved here: the
linear form of a term (`Term.lin`), the disjunctive normal form (`Formula.dnf`), the box, the
constraints and the claims of each disjunct (`mkCase`). A disjunct is impossible when its box is
empty, or when every input of its input set makes at least one of its other atoms false
(`Farkas.sound_any`).

## Main definitions

* `Vnnlib.Term`, `Vnnlib.Formula`, `Vnnlib.Formula.Holds`: a property and what it says.
* `Vnnlib.Formula.dnf`, `Vnnlib.mkCase`: its disjuncts, and each as a query on the network.
* `Vnnlib.unsatB`: the check, given a proof tree per disjunct.

## Main statements

* `Vnnlib.dnf_sound`: a formula holds only if every atom of one of its disjuncts does.
* `Vnnlib.unsat_sound`: **if the check passes, no input meets all the assertions with the output
  that the network gives it**.

## Implementation notes

Inputs are fractions, and the network is evaluated in exact arithmetic. A strict bound on the inputs
is taken as not strict in the input set, which can only add inputs. Every input needs a lower and an
upper bound in each disjunct. Only one direction of the normal form is proved, the one that the
result needs. Reading the text of a file is the checker's part (`Englib.Cert.Core.NeuralNetVnnlib`).

## Tags

VNN-LIB, SMT-LIB, neural network, ReLU, disjunctive normal form, Farkas

## Summary

- Contents: properties of ReLU networks as VNN-LIB writes them, their normal form, and the query of
  each disjunct
- Results: **a passing check shows that no input and output of the network meet all the
  assertions**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Vnnlib

open Farkas (Key Form keyLe combine Query Extra AnyClaim PTree evalTerms evalTerms_append
  evalTerms_cons evalTerms_combine evalTerms_perm dotF dot_eq_dotF)

/-! ### Linear forms -/

lemma scale_eval (a : ℚ) (f : Form) (V : Key → ℚ) : (scale a f).eval V = a * f.eval V := by
  have h : ∀ L : List (Key × ℚ),
      evalTerms V (L.map fun p => (p.1, a * p.2)) = a * evalTerms V L := by
    intro L
    induction L with
    | nil => simp [evalTerms]
    | cons p L ih => rw [List.map_cons, evalTerms_cons, evalTerms_cons, ih]; ring
  simp only [Form.eval, scale, h]
  ring

lemma evalTerms_filter (V : Key → ℚ) (q : Key × ℚ → Bool) (L : List (Key × ℚ)) :
    evalTerms V (L.filter q) + evalTerms V (L.filter fun p => !q p) = evalTerms V L := by
  induction L with
  | nil => simp [evalTerms]
  | cons p L ih => cases h : q p <;> simp only [List.filter_cons, h, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, ite_true, ite_false, evalTerms_cons] <;> linarith

lemma norm_eval (f : Form) (V : Key → ℚ) : (norm f).eval V = f.eval V := by
  have h := evalTerms_filter V (·.2 != 0) (combine (f.coef.mergeSort fun a b => keyLe a.1 b.1))
  have h0 : ∀ L : List (Key × ℚ), evalTerms V (L.filter fun p => !(p.2 != 0)) = 0 := by
    intro L
    induction L with
    | nil => simp [evalTerms]
    | cons p L ih =>
      by_cases hp : p.2 = 0
      · simp [hp, evalTerms_cons, ih]
      · simpa [List.filter_cons, hp] using ih
  rw [h0, add_zero, evalTerms_combine, evalTerms_perm V (List.mergeSort_perm _ _)] at h
  simp only [Form.eval, norm, h]

/-- The linear form of a term has its value. -/
theorem lin_eval (x y : List ℚ) :
    ∀ (t : Term) (f : Form), t.lin = some f → f.eval (env x y) = t.eval x y
  | .num q, f, h => by
    simp only [Term.lin, Option.some.injEq] at h
    subst h; simp [Form.eval, evalTerms, Term.eval]
  | .inp i, f, h => by
    simp only [Term.lin, Option.some.injEq] at h
    subst h; simp [Form.eval, evalTerms, Term.eval, env]
  | .out j, f, h => by
    simp only [Term.lin, Option.some.injEq] at h
    subst h; simp [Form.eval, evalTerms, Term.eval, env]
  | .add s t, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have h1 := lin_eval x y s a ha
    have h2 := lin_eval x y t b hb
    simp only [Form.eval, evalTerms_append, Term.eval] at h1 h2 ⊢
    linarith
  | .neg s, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, rfl⟩ := h
    rw [scale_eval, lin_eval x y s a ha, Term.eval]; ring
  | .mul s t, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have h1 := lin_eval x y s a ha
    have h2 := lin_eval x y t b hb
    split_ifs at h with ca cb
    · obtain rfl := Option.some.inj h
      have : a.eval (env x y) = a.const := by
        simp [Form.eval, List.isEmpty_iff.1 ca, evalTerms]
      rw [scale_eval, h2, Term.eval, ← h1, this]
    · obtain rfl := Option.some.inj h
      have : b.eval (env x y) = b.const := by
        simp [Form.eval, List.isEmpty_iff.1 cb, evalTerms]
      rw [scale_eval, h1, Term.eval, ← h2, this]; ring
  | .div s t, f, h => by
    simp only [Term.lin, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have h1 := lin_eval x y s a ha
    have h2 := lin_eval x y t b hb
    split_ifs at h with cb
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true] at cb
    have : b.eval (env x y) = b.const := by
      simp [Form.eval, List.isEmpty_iff.1 cb.1, evalTerms]
    rw [scale_eval, h1, Term.eval, ← h2, this]; ring

/-! ### The normal form -/

lemma atomDnf_sound {s t : Term} {strict : Bool} {D : List (List Atom)}
    (h : atomDnf s t strict = some D) {x y : List ℚ}
    (hs : if strict then s.eval x y < t.eval x y else s.eval x y ≤ t.eval x y) :
    ∃ c ∈ D, ∀ a ∈ c, a.Holds (env x y) := by
  simp only [atomDnf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, g, hg, h⟩ := h
  have h1 := lin_eval x y s f hf
  have h2 := lin_eval x y t g hg
  set k : Form := norm ⟨g.coef ++ (scale (-1) f).coef, g.const - f.const⟩ with hk
  have hv : k.eval (env x y) = t.eval x y - s.eval x y := by
    have h3 := scale_eval (-1) f (env x y)
    rw [hk, norm_eval, ← h1, ← h2]
    simp only [Form.eval, evalTerms_append] at h3 ⊢
    have h4 : (scale (-1) f).const = -1 * f.const := rfl
    linarith
  have h0 : k.coef.isEmpty = true → k.eval (env x y) = k.const := fun he => by
    simp [Form.eval, List.isEmpty_iff.1 he, evalTerms]
  cases strict
  · simp only [Bool.false_eq_true, ite_false, Option.pure_def] at h hs
    split_ifs at h with he hc
    · obtain rfl := Option.some.inj h
      exact ⟨[], by simp, by simp⟩
    · exact absurd (decide_eq_true (by linarith [h0 he])) hc
    · obtain rfl := Option.some.inj h
      refine ⟨_, List.mem_cons_self .., fun a ha => ?_⟩
      obtain rfl := List.mem_singleton.1 ha
      simp only [Bool.false_eq_true, ite_false, Atom.Holds]; linarith
  · simp only [ite_true, Option.pure_def] at h hs
    split_ifs at h with he hc
    · obtain rfl := Option.some.inj h
      exact ⟨[], by simp, by simp⟩
    · exact absurd (decide_eq_true (by linarith [h0 he])) hc
    · obtain rfl := Option.some.inj h
      refine ⟨_, List.mem_cons_self .., fun a ha => ?_⟩
      obtain rfl := List.mem_singleton.1 ha
      simp only [ite_true, Atom.Holds]; linarith

/-- **A formula holds only if every atom of one of its disjuncts does.** -/
theorem dnf_sound {x y : List ℚ} : ∀ (f : Formula) (D : List (List Atom)), f.dnf = some D →
    f.Holds x y → ∃ c ∈ D, ∀ a ∈ c, a.Holds (env x y)
  | .tru, D, h, _ => by
    simp only [Formula.dnf, Option.some.injEq] at h
    subst h; exact ⟨[], by simp, by simp⟩
  | .fls, _, _, hf => hf.elim
  | .le s t, D, h, hf => atomDnf_sound h (by simpa [Formula.Holds] using hf)
  | .lt s t, D, h, hf => atomDnf_sound h (by simpa [Formula.Holds] using hf)
  | .and f g, D, h, hf => by
    simp only [Formula.dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    obtain ⟨c, hc, h1⟩ := dnf_sound f A hA hf.1
    obtain ⟨d, hd, h2⟩ := dnf_sound g B hB hf.2
    refine ⟨c ++ d, List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨d, hd, rfl⟩⟩, fun a ha => ?_⟩
    exact (List.mem_append.1 ha).elim (h1 a) (h2 a)
  | .or f g, D, h, hf => by
    simp only [Formula.dnf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    rcases hf with hf | hf
    · obtain ⟨c, hc, h1⟩ := dnf_sound f A hA hf
      exact ⟨c, List.mem_append_left _ hc, h1⟩
    · obtain ⟨c, hc, h1⟩ := dnf_sound g B hB hf
      exact ⟨c, List.mem_append_right _ hc, h1⟩

lemma conj_holds {x y : List ℚ} : ∀ {fs : List Formula}, (∀ f ∈ fs, f.Holds x y) →
    (conj fs).Holds x y
  | [], _ => trivial
  | f :: _, h => ⟨h f (List.mem_cons_self ..),
      conj_holds fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-! ### The query of a disjunct -/

lemma fill_sum (g : ℕ → ℚ) : ∀ (k i : ℕ) (L : List (Key × ℚ)), (fill k i L).2 = [] →
    dotF (fill k i L).1 (fun t => g (i + t)) = (L.map fun p => p.2 * g p.1.2).sum
  | 0, i, L, h => by
    simp only [fill] at h
    simp [fill, h, dotF]
  | k + 1, i, [], h => by
    have ih := fill_sum g k (i + 1) [] (by simpa [fill] using h)
    simp only [fill, dotF, zero_mul, zero_add, Nat.add_assoc, Nat.add_comm 1] at ih ⊢
    exact ih
  | k + 1, i, p :: L, h => by
    by_cases hp : p.1.2 = i
    · have h' : (fill k (i + 1) L).2 = [] := by simpa [fill, hp] using h
      have ih := fill_sum g k (i + 1) L h'
      have e : fill (k + 1) i (p :: L) =
          (p.2 :: (fill k (i + 1) L).1, (fill k (i + 1) L).2) := by simp [fill, hp]
      rw [e]
      simp only [dotF, List.map_cons, List.sum_cons, hp, Nat.add_zero]
      rw [← ih]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    · have h' : (fill k (i + 1) (p :: L)).2 = [] := by simpa [fill, hp] using h
      have ih := fill_sum g k (i + 1) (p :: L) h'
      have e : fill (k + 1) i (p :: L) =
          (0 :: (fill k (i + 1) (p :: L)).1, (fill k (i + 1) (p :: L)).2) := by simp [fill, hp]
      rw [e, ← ih]
      simp only [dotF, zero_mul, zero_add, Nat.add_assoc, Nat.add_comm 1]

/-- The row of a list of terms gives their sum. -/
lemma dense_dot {n : ℕ} {L : List (Key × ℚ)} {w : List ℚ} (h : dense n L = some w)
    (v : List ℚ) : dot w v = (L.map fun p => p.2 * v.getD p.1.2 0).sum := by
  dsimp only [dense] at h
  split_ifs at h with hr
  obtain rfl := Option.some.inj h
  have := fill_sum (fun t => v.getD t 0) n 0 L (List.isEmpty_iff.1 hr)
  rw [dot_eq_dotF, ← this]
  simp

lemma evalTerms_env {x y v : List ℚ} : ∀ {L : List (Key × ℚ)},
    (∀ p ∈ L, env x y p.1 = v.getD p.1.2 0) →
      evalTerms (env x y) L = (L.map fun p => p.2 * v.getD p.1.2 0).sum
  | [], _ => by simp [evalTerms]
  | p :: L, h => by
    rw [evalTerms_cons, h p (List.mem_cons_self ..),
      evalTerms_env fun q hq => h q (List.mem_cons_of_mem _ hq)]
    simp

lemma boundOf_low {i : ℕ} {a : Atom} {l : ℚ} (h : boundOf false i a = some l) {x y : List ℚ}
    (ha : a.Holds (env x y)) : l ≤ x.getD i 0 := by
  have h0 : 0 ≤ a.f.eval (env x y) := by
    unfold Atom.Holds at ha; split_ifs at ha with hs
    · exact ha.le
    · exact ha
  unfold boundOf at h
  split at h
  · next k w hc =>
    simp only [Bool.false_eq_true, ite_false] at h
    split_ifs at h with hk
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, hw⟩ := hk
    simp only [Form.eval, hc, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, env, ite_true, add_zero] at h0
    rw [div_le_iff₀ hw]; linarith
  · simp at h

lemma boundOf_up {i : ℕ} {a : Atom} {u : ℚ} (h : boundOf true i a = some u) {x y : List ℚ}
    (ha : a.Holds (env x y)) : x.getD i 0 ≤ u := by
  have h0 : 0 ≤ a.f.eval (env x y) := by
    unfold Atom.Holds at ha; split_ifs at ha with hs
    · exact ha.le
    · exact ha
  unfold boundOf at h
  split at h
  · next k w hc =>
    simp only [ite_true] at h
    split_ifs at h with hk
    obtain rfl := Option.some.inj h
    obtain ⟨rfl, hw⟩ := hk
    simp only [Form.eval, hc, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, env, ite_true, add_zero] at h0
    rw [le_div_iff_of_neg hw]; linarith
  · simp at h

lemma inBox_mapM {x : List ℚ} {f g : ℕ → Option ℚ} : ∀ {is : List ℕ} {lo hi : List ℚ},
    is.mapM f = some lo → is.mapM g = some hi →
    (∀ i l, f i = some l → l ≤ x.getD i 0) → (∀ i u, g i = some u → x.getD i 0 ≤ u) →
    InBox lo hi (is.map fun i => x.getD i 0)
  | [], lo, hi, h1, h2, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1 h2
    subst h1 h2; trivial
  | i :: is, lo, hi, h1, h2, hf, hg => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h1 h2
    obtain ⟨l, hl, ls, hls, rfl⟩ := h1
    obtain ⟨u, hu, us, hus, rfl⟩ := h2
    exact ⟨hf i l hl, hg i u hu, inBox_mapM hls hus hf hg⟩

lemma range_map_getD (x : List ℚ) : (List.range x.length).map (fun i => x.getD i 0) = x := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

lemma arr_mem {A : List Atom} {P : Atom → Prop} (h : ∀ a ∈ A, P a) (h0 : P default) (j : ℕ) :
    P (A.toArray.getD j default) := by
  rw [Farkas.arr_getD, List.getD_eq_getElem?_getD]
  rcases lt_or_ge j A.length with hj | hj
  · rw [List.getElem?_eq_getElem hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getElem?_eq_none hj]; exact h0

lemma mkCon_sound {n : ℕ} {a : Atom} {r : List ℚ × ℚ} (h : mkCon n a = some r)
    (hi : a.onInputs = true) {x y : List ℚ} (ha : a.Holds (env x y)) : dot r.1 x ≤ r.2 := by
  simp only [mkCon, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨w, hw, rfl⟩ := h
  have h0 : 0 ≤ a.f.eval (env x y) := by
    unfold Atom.Holds at ha; split_ifs at ha with hs
    · exact ha.le
    · exact ha
  have h1 := scale_eval (-1) a.f (env x y)
  rw [dense_dot hw, ← evalTerms_env (x := x) (y := y)]
  · simp only [Form.eval] at h0 h1
    have h2 : (scale (-1) a.f).const = -1 * a.f.const := rfl
    linarith
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := List.all_eq_true.1 hi q hq
    simp only [beq_iff_eq] at this
    simp [env, this]

lemma mkClaim_sound {n m : ℕ} {a : Atom} {v : AnyClaim} (h : mkClaim n m a = some v)
    {x y : List ℚ} (ha : a.Holds (env x y)) : ¬ v.Holds x y := by
  simp only [mkClaim, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨u, hu, w, hw, rfl⟩ := h
  have hs := evalTerms_filter (env x y) (fun p => p.1.1 == 0) a.f.coef
  have e1 : dot u x = evalTerms (env x y) (a.f.coef.filter fun p => p.1.1 == 0) := by
    rw [dense_dot hu, ← evalTerms_env (x := x) (y := y)]
    intro p hp
    have := (List.mem_filter.1 hp).2
    simp only [beq_iff_eq] at this
    simp [env, this]
  have e2 : dot w y = evalTerms (env x y) (a.f.coef.filter fun p => !(p.1.1 == 0)) := by
    rw [dense_dot hw, ← evalTerms_env (x := x) (y := y)]
    intro p hp
    have := (List.mem_filter.1 hp).2
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this
    simp [env, this]
  unfold AnyClaim.Holds
  unfold Atom.Holds Form.eval at ha
  cases hst : a.strict
  · simp only [hst, Bool.false_eq_true, ite_false, Bool.not_false, ite_true, not_lt] at ha ⊢
    linarith
  · simp only [hst, ite_true, Bool.not_true, Bool.false_eq_true, ite_false, not_le] at ha ⊢
    linarith

/-- **The query of a disjunct covers it**: an input `x` of the right length that meets, with `y`,
every atom of the disjunct lies in the box, meets the constraints and breaks every claim. -/
theorem mkCase_sound {net : List Layer} {n m : ℕ} {c : List Atom} {Q : Query} {X : Extra}
    (h : mkCase net n m c = some (Q, X)) {x y : List ℚ} (hx : x.length = n)
    (hc : ∀ a ∈ c, a.Holds (env x y)) :
    Q.net = net ∧ InBox Q.lo Q.hi x ∧ Farkas.InPoly X.A X.b x ∧ X.any ≠ [] ∧
      ∀ v ∈ X.any, ¬ v.Holds x y := by
  simp only [mkCase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨lo, hlo, hi, hhi, cons, hcons, cls, hcls, rfl, rfl⟩ := h
  have hd : (default : Atom).Holds (env x y) := by
    simp [Atom.Holds, default, Form.eval, evalTerms]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · have := inBox_mapM (x := x) hlo hhi
      (fun i l h' => boundOf_low h' (arr_mem hc hd _))
      (fun i u h' => boundOf_up h' (arr_mem hc hd _))
    rwa [← hx, range_map_getD] at this
  · intro i h1 _
    simp only [List.length_map] at h1
    have hmem := List.getElem_mem h1
    obtain ⟨a, ha, h'⟩ := Farkas.mem_of_mapM _ _ _ hcons _ hmem
    obtain ⟨ha, hq⟩ := List.mem_filter.1 ha
    simp only [Bool.and_eq_true] at hq
    have := mkCon_sound h' hq.1 (hc a ha)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] using this
  · dsimp only
    split_ifs with he
    · simp
    · simpa [List.isEmpty_iff] using he
  · intro v hv
    dsimp only at hv
    split_ifs at hv with he
    · obtain rfl := List.mem_singleton.1 hv
      simp [AnyClaim.Holds, dot]
    · obtain ⟨a, ha, h'⟩ := Farkas.mem_of_mapM _ _ _ hcls v hv
      exact mkClaim_sound h' (hc a (List.mem_filter.1 ha).1)

lemma emptyBox_false : ∀ {l u x : List ℚ}, InBox l u x →
    ((l.zip u).any fun p => decide (p.2 < p.1)) = false
  | [], [], [], _ => rfl
  | l :: ls, u :: us, x :: xs, ⟨h1, h2, h⟩ => by
    rw [List.zip_cons_cons, List.any_cons, emptyBox_false h]
    simp [h1.trans h2]

/-! ### The property -/

/-- **A disjunct that passes is impossible** for an input with the output of the network. -/
theorem caseOk_sound {net : List Layer} {n m : ℕ} {c : List Atom} {t : Option PTree}
    (h : caseOk net n m c t = true) {x : List ℚ} (hx : x.length = n) :
    ¬ ∀ a ∈ c, a.Holds (env x (eval net x)) := by
  intro hc
  unfold caseOk at h
  split at h
  · exact absurd h (by simp)
  · next Q X hQ =>
    obtain ⟨hnet, hbox, hpoly, hne, hcl⟩ := mkCase_sound hQ hx hc
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · rw [emptyBox, emptyBox_false hbox] at h; exact absurd h (by simp)
    · split at h
      · exact absurd h (by simp)
      · obtain ⟨v, hv, h'⟩ := Farkas.sound_any h hne hbox hpoly
        rw [hnet] at h'
        exact hcl v hv h'

lemma mkCase_net {net : List Layer} {n m : ℕ} {c : List Atom} {Q : Query} {X : Extra}
    (h : mkCase net n m c = some (Q, X)) : Q.net = net := by
  simp only [mkCase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := h
  rfl

/-- Computing the ranges once does not change the check. -/
lemma caseOkWith_eq (net : List Layer) (n m : ℕ) (b : List ℚ × List ℚ) (c : List Atom)
    (t : Option PTree) :
    caseOkWith net n m b (Thunk.mk fun _ => Farkas.basePrep net b.1 b.2)
        (Thunk.mk fun _ => Farkas.ranges (Farkas.basePrep net b.1 b.2)
          (Farkas.basePrep net b.1 b.2).B0) c t =
      caseOk net n m c t := by
  unfold caseOkWith caseOk
  cases h : mkCase net n m c with
  | none => rfl
  | some q =>
    obtain ⟨Q, X⟩ := q
    cases t with
    | none => rfl
    | some t =>
      dsimp only
      split_ifs with hb
      · have hP : (Farkas.basePrep net b.1 b.2).reuse Q X = Farkas.prep Q X := by
          rw [← mkCase_net h, ← hb.1, ← hb.2]; rfl
        rw [show (Thunk.mk fun _ => Farkas.basePrep net b.1 b.2).get =
          Farkas.basePrep net b.1 b.2 from rfl, hP, Farkas.checkFrom_eq]
        rw [mkCase_net h, hb.1, hb.2]; rfl
      · rfl

/-- **If the check passes, the query is `unsat`**: no input `x` of the network (a list of `n`
fractions), with the output that the network gives it in exact arithmetic, meets all the
assertions. -/
theorem unsat_sound {net : List Layer} {n m : ℕ} {fs : List Formula} {ts : List (Option PTree)}
    (h : unsatB net n m fs ts = true) {x : List ℚ} (hx : x.length = n) :
    ¬ ∀ f ∈ fs, f.Holds x (eval net x) := by
  intro hf
  unfold unsatB at h
  split at h
  · exact absurd h (by simp)
  · next D hD =>
    dsimp only at h
    rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨c, hc, ha⟩ := dnf_sound _ D hD (conj_holds hf)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hi' : i < (D.zip ts).length := by rw [List.length_zip, ← h.1]; simpa using hi
    have := h.2 _ (List.getElem_mem hi')
    rw [List.getElem_zip] at this
    exact caseOk_sound ((caseOkWith_eq net n m _ _ _).symm.trans this) hx ha

end Vnnlib

end NeuralNet

end Englib
