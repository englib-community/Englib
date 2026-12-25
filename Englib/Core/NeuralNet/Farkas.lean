/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Error
public import Englib.Core.NeuralNet.Farkas.Defs
public import Englib.Core.NeuralNet
public import Englib.Core.Parallel
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# A property of a ReLU network proved by case splits and Farkas multipliers

`Englib.Core.NeuralNet` bounds the outputs of a feed-forward ReLU network over a box of inputs by
interval propagation. That is sound but loose: it may fail to prove a property that holds. This
module checks a **complete** kind of proof, of the shape that search-based (complete) verifiers
of ReLU networks can produce: a tree of case splits on the phases of neurons, with a Farkas
certificate at each leaf.

The claim: for every input `x` in the box `[lo, hi]` that meets the input constraints
`a_i · x ≤ b_i` (if any: the box cut by a polytope), the output `y` of the network satisfies
`c · y ≤ d`, and each further claim `c' · y ≤ d'` (if any: a conjunction of linear claims, such as
"output 0 is the largest").

The variables are the input of each layer (`(2ℓ, j)`) and the output of its affine map
(`(2ℓ + 1, j)`). Each lies in an interval (`Bounds`): at the root, the input box and interval
propagation (`initB`). A node of the tree narrows them (`narrow`): a **split** on `V k ≤ v` or
`V k ≥ v` (a neuron's phases when `k` is its `z` and `v = 0`: inactive `z ≤ 0`, active `z ≥ 0`),
or a **lemma** `V k ≤ v` (or `≥ v`) proved like a leaf and then used in its subtree (a bound
learned during the search). Narrowing `z` narrows `a = max(0, z)` as well.

A leaf or a lemma gives multipliers `m` for linear facts that hold for the true values: the
affine maps (`z = W x + b`), `a ≥ z`, the triangle `a ≤ u (z − l) / (u − l)` (for
`l < 0 < u`, the interval of `z`), `a = z` when `l ≥ 0`, and the input constraints
`b_i − a_i · x ≥ 0`. For the form `t` to prove (`d − c · y` at a leaf, for each claim;
`v − V k` for a lemma), the checker forms `R = t − Σ m · fact` and bounds it from below over the
intervals (Farkas' lemma for a linear program whose variables are bounded). If that bound is at
least 0 then `t ≥ R ≥ 0`. Any multipliers are sound, so a producer may compute them in floating
point; only their quality depends on it.

## Main definitions

* `Farkas.V`: the values of the variables for an input `x`. `Farkas.Inv`: a table of intervals
  holds them. `Farkas.Meets`: an input meets a claim.

## Main statements

* `Farkas.Form.low_le`: the lower bound of a form over intervals is below its value.
* `Farkas.init_inv`, `Farkas.narrow_inv`: the intervals at the root hold the values of the
  variables for every input in the box, and so do the intervals narrowed by a true fact.
* `Farkas.leafOk_sound`: a passing leaf or lemma proves its form.
* `Farkas.sound_all`: **if the check passes, every claim holds for every input of the box that
  meets the input constraints**.
* `Farkas.sound`: the same without input constraints or further claims: `c · y ≤ d`.

## Implementation notes

Inputs and weights are exact fractions, as in `Englib.Core.NeuralNet`; a deployed network that
rounds needs a margin. The input constraints do not narrow the intervals at the root (the box
does): a producer that wants tighter intervals proves them as lemmas. The checker does not
propagate a narrowed interval to the next layers by itself: a producer that wants it writes
lemmas.

## Summary

- Contents: proofs of properties of ReLU networks by case splits on neurons and Farkas
  multipliers, as complete verifiers search for them
- Results: **a passing proof tree shows that every input in the box (cut by linear input
  constraints, if any) meets every claim**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Farkas

/-! ### Forms -/

lemma evalTerms_cons (V : Key → ℚ) (p : Key × ℚ) (L : List (Key × ℚ)) :
    evalTerms V (p :: L) = p.2 * V p.1 + evalTerms V L := by
  simp [evalTerms]

lemma evalTerms_append (V : Key → ℚ) (A B : List (Key × ℚ)) :
    evalTerms V (A ++ B) = evalTerms V A + evalTerms V B := by
  simp [evalTerms]

lemma evalTerms_perm (V : Key → ℚ) {A B : List (Key × ℚ)} (h : A.Perm B) :
    evalTerms V A = evalTerms V B :=
  (h.map _).sum_eq

lemma evalTerms_combine_aux (V : Key → ℚ) :
    ∀ (n : ℕ) (L : List (Key × ℚ)), L.length ≤ n → evalTerms V (combine L) = evalTerms V L
  | 0, [], _ => by simp [combine]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => by simp [combine]
  | _ + 1, [_], _ => by simp [combine]
  | n + 1, p :: q :: r, h => by
    by_cases hpq : p.1 = q.1
    · rw [combine, ite_eq_left hpq, evalTerms_combine_aux V n _ (by simp at h ⊢; omega)]
      simp only [evalTerms_cons, hpq]; ring
    · rw [combine, ite_eq_right hpq, evalTerms_cons,
        evalTerms_combine_aux V n _ (by simp at h ⊢; omega)]
      simp only [evalTerms_cons]

/-- Merging neighbouring terms keeps the value. -/
lemma evalTerms_combine (V : Key → ℚ) (L : List (Key × ℚ)) :
    evalTerms V (combine L) = evalTerms V L :=
  evalTerms_combine_aux V L.length L le_rfl

lemma lowTerms_le {B : Key → ℚ × ℚ} {V : Key → ℚ} (hB : ∀ k, (B k).1 ≤ V k ∧ V k ≤ (B k).2) :
    ∀ L : List (Key × ℚ), lowTerms B L ≤ evalTerms V L
  | [] => by simp [lowTerms, evalTerms]
  | p :: L => by
    have ih := lowTerms_le hB L
    have h := hB p.1
    simp only [lowTerms, evalTerms, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with hp
    · nlinarith [mul_le_mul_of_nonneg_left h.1 hp]
    · nlinarith [mul_le_mul_of_nonpos_left h.2 (le_of_lt (not_le.1 hp))]

/-- **The lower bound of a form is below its value** when every variable lies in its interval. -/
theorem Form.low_le {B : Key → ℚ × ℚ} {V : Key → ℚ} (hB : ∀ k, (B k).1 ≤ V k ∧ V k ≤ (B k).2)
    (f : Form) : f.low B ≤ f.eval V := by
  unfold Form.low Form.eval
  have := lowTerms_le hB (combine (f.coef.mergeSort fun a b => keyLe a.1 b.1))
  rw [evalTerms_combine, evalTerms_perm V (List.mergeSort_perm _ _)] at this
  linarith

/-! ### Lists -/

/-- `Σ w_t g(t)` over a row. -/
def dotF : List ℚ → (ℕ → ℚ) → ℚ
  | [], _ => 0
  | w :: ws, g => w * g 0 + dotF ws (fun t => g (t + 1))

lemma dotF_zero : ∀ ws : List ℚ, dotF ws (fun _ => 0) = 0
  | [] => rfl
  | w :: ws => by simp [dotF, dotF_zero ws]

lemma dot_eq_dotF : ∀ ws x : List ℚ, dot ws x = dotF ws (fun t => x.getD t 0)
  | [], _ => by simp [dot, dotF]
  | w :: ws, [] => by simp [dot, dotF, dotF_zero]
  | w :: ws, y :: x => by
    have := dot_eq_dotF ws x
    simp only [dot, List.zipWith_cons_cons, List.sum_cons] at this ⊢
    simp [dotF, this]

lemma evalTerms_terms (V : Key → ℚ) (k : ℕ) :
    ∀ (i : ℕ) (ws : List ℚ), evalTerms V (terms k i ws) = -dotF ws (fun t => V (k, i + t))
  | _, [] => by simp [terms, evalTerms, dotF]
  | i, w :: ws => by
    rw [terms, evalTerms_cons, evalTerms_terms V k (i + 1) ws]
    have e : (fun t => V (k, i + 1 + t)) = fun t => V (k, i + (t + 1)) := by
      funext t; congr 2; omega
    simp only [dotF, e, Nat.add_zero]
    ring

lemma inBox_getD : ∀ {l u x : List ℚ}, InBox l u x →
    ∀ j, l.getD j 0 ≤ x.getD j 0 ∧ x.getD j 0 ≤ u.getD j 0
  | [], [], [], _, _ => by simp
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2, h⟩, 0 => by simp [h1, h2]
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩, j + 1 => by simpa using inBox_getD h j

lemma relu_getD (x : List ℚ) (j : ℕ) : (relu x).getD j 0 = max 0 (x.getD j 0) := by
  simp only [relu, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[j]? <;> simp

lemma affine_getD (x : List ℚ) : ∀ (W : List (List ℚ)) (b : List ℚ) (j : ℕ), j < W.length →
    j < b.length →
    (List.zipWith (fun row bi => dot row x + bi) W b).getD j 0 = dot (W.getD j []) x + b.getD j 0
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, 0, _, _ => by simp
  | _ :: W, _ :: b, j + 1, h1, h2 => by
    simpa using affine_getD x W b j (by simpa using h1) (by simpa using h2)

lemma arr_getD {α : Type*} (l : List α) (i : ℕ) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD, List.getD_eq_getElem?_getD]; split <;> simp_all

/-! ### The network, layer by layer -/

lemma ins_length : ∀ (net : List Layer) (x : List ℚ), (ins net x).length = net.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: L' :: Ls, x => by simp [ins, ins_length (L' :: Ls)]

lemma ins_zero : ∀ (net : List Layer) (x : List ℚ), 0 < net.length → (ins net x).getD 0 [] = x
  | [], _, h => by simp at h
  | [_], _, _ => rfl
  | _ :: _ :: _, _, _ => rfl

lemma ins_succ : ∀ (net : List Layer) (x : List ℚ) (ℓ : ℕ), ℓ + 1 < net.length →
    (ins net x).getD (ℓ + 1) [] = relu (affine (net.getD ℓ default) ((ins net x).getD ℓ []))
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | L :: L' :: Ls, x, 0, _ => by
    simp only [ins]
    rw [show (L' :: Ls) = L' :: Ls from rfl]
    have := ins_zero (L' :: Ls) (relu (affine L x)) (by simp)
    simpa using this
  | L :: L' :: Ls, x, ℓ + 1, h => by
    have := ins_succ (L' :: Ls) (relu (affine L x)) ℓ (by simp at h ⊢; omega)
    simpa [ins] using this

lemma eval_eq : ∀ (net : List Layer) (x : List ℚ), 0 < net.length →
    eval net x = affine (net.getD (net.length - 1) default) ((ins net x).getD (net.length - 1) [])
  | [], _, h => by simp at h
  | [_], _, _ => rfl
  | L :: L' :: Ls, x, _ => by
    have := eval_eq (L' :: Ls) (relu (affine L x)) (by simp)
    simp only [eval, ins, List.length_cons] at this ⊢
    simpa using this

lemma insB_length : ∀ (net : List Layer) (l u : List ℚ), (insB net l u).length = net.length
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: L' :: Ls, l, u => by simp [insB, insB_length (L' :: Ls)]

lemma ins_mem : ∀ (net : List Layer) {l u x : List ℚ}, InBox l u x → ∀ ℓ < net.length,
    InBox ((insB net l u).getD ℓ ([], [])).1 ((insB net l u).getD ℓ ([], [])).2
      ((ins net x).getD ℓ [])
  | [], _, _, _, _, _, h => by simp at h
  | [_], _, _, _, h, 0, _ => by simpa [insB, ins] using h
  | [_], _, _, _, _, _ + 1, h => by simp at h
  | _ :: _ :: _, _, _, _, h, 0, _ => by simpa [insB, ins] using h
  | L :: L' :: Ls, _, _, _, h, ℓ + 1, hl => by
    have := ins_mem (L' :: Ls) (relu_mem (affine_mem L h)) ℓ (by simp at hl ⊢; omega)
    simpa [insB, ins] using this

/-! ### The variables -/

variable (Q : Query)

/-- The output of the affine map of layer `ℓ`, neuron `j`, for the input `x`. -/
def zv (x : List ℚ) (ℓ j : ℕ) : ℚ :=
  (affine (Q.net.getD ℓ default) ((ins Q.net x).getD ℓ [])).getD j 0

/-- The values of the variables for the input `x`. -/
def V (x : List ℚ) (k : Key) : ℚ :=
  if k.1 % 2 = 0 then ((ins Q.net x).getD (k.1 / 2) []).getD k.2 0 else zv Q x (k.1 / 2) k.2

/-- A table of intervals holds the values of the variables for the input `x`. -/
def Inv (x : List ℚ) (B : Bounds) : Prop :=
  ∀ k, (B.get k).1 ≤ V Q x k ∧ V Q x k ≤ (B.get k).2

lemma V_even (x : List ℚ) (ℓ j : ℕ) : V Q x (2 * ℓ, j) = ((ins Q.net x).getD ℓ []).getD j 0 := by
  simp [V]

lemma V_odd (x : List ℚ) (ℓ j : ℕ) : V Q x (2 * ℓ + 1, j) = zv Q x ℓ j := by
  simp only [V]; rw [ite_eq_right (by omega)]; congr 1; omega

lemma V_post (x : List ℚ) {ℓ : ℕ} (h : ℓ + 1 < Q.net.length) (j : ℕ) :
    V Q x (2 * ℓ + 2, j) = max 0 (zv Q x ℓ j) := by
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by ring, V_even, ins_succ _ _ _ h, relu_getD]; rfl

/-! ### Tables of intervals -/

lemma Bounds.get_put (B : Bounds) (k k' : Key) (p : ℚ × ℚ) :
    (B.put k p).get k' = B.get k' ∨ (k' = k ∧ (B.put k p).get k' = p) := by
  obtain ⟨a, b⟩ := k
  obtain ⟨c, d⟩ := k'
  simp only [Bounds.get, Bounds.put, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
    Prod.mk.injEq]
  by_cases h1 : a = c
  · subst h1
    by_cases h2 : b = d
    · subst h2
      cases h : B[a]? with
      | none => simp
      | some x =>
        simp only [Option.map_some, Option.getD_some]
        by_cases hb : b < x.size
        · right; simp [hb]
        · left; simp [hb]
    · left; cases h : B[a]? <;> simp [h2]
  · left; simp [h1]

variable {Q}

lemma put_inv {x : List ℚ} {B : Bounds} (hB : Inv Q x B) {k : Key} {p : ℚ × ℚ}
    (hp : p.1 ≤ V Q x k ∧ V Q x k ≤ p.2) : Inv Q x (B.put k p) := by
  intro k'
  rcases Bounds.get_put B k k' p with h | ⟨rfl, h⟩
  · rw [h]; exact hB k'
  · rw [h]; exact hp

lemma inBox_zip : ∀ {l u x : List ℚ}, InBox l u x →
    ∀ j, ((l.zip u).getD j (0, 0)).1 ≤ x.getD j 0 ∧ x.getD j 0 ≤ ((l.zip u).getD j (0, 0)).2
  | [], [], [], _, _ => by simp
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2, _⟩, 0 => by simp [h1, h2]
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩, j + 1 => by simpa using inBox_zip h j

/-- **The intervals at the root hold the values of the variables** for every input in the box. -/
theorem init_inv {x : List ℚ} (hx : InBox Q.lo Q.hi x) : Inv Q x (initB Q) := by
  rintro ⟨a, j⟩
  simp only [Bounds.get, initB, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases ha : a < 2 * Q.net.length
  · simp only [ha, dite_true, Option.getD_some, Array.getD_eq_getD_getElem?.symm]
    rw [arr_getD]
    have hl : a / 2 < Q.net.length := by omega
    have hm := ins_mem Q.net hx (a / 2) hl
    by_cases hp : a % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
      have h2 : 2 * m / 2 = m := by omega
      simp only [hp, ite_true, h2, V_even] at hm ⊢
      exact inBox_zip hm j
    · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
      have h2 : (2 * m + 1) / 2 = m := by omega
      simp only [hp, ite_false, h2, V_odd] at hm ⊢
      exact inBox_zip (affine_mem (Q.net.getD m default) hm) j
  · simp only [ha, dite_false, Option.getD_none, Array.getD_eq_getD_getElem?.symm]
    have hv : V Q x (a, j) = 0 := by
      by_cases hp : a % 2 = 0
      · simp only [V, hp, ite_true]
        have he : (ins Q.net x).getD (a / 2) [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [ins_length]; omega)]
          rfl
        rw [he]; simp
      · simp only [V, hp, ite_false, zv]
        simp [affine, List.getElem?_eq_none (show Q.net.length ≤ a / 2 by omega),
          show (default : Layer).W = [] from rfl]
    simp [hv]

variable {X : Extra}

/-- **Narrowing by a true fact keeps the values of the variables in their intervals.** -/
theorem narrow_inv {x : List ℚ} {B : Bounds} (hB : Inv Q x B) {k : Key} {p : ℚ × ℚ}
    (hp : p.1 ≤ V Q x k ∧ V Q x k ≤ p.2) : Inv Q x (narrow (prep Q X) B k p) := by
  have hq : (meet (B.get k) p).1 ≤ V Q x k ∧ V Q x k ≤ (meet (B.get k) p).2 :=
    ⟨max_le (hB k).1 hp.1, le_min (hB k).2 hp.2⟩
  have h1 := put_inv hB hq
  unfold narrow
  split_ifs with hc
  · obtain ⟨a, j⟩ := k
    obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    have hm : (2 * m + 1) / 2 = m := by omega
    have hl : m + 1 < Q.net.length := by
      have := hc.2; rw [hm] at this; exact this
    refine put_inv h1 ?_
    have hv : V Q x (2 * m + 1 + 1, j) = max 0 (V Q x (2 * m + 1, j)) := by
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, V_post Q x hl, V_odd]
    have h1' := h1 (2 * m + 1 + 1, j)
    rw [hv] at h1' ⊢
    refine ⟨max_le h1'.1 ?_, le_min h1'.2 ?_⟩
    · rw [max_comm 0]; exact max_le_max hq.1 le_rfl
    · rw [max_comm 0]; exact max_le_max hq.2 le_rfl
  · exact h1

/-! ### The facts -/

variable (Q)

lemma row_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) :
    (prep Q X).row ℓ j = (Q.net.getD ℓ default).W.getD j [] := by
  simp only [Prep.row, prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem hl]

lemma bi_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) :
    (prep Q X).bi ℓ j = (Q.net.getD ℓ default).b.getD j 0 := by
  simp only [Prep.bi, prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem hl]

lemma nOut_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) :
    (prep Q X).nOut ℓ = min (Q.net.getD ℓ default).W.length (Q.net.getD ℓ default).b.length := by
  simp only [Prep.nOut, prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem hl]

lemma V_input (x : List ℚ) (hn : 0 < Q.net.length) (t : ℕ) : V Q x (0, t) = x.getD t 0 := by
  have h := ins_zero Q.net x hn
  simp only [V, Nat.zero_mod, Nat.zero_div, ↓reduceIte, h]

lemma nCon_eq : (prep Q X).nCon = min X.A.length X.b.length := by
  simp [Prep.nCon, prep]

variable {Q}

/-- The value of input constraint `i`: `b_i − a_i · x`. -/
lemma conForm_eval {x : List ℚ} (hn : 0 < Q.net.length) (i : ℕ) :
    (conForm (prep Q X) i).eval (V Q x) = X.b.getD i 0 - dot (X.A.getD i []) x := by
  simp only [Form.eval, conForm, evalTerms_terms, Nat.zero_add, V_input Q x hn,
    ← dot_eq_dotF]
  simp only [prep, arr_getD]
  ring

/-- The input `x` breaks every claim of `any`. With no such claim this says nothing. -/
def Broken (Q : Query) (X : Extra) (x : List ℚ) : Prop :=
  ∀ v ∈ X.any, ¬ v.Holds x (eval Q.net x)

/-- The value of claim `i` of `any`: `d − a · x − c · y`. -/
lemma claimForm_eval (hn : 0 < Q.net.length) (x : List ℚ) (i : ℕ) :
    (claimForm (prep Q X) i).eval (V Q x) = (X.any.getD i default).d
      - dot (X.any.getD i default).a x - dot (X.any.getD i default).c (eval Q.net x) := by
  have hnL : (prep Q X).nL = Q.net.length := rfl
  simp only [Form.eval, claimForm, evalTerms_append, evalTerms_terms, hnL, Nat.zero_add,
    V_odd, V_input Q x hn, ← dot_eq_dotF]
  rw [eval_eq _ _ hn, dot_eq_dotF (X.any.getD i default).c]
  simp only [zv, show (prep Q X).any = X.any.toArray from rfl, arr_getD]
  ring

/-- A broken claim has a value at most 0, and below 0 when it is not strict. -/
lemma claimForm_broken (hn : 0 < Q.net.length) {x : List ℚ} (hV : Broken Q X x) {i : ℕ}
    (hi : i < X.any.length) :
    (claimForm (prep Q X) i).eval (V Q x) ≤ 0 ∧
      ((X.any.getD i default).strict = false → (claimForm (prep Q X) i).eval (V Q x) < 0) := by
  have hm : X.any.getD i default ∈ X.any := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  have h := hV _ hm
  rw [claimForm_eval hn]
  unfold AnyClaim.Holds at h
  cases hs : (X.any.getD i default).strict
  · simp only [hs, Bool.false_eq_true, ite_false, not_le] at h
    exact ⟨by linarith, fun _ => by linarith⟩
  · simp only [hs, ite_true, not_lt] at h
    exact ⟨by linarith, fun h' => absurd h' (by simp)⟩

/-- Each fact a leaf or a lemma may use holds for the true values, times its multiplier, when
the input meets the input constraints and breaks every claim of `any`. -/
theorem entry_nonneg {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (hP : InPoly X.A X.b x)
    (hV : Broken Q X x)
    {e : Entry} {q : ℚ × Form}
    (h : entryForm (prep Q X) B e = some q) : 0 ≤ q.1 * q.2.eval (V Q x) := by
  obtain ⟨kd, ℓ, j, m⟩ := e
  have hnL : (prep Q X).nL = Q.net.length := rfl
  simp only [entryForm, hnL] at h
  have hz := hB (2 * ℓ + 1, j)
  rw [V_odd] at hz
  -- `a − z` and its value
  have relu_eval : ∀ (h1 : ℓ + 1 < Q.net.length),
      (reluForm ℓ j).eval (V Q x) = max 0 (zv Q x ℓ j) - zv Q x ℓ j := by
    intro h1
    simp only [Form.eval, reluForm, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, V_post Q x h1, V_odd]
    ring
  split_ifs at h with h0 h0' h1 h1' h2 h2' h3 h3' h4 h4' h5 h5'
  · -- the affine map
    obtain rfl := Option.some.inj h
    have hl := h0'.1
    have hj := h0'.2
    rw [nOut_eq Q hl] at hj
    have hv : (affForm (prep Q X) ℓ j).eval (V Q x) = 0 := by
      simp only [Form.eval, affForm, evalTerms_cons, evalTerms_terms, V_odd, Nat.zero_add,
        V_even, row_eq Q hl, bi_eq Q hl, ← dot_eq_dotF, zv, affine]
      rw [affine_getD _ _ _ _ (lt_of_lt_of_le hj (min_le_left _ _))
        (lt_of_lt_of_le hj (min_le_right _ _))]
      ring
    simp [hv]
  · -- `a ≥ z`
    obtain rfl := Option.some.inj h
    rw [relu_eval h1'.1]
    exact mul_nonneg h1'.2 (by linarith [le_max_right 0 (zv Q x ℓ j)])
  · -- the triangle
    obtain rfl := Option.some.inj h
    obtain ⟨hl, hm, hlo, hup⟩ := h2'
    set l := (B.get (2 * ℓ + 1, j)).1
    set u := (B.get (2 * ℓ + 1, j)).2
    set z := zv Q x ℓ j
    have hd : 0 < u - l := by linarith
    have hv : (triForm l u ℓ j).eval (V Q x) =
        u / (u - l) * z - max 0 z - u / (u - l) * l := by
      simp only [Form.eval, triForm, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, V_post Q x hl, V_odd]
      ring
    rw [hv]
    refine mul_nonneg hm ?_
    have key : u / (u - l) * z - u / (u - l) * l = u * (z - l) / (u - l) := by ring
    rcases le_total 0 z with hz0 | hz0
    · rw [max_eq_right hz0]
      have : z ≤ u * (z - l) / (u - l) := by
        rw [le_div_iff₀ hd]; nlinarith [hz.2]
      linarith
    · rw [max_eq_left hz0]
      have : 0 ≤ u * (z - l) / (u - l) := div_nonneg (by nlinarith [hz.1]) hd.le
      linarith
  · -- `a = z` when `z ≥ l ≥ 0`
    obtain rfl := Option.some.inj h
    obtain ⟨hl, hph⟩ := h3'
    rw [relu_eval hl, max_eq_right (hph.trans hz.1), sub_self, mul_zero]
  · -- an input constraint
    obtain rfl := Option.some.inj h
    obtain ⟨hn, -, hj, hm⟩ := h4'
    rw [nCon_eq] at hj
    rw [conForm_eval hn]
    exact mul_nonneg hm (by
      linarith [hP j (lt_of_lt_of_le hj (min_le_left _ _)) (lt_of_lt_of_le hj (min_le_right _ _))])
  · -- a broken claim
    obtain rfl := Option.some.inj h
    obtain ⟨hn, -, hj, hm⟩ := h5'
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hm)
      (claimForm_broken hn hV (by simpa [prep] using hj)).1

/-! ### Leaves and lemmas, then the tree -/

lemma mem_of_mapM {α β : Type*} (g : α → Option β) :
    ∀ (es : List α) (fs : List β), es.mapM g = some fs → ∀ q ∈ fs, ∃ e ∈ es, g e = some q
  | [], fs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | e :: es, fs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨e, List.mem_cons_self .., hb⟩
    · obtain ⟨e', he', h'⟩ := mem_of_mapM g es bs hbs q hq
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

lemma mapM_mem {α β : Type*} (g : α → Option β) :
    ∀ (es : List α) (fs : List β), es.mapM g = some fs → ∀ e ∈ es, ∃ q ∈ fs, g e = some q
  | [], _, _ => by simp
  | e :: es, fs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    intro e' he'
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨b, List.mem_cons_self .., hb⟩
    · obtain ⟨q, hq, h'⟩ := mapM_mem g es bs hbs e' he'
      exact ⟨q, List.mem_cons_of_mem _ hq, h'⟩

lemma evalTerms_scale (W : Key → ℚ) (a : ℚ) :
    ∀ L : List (Key × ℚ), evalTerms W (L.map fun p => (p.1, -a * p.2)) = -a * evalTerms W L
  | [] => by simp [evalTerms]
  | p :: L => by
    rw [List.map_cons, evalTerms_cons, evalTerms_cons, evalTerms_scale W a L]; ring

lemma rest_eval (t : Form) (W : Key → ℚ) (fs : List (ℚ × Form)) :
    (rest t fs).eval W = t.eval W - (fs.map fun q => q.1 * q.2.eval W).sum := by
  simp only [Form.eval, rest, evalTerms_append]
  induction fs with
  | nil => simp [evalTerms]
  | cons q fs ih =>
    simp only [List.flatMap_cons, evalTerms_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalTerms_scale]
    linarith

variable (Q X) in
lemma target_eval (hn : 0 < Q.net.length) (x : List ℚ) (i : ℕ) :
    (target (prep Q X) i).eval (V Q x) =
      ((claims Q X).getD i ([], 0)).2 - dot ((claims Q X).getD i ([], 0)).1 (eval Q.net x) := by
  have hnL : (prep Q X).nL = Q.net.length := rfl
  simp only [Form.eval, target, evalTerms_terms, hnL, Nat.zero_add, V_odd]
  rw [eval_eq _ _ hn, dot_eq_dotF]
  simp only [zv, show (prep Q X).cl = (claims Q X).toArray from rfl, arr_getD]
  ring

/-- The facts of a leaf, times their multipliers, are at least 0. -/
lemma facts_nonneg {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (hP : InPoly X.A X.b x)
    (hV : Broken Q X x) {es : List Entry} {fs : List (ℚ × Form)}
    (hfs : es.mapM (entryForm (prep Q X) B) = some fs) :
    ∀ y ∈ fs.map fun q => q.1 * q.2.eval (V Q x), 0 ≤ y := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  obtain ⟨e, _, he⟩ := mem_of_mapM _ es fs hfs q hq
  exact entry_nonneg hB hP hV he

/-- **A passing leaf or lemma proves its form**: `t ≥ 0` for the values of the variables, when
the intervals hold them. -/
theorem leafOk_sound {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (hP : InPoly X.A X.b x)
    (hV : Broken Q X x)
    {t : Form} {es : List Entry}
    (h : leafOk (prep Q X) B t es = true) : 0 ≤ t.eval (V Q x) := by
  unfold leafOk at h
  split at h
  · exact absurd h (by simp)
  · next fs hfs =>
    have h0 := of_decide_eq_true h
    have hlow := Form.low_le hB (rest t fs)
    rw [rest_eval] at hlow
    have hsum := List.sum_nonneg (facts_nonneg hB hP hV hfs)
    linarith

/-- **A passing leaf for `any` excludes the input**: no input whose values lie in the intervals
breaks every claim. -/
theorem noneOk_sound (hn : 0 < Q.net.length) {x : List ℚ} {B : Bounds} (hB : Inv Q x B)
    (hP : InPoly X.A X.b x) (hV : Broken Q X x) {es : List Entry}
    (h : noneOk (prep Q X) B es = true) : False := by
  unfold noneOk at h
  split at h
  · exact absurd h (by simp)
  · next fs hfs =>
    have hlow := Form.low_le hB (rest ⟨[], 0⟩ fs)
    rw [rest_eval] at hlow
    have h0 : (⟨[], 0⟩ : Form).eval (V Q x) = 0 := by simp [Form.eval, evalTerms]
    rw [h0] at hlow
    have hall := facts_nonneg hB hP hV hfs
    have hsum := List.sum_nonneg hall
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨h, e, he, hb⟩
    · linarith
    · obtain ⟨q, hq, heq⟩ := mapM_mem _ es fs hfs e he
      obtain ⟨kd, ℓ, j, m⟩ := e
      simp only [breaks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Bool.not_eq_true'] at hb
      obtain ⟨⟨rfl, hm⟩, hs⟩ := hb
      simp only [entryForm, OfNat.ofNat_ne_zero, ite_false, ite_true,
        show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
        show (5 : ℕ) ≠ 4 by decide] at heq
      split_ifs at heq with h5
      obtain rfl := Option.some.inj heq
      have hj : j < X.any.length := by simpa [prep] using h5.2.2.1
      have hlt := (claimForm_broken hn hV hj).2
        (by simpa only [show (prep Q X).any = X.any.toArray from rfl, arr_getD] using hs)
      have hpos := mul_pos_of_neg_of_neg (neg_lt_zero.2 hm) hlt
      have := List.single_le_sum hall _ (List.mem_map.2 ⟨_, hq, rfl⟩)
      linarith

lemma side_mem {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (k : Key) (up : Bool) (v : ℚ)
    (h : if up then V Q x k ≤ v else v ≤ V Q x k) :
    (side B k up v).1 ≤ V Q x k ∧ V Q x k ≤ (side B k up v).2 := by
  cases up
  · simp only [Bool.false_eq_true, ite_false, side] at h ⊢; exact ⟨h, (hB k).2⟩
  · simp only [ite_true, side] at h ⊢; exact ⟨(hB k).1, h⟩

/-! ### Backward linear bounds -/

/-- **A ReLU over an interval, with any slope**: `d z + reluConst A d l u ≤ A max(0, z)` for `z` in
`[l, u]`. The triangle, a split and a rounded slope are all this one fact. -/
theorem reluConst_le {A d l u z : ℚ} (h1 : l ≤ z) (h2 : z ≤ u) :
    d * z + reluConst A d l u ≤ A * max 0 z := by
  have hl : reluConst A d l u ≤ A * max 0 l - d * l := by
    unfold reluConst; split_ifs
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact min_le_left _ _
  have hu : reluConst A d l u ≤ A * max 0 u - d * u := by
    unfold reluConst; split_ifs
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  -- a function linear on `[a, b]` is at least `k` if it is at both ends
  have lin : ∀ {m a b k : ℚ}, k ≤ m * a → k ≤ m * b → a ≤ z → z ≤ b → k ≤ m * z := by
    intro m a b k ha hb h3 h4
    rcases le_total 0 m with hm | hm
    · exact ha.trans (mul_le_mul_of_nonneg_left h3 hm)
    · exact hb.trans (mul_le_mul_of_nonpos_left h4 hm)
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz]
    rw [max_eq_right (hz.trans h2)] at hu
    rcases le_or_gt 0 l with h0 | h0
    · rw [max_eq_right h0] at hl
      have := lin (k := reluConst A d l u) (m := A - d) (by linarith) (by linarith) h1 h2
      linarith
    · have h00 : reluConst A d l u ≤ 0 ∨ z = 0 := by
        rcases hz.eq_or_lt with h | h
        · exact Or.inr h.symm
        · left; unfold reluConst
          rw [ite_eq_left ⟨h0, h.trans_le h2⟩]; exact min_le_left _ _
      rcases h00 with h00 | rfl
      · have := lin (k := reluConst A d l u) (m := A - d) (a := 0) (by linarith) (by linarith) hz h2
        linarith
      · rcases eq_or_lt_of_le h2 with rfl | h
        · linarith
        · unfold reluConst
          rw [ite_eq_left ⟨h0, h⟩]; simp
  · rw [max_eq_left hz]
    rw [max_eq_left (h1.trans hz)] at hl
    rcases le_or_gt u 0 with h0 | h0
    · rw [max_eq_left h0] at hu
      have := lin (k := reluConst A d l u) (m := -d) (by linarith) (by linarith) h1 h2
      linarith
    · have h00 : reluConst A d l u ≤ 0 ∨ z = 0 := by
        rcases hz.eq_or_lt with h | h
        · exact Or.inr h
        · left; unfold reluConst
          rw [ite_eq_left ⟨h1.trans_lt h, h0⟩]; exact min_le_left _ _
      rcases h00 with h00 | rfl
      · have := lin (k := reluConst A d l u) (m := -d) (b := 0) (by linarith) (by linarith) h1 hz
        linarith
      · rcases eq_or_lt_of_le h1 with rfl | h
        · linarith
        · unfold reluConst
          rw [ite_eq_left ⟨h, h0⟩]; simp

/-- `axpy` adds `d` times a row. -/
lemma dotF_axpy (d : ℚ) : ∀ (ws acc : List ℚ) (g : ℕ → ℚ),
    dotF (axpy d ws acc) g = dotF acc g + d * dotF ws g
  | [], acc, g => by simp [axpy, dotF]
  | w :: ws, [], g => by
    simp only [axpy, dotF, dotF_axpy d ws []]; ring
  | w :: ws, a :: as, g => by
    simp only [axpy, dotF, dotF_axpy d ws as]; ring

lemma dotF_neg : ∀ (ws : List ℚ) (g : ℕ → ℚ), dotF (ws.map (- ·)) g = -dotF ws g
  | [], _ => by simp [dotF]
  | w :: ws, g => by simp only [List.map_cons, dotF, dotF_neg ws]; ring

/-- The value of `z` for an existing neuron. -/
lemma zv_row {ℓ : ℕ} (hl : ℓ < Q.net.length) (x : List ℚ) {j : ℕ}
    (hj : j < (prep Q X).nOut ℓ) :
    zv Q x ℓ j = dotF ((prep Q X).row ℓ j) (fun t => V Q x (2 * ℓ, t)) + (prep Q X).bi ℓ j := by
  rw [nOut_eq Q hl] at hj
  simp only [V_even, row_eq Q hl, bi_eq Q hl, ← dot_eq_dotF, zv, affine]
  rw [affine_getD _ _ _ _ (lt_of_lt_of_le hj (min_le_left _ _))
    (lt_of_lt_of_le hj (min_le_right _ _))]

/-- The value of `z` is 0 where there is no neuron. -/
lemma zv_none {ℓ : ℕ} (hl : ℓ < Q.net.length) (x : List ℚ) {j : ℕ}
    (hj : ¬ j < (prep Q X).nOut ℓ) : zv Q x ℓ j = 0 := by
  rw [nOut_eq Q hl, not_lt] at hj
  simp only [zv, affine]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rwa [List.length_zipWith])]
  rfl

lemma dvd_foldl_lcm (f : ℚ → ℕ) : ∀ (l : List ℚ) (D : ℕ),
    D ∣ l.foldl (fun D w => D.lcm (f w)) D ∧ ∀ w ∈ l, f w ∣ l.foldl (fun D w => D.lcm (f w)) D
  | [], D => by simp
  | a :: l, D => by
    obtain ⟨h1, h2⟩ := dvd_foldl_lcm f l (D.lcm (f a))
    refine ⟨(Nat.dvd_lcm_left _ _).trans h1, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (Nat.dvd_lcm_right _ _).trans h1
    · exact h2 w hw

/-- `commonDen` is a multiple of the denominator of every weight. -/
lemma den_dvd_commonDen {W : List (List ℚ)} {row : List ℚ} (hr : row ∈ W) {w : ℚ} (hw : w ∈ row) :
    w.den ∣ commonDen W := by
  have key : ∀ (W : List (List ℚ)) (D : ℕ),
      D ∣ W.foldl (fun D row => row.foldl (fun D w => D.lcm w.den) D) D ∧
        ∀ row ∈ W, ∀ w ∈ row,
          w.den ∣ W.foldl (fun D row => row.foldl (fun D w => D.lcm w.den) D) D := by
    intro W
    induction W with
    | nil => simp
    | cons a W ih =>
      intro D
      obtain ⟨h1, h2⟩ := ih (a.foldl (fun D w => D.lcm w.den) D)
      obtain ⟨h3, h4⟩ := dvd_foldl_lcm (fun w => w.den) a D
      refine ⟨h3.trans h1, fun row hr w hw => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact (h4 w hw).trans h1
      · exact h2 row hr w hw
  exact (key W 1).2 row hr w hw

lemma commonDen_pos (W : List (List ℚ)) : 0 < commonDen W := by
  have one : ∀ (l : List ℚ) (D : ℕ), 0 < D → 0 < l.foldl (fun D w => D.lcm w.den) D := by
    intro l
    induction l with
    | nil => exact fun D h => h
    | cons a l ih => exact fun D h => ih _ (Nat.lcm_pos h a.den_pos)
  have all : ∀ (W : List (List ℚ)) (D : ℕ), 0 < D →
      0 < W.foldl (fun D row => row.foldl (fun D w => D.lcm w.den) D) D := by
    intro W
    induction W with
    | nil => exact fun D h => h
    | cons a W ih => exact fun D h => ih _ (one a D h)
  exact all W 1 one_pos

/-- A weight is its integer over the common denominator. -/
lemma overDen_eq {D : ℕ} (hD : 0 < D) {w : ℚ} (h : w.den ∣ D) : (overDen D w : ℚ) = w * D := by
  obtain ⟨k, rfl⟩ := h
  have hd : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_pos.ne'
  rw [overDen, Nat.mul_div_cancel_left _ w.den_pos]
  push_cast
  nth_rewrite 2 [← Rat.num_div_den w]
  field_simp

/-- The integer row of a neuron is `D` times its row. -/
lemma irow_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) (g : ℕ → ℚ) :
    dotF ((((prep Q X).irows.getD ℓ #[]).getD j []).map fun a : ℤ => (a : ℚ)) g =
      ((prep Q X).den.getD ℓ 1 : ℚ) * dotF ((prep Q X).row ℓ j) g ∧
        0 < (prep Q X).den.getD ℓ 1 := by
  have hD : (prep Q X).den.getD ℓ 1 = commonDen (Q.net.getD ℓ default).W := by
    simp only [prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    simp [List.getElem?_eq_getElem hl]
  have hI : ((prep Q X).irows.getD ℓ #[]).getD j [] =
      ((Q.net.getD ℓ default).W.getD j []).map (overDen (commonDen (Q.net.getD ℓ default).W)) := by
    simp only [prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    simp only [List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, arr_getD,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (Q.net[ℓ]).W[j]? <;> simp
  rw [hD, hI, row_eq Q hl]
  set W := (Q.net.getD ℓ default).W
  refine ⟨?_, commonDen_pos W⟩
  have hrow : ∀ w ∈ W.getD j [], w.den ∣ commonDen W := by
    intro w hw
    rw [List.getD_eq_getElem?_getD] at hw
    cases h : W[j]? with
    | none => simp [h] at hw
    | some row =>
      rw [h, Option.getD_some] at hw
      exact den_dvd_commonDen (List.mem_of_getElem? h) hw
  generalize W.getD j [] = row at hrow
  induction row generalizing g with
  | nil => simp [dotF]
  | cons w ws ih =>
    simp only [List.map_cons, dotF, overDen_eq (commonDen_pos W) (hrow w (by simp)),
      ih _ fun v hv => hrow v (by simp [hv])]
    ring

/-- `iaxpy` adds `d` times a row, in units of `u`. -/
lemma dotF_iaxpy (u : ℚ) (d : ℤ) : ∀ (ws acc : List ℤ) (g : ℕ → ℚ),
    dotF ((iaxpy d ws acc).map fun a : ℤ => (a : ℚ) * u) g =
      dotF (acc.map fun a : ℤ => (a : ℚ) * u) g + d * u * dotF (ws.map fun a : ℤ => (a : ℚ)) g
  | [], acc, g => by simp [iaxpy, dotF]
  | w :: ws, [], g => by
    have := dotF_iaxpy u d ws [] fun t => g (t + 1)
    simp only [List.map_nil, dotF] at this
    simp only [iaxpy, List.map_cons, List.map_nil, dotF, this]; push_cast; ring
  | w :: ws, a :: as, g => by
    simp only [iaxpy, List.map_cons, dotF, dotF_iaxpy u d ws as]; push_cast; ring

/-- **One layer back** gives a lower bound. -/
lemma backRow_le {x : List ℚ} {B : Bounds} (hB : Inv Q x B) {ℓ : ℕ} (hl : ℓ + 1 < Q.net.length)
    {u : ℚ} (hu : u = 1 / (2 ^ slopeBits * (prep Q X).den.getD ℓ 1)) :
    ∀ (As : List ℚ) (j : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ) (acc : List ℤ),
      (backRow (prep Q X) B ℓ j As ps c acc).1 +
          dotF ((backRow (prep Q X) B ℓ j As ps c acc).2.map fun a : ℤ => (a : ℚ) * u)
            (fun t => V Q x (2 * ℓ, t)) ≤
        c + dotF (acc.map fun a : ℤ => (a : ℚ) * u) (fun t => V Q x (2 * ℓ, t)) +
          dotF As (fun t => V Q x (2 * ℓ + 2, j + t))
  | [], j, ps, c, acc => by simp [backRow, dotF]
  | A :: As, j, ps, c, acc => by
    have hv : V Q x (2 * ℓ + 2, j) = max 0 (zv Q x ℓ j) := V_post Q x hl j
    have hs : (fun t => V Q x (2 * ℓ + 2, j + (t + 1))) =
        fun t => V Q x (2 * ℓ + 2, j + 1 + t) := by
      funext t; rw [show j + (t + 1) = j + 1 + t by ring]
    simp only [backRow, dotF, Nat.add_zero, hs, hv]
    split_ifs with hj h0
    · refine (backRow_le hB hl hu As (j + 1) _ _ _).trans ?_
      have hz := hB (2 * ℓ + 1, j)
      rw [V_odd] at hz
      have hr := reluConst_le (A := A) (d := (0 : ℤ) / 2 ^ slopeBits) hz.1 hz.2
      simp only [h0, Int.cast_zero, zero_div, zero_mul, zero_add, add_zero] at hr ⊢
      linarith
    · refine (backRow_le hB hl hu As (j + 1) _ _ _).trans ?_
      have hz := hB (2 * ℓ + 1, j)
      rw [V_odd] at hz
      set i := ((pickSlope A (B.get (2 * ℓ + 1, j)) j ps).1 * 2 ^ slopeBits).floor
      have hr := reluConst_le (A := A) (d := (i : ℚ) / 2 ^ slopeBits) hz.1 hz.2
      have hl' : ℓ < Q.net.length := by omega
      have hw := zv_row (X := X) hl' x hj
      obtain ⟨hi, hD⟩ := irow_eq (X := X) hl' j fun t => V Q x (2 * ℓ, t)
      have hD' : ((prep Q X).den.getD ℓ 1 : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
      have h2 : (2 : ℚ) ^ slopeBits ≠ 0 := by positivity
      have hk : (i : ℚ) * u * (((prep Q X).den.getD ℓ 1 : ℚ) *
          dotF ((prep Q X).row ℓ j) fun t => V Q x (2 * ℓ, t)) =
          (i : ℚ) / 2 ^ slopeBits * dotF ((prep Q X).row ℓ j) fun t => V Q x (2 * ℓ, t) := by
        rw [hu]; field_simp
      rw [dotF_iaxpy, hi, hk]
      rw [hw] at hr ⊢
      linarith
    · refine (backRow_le hB hl hu As (j + 1) _ _ _).trans ?_
      rw [zv_none (by omega : ℓ < Q.net.length) x hj]
      simp

lemma backIn_le {x : List ℚ} {B : Bounds} (hB : Inv Q x B) : ∀ (es : List ℚ) (i : ℕ),
    backIn B i es ≤ dotF es (fun t => V Q x (0, i + t))
  | [], _ => by simp [backIn, dotF]
  | e :: es, i => by
    have h := hB (0, i)
    have ih := backIn_le hB es (i + 1)
    have hs : (fun t => V Q x (0, i + (t + 1))) = fun t => V Q x (0, i + 1 + t) := by
      funext t; rw [show i + (t + 1) = i + 1 + t by ring]
    simp only [backIn, dotF, Nat.add_zero, hs]
    split_ifs with he
    · linarith [mul_le_mul_of_nonneg_left h.1 he]
    · linarith [mul_le_mul_of_nonpos_left h.2 (le_of_lt (not_le.1 he))]

/-- **Going back to the inputs gives a lower bound**, whatever the slopes. -/
theorem backFrom_le {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (sl : Slopes) (e : List ℚ) :
    ∀ (ℓ : ℕ), ℓ < Q.net.length → ∀ (c : ℚ) (A : List ℚ),
      backFrom (prep Q X) B sl e ℓ c A ≤
        c + dotF A (fun t => V Q x (2 * ℓ, t)) + dotF e (fun t => V Q x (0, t))
  | 0, _, c, A => by
    have h := backIn_le hB (axpy 1 e A) 0
    simp only [Nat.zero_add, dotF_axpy] at h
    simp only [backFrom, Nat.mul_zero]
    linarith
  | ℓ + 1, hl, c, A => by
    simp only [backFrom]
    refine (backFrom_le hB sl e ℓ (by omega) _ _).trans ?_
    have h := backRow_le (X := X) hB hl rfl A 0 (sl.getD ℓ []) c []
    simp only [Nat.zero_add, dotF, List.map_nil] at h
    rw [show 2 * (ℓ + 1) = 2 * ℓ + 2 by ring]
    linarith

/-- The affine map of a layer, gathered over its outputs. -/
lemma backAff_eq (x : List ℚ) {ℓ : ℕ} (hl : ℓ < Q.net.length) :
    ∀ (Cs : List ℚ) (j : ℕ) (c : ℚ) (acc : List ℚ),
      (backAff (prep Q X) ℓ j Cs c acc).1 +
          dotF (backAff (prep Q X) ℓ j Cs c acc).2 (fun t => V Q x (2 * ℓ, t)) =
        c + dotF acc (fun t => V Q x (2 * ℓ, t)) + dotF Cs (fun t => zv Q x ℓ (j + t))
  | [], _, _, _ => by simp [backAff, dotF]
  | C :: Cs, j, c, acc => by
    have hs : (fun t => zv Q x ℓ (j + (t + 1))) = fun t => zv Q x ℓ (j + 1 + t) := by
      funext t; rw [show j + (t + 1) = j + 1 + t by ring]
    simp only [backAff, dotF, Nat.add_zero, hs]
    split_ifs with hj
    · rw [backAff_eq x hl Cs (j + 1), dotF_axpy, zv_row (X := X) hl x hj]; ring
    · rw [backAff_eq x hl Cs (j + 1), zv_none hl x hj]; ring

/-- `combo` gathers a weighted sum of rows and of numbers. -/
lemma combo_eq (g : ℕ → ℚ) : ∀ qs : List (ℚ × List ℚ × ℚ),
    dotF (combo qs).1 g = (qs.map fun q => q.1 * dotF q.2.1 g).sum ∧
      (combo qs).2 = (qs.map fun q => q.1 * q.2.2).sum
  | [] => by simp [combo, dotF]
  | q :: qs => by
    obtain ⟨h1, h2⟩ := combo_eq g qs
    simp only [combo, dotF_axpy, List.map_cons, List.sum_cons, h1, h2, and_true]
    ring

/-- The value of the output of the network, in a row. -/
lemma dot_eval (hn : 0 < Q.net.length) (x c : List ℚ) :
    dot c (eval Q.net x) = dotF c (fun t => zv Q x (Q.net.length - 1) t) := by
  rw [eval_eq _ _ hn, dot_eq_dotF]; rfl

lemma dot_input (hn : 0 < Q.net.length) (x c : List ℚ) :
    dot c x = dotF c (fun t => V Q x (0, t)) := by
  rw [dot_eq_dotF]; simp only [V_input Q x hn]

/-- **A backward leaf bounds its form from below**, on an input that meets the constraints. -/
theorem Back.low_le (hn : 0 < Q.net.length) {x : List ℚ} {B : Bounds} (hB : Inv Q x B)
    (hP : InPoly X.A X.b x) {b : Back} (hm : ∀ m ∈ b.con, 0 ≤ m) (c f : List ℚ) (d : ℚ) :
    b.low (prep Q X) B c f d ≤ d - dot c (eval Q.net x) - dot f x := by
  have hl : Q.net.length - 1 < Q.net.length := by omega
  have hnL : (prep Q X).nL = Q.net.length := rfl
  obtain ⟨h1, h2⟩ := combo_eq (fun t => V Q x (0, t)) (b.cons (prep Q X))
  have hcon : 0 ≤ ((b.cons (prep Q X)).map fun q =>
      q.1 * (q.2.2 - dotF q.2.1 fun t => V Q x (0, t))).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    obtain ⟨m, a, s⟩ := r
    have hr' := List.of_mem_zip hr
    refine mul_nonneg (hm m hr'.1) ?_
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (show (a, s) ∈ X.A.zip X.b from hr'.2)
    rw [List.length_zip, lt_min_iff] at hi
    have := hP i hi.1 hi.2
    rw [List.getElem_zip, Prod.mk.injEq] at he
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.2, Option.getD_some, he.1, he.2,
      dot_input hn] at this
    simpa using this
  have hsum : ((b.cons (prep Q X)).map fun q =>
      q.1 * (q.2.2 - dotF q.2.1 fun t => V Q x (0, t))).sum =
      (combo (b.cons (prep Q X))).2 -
        dotF (combo (b.cons (prep Q X))).1 (fun t => V Q x (0, t)) := by
    rw [h1, h2]
    induction b.cons (prep Q X) with
    | nil => simp
    | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  unfold Back.low
  simp only [hnL]
  refine (backFrom_le hB _ _ _ hl _ _).trans ?_
  have ha := backAff_eq (X := X) x hl (c.map (- ·)) 0
    (d - (combo (b.cons (prep Q X))).2) []
  simp only [Nat.zero_add, dotF_neg, dotF] at ha
  rw [dotF_axpy, dot_eval hn, dot_input hn]
  linarith

lemma backOk_sound (hn : 0 < Q.net.length) {x : List ℚ} {B : Bounds} (hB : Inv Q x B)
    (hP : InPoly X.A X.b x) {i : ℕ} {b : Back} (h : backOk (prep Q X) B i b = true) :
    dot ((claims Q X).getD i ([], 0)).1 (eval Q.net x) ≤ ((claims Q X).getD i ([], 0)).2 := by
  simp only [backOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    show (prep Q X).cl = (claims Q X).toArray from rfl, arr_getD] at h
  have := h.2.trans (Back.low_le hn hB hP h.1 _ _ _)
  simp only [dot, List.zipWith_nil_left, List.sum_nil] at this ⊢
  linarith

lemma sum_nonpos_of {l : List ℚ} (h : ∀ y ∈ l, y ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    linarith [h a (by simp), ih fun y hy => h y (by simp [hy])]

/-- A list of numbers at most 0 with one below 0 has a sum below 0. -/
lemma sum_neg_of {l : List ℚ} (h : ∀ y ∈ l, y ≤ 0) (h' : ∃ y ∈ l, y < 0) : l.sum < 0 := by
  induction l with
  | nil => simp at h'
  | cons a l ih =>
    rw [List.sum_cons]
    have ha := h a (by simp)
    have hl : l.sum ≤ 0 := sum_nonpos_of fun y hy => h y (by simp [hy])
    obtain ⟨y, hy, hy'⟩ := h'
    rcases List.mem_cons.1 hy with rfl | hy
    · linarith
    · linarith [ih (fun y hy => h y (by simp [hy])) ⟨y, hy, hy'⟩]

lemma backNone_sound (hn : 0 < Q.net.length) {x : List ℚ} {B : Bounds} (hB : Inv Q x B)
    (hP : InPoly X.A X.b x) (hV : Broken Q X x) {b : Back}
    (h : backNone (prep Q X) B b = true) : False := by
  simp only [backNone, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hc, hw⟩, hr⟩ := h
  have hlow := Back.low_le hn hB hP hc (combo (b.outs (prep Q X))).1
    (combo (b.inps (prep Q X))).1 (combo (b.outs (prep Q X))).2
  -- the value of a claim, at most 0 when it is broken
  let val : ℚ × AnyClaim → ℚ := fun q =>
    q.1 * (q.2.d - dot q.2.c (eval Q.net x) - dot q.2.a x)
  have hval : (combo (b.outs (prep Q X))).2 - dot (combo (b.outs (prep Q X))).1 (eval Q.net x)
      - dot (combo (b.inps (prep Q X))).1 x = ((b.any.zip X.any).map val).sum := by
    rw [dot_eval hn, dot_input hn, (combo_eq _ _).1, (combo_eq _ _).1,
      (combo_eq (fun _ => 0) _).2]
    simp only [Back.outs, Back.inps, show (prep Q X).X = X from rfl]
    induction b.any.zip X.any with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, val, dot_eval hn, dot_input hn] at ih ⊢
      linarith
  rw [hval] at hlow
  have hb : ∀ q ∈ b.any.zip X.any, val q ≤ 0 ∧ (0 < q.1 → q.2.strict = false → val q < 0) := by
    intro q hq
    have hq' := List.of_mem_zip (show (q.1, q.2) ∈ _ from hq)
    have hb := hV _ hq'.2
    have h0 := hw _ hq'.1
    unfold AnyClaim.Holds at hb
    cases hs : q.2.strict
    · simp only [hs, Bool.false_eq_true, ite_false, not_le] at hb
      exact ⟨mul_nonpos_of_nonneg_of_nonpos h0 (by linarith),
        fun h1 _ => mul_neg_of_pos_of_neg h1 (by linarith)⟩
    · simp only [hs, ite_true, not_lt] at hb
      exact ⟨mul_nonpos_of_nonneg_of_nonpos h0 (by linarith), fun _ h' => absurd h' (by simp)⟩
  have hall : ∀ y ∈ (b.any.zip X.any).map val, y ≤ 0 := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact (hb q hq).1
  rcases hr with hr | ⟨hr, q, hq, hq1, hq2⟩
  · linarith [sum_nonpos_of hall]
  · have := sum_neg_of hall ⟨val q, List.mem_map.2 ⟨q, hq, rfl⟩,
      (hb q hq).2 hq1 (by simpa using hq2)⟩
    linarith

/-- **The range that going back gives holds the value of `z`.** -/
lemma backRange_mem {x : List ℚ} {B : Bounds} (hB : Inv Q x B) {ℓ : ℕ} (hl : ℓ < Q.net.length)
    {j : ℕ} (hj : j < (prep Q X).nOut ℓ) :
    (backRange (prep Q X) B ℓ j).1 ≤ V Q x (2 * ℓ + 1, j) ∧
      V Q x (2 * ℓ + 1, j) ≤ (backRange (prep Q X) B ℓ j).2 := by
  have h1 := backFrom_le (X := X) hB #[] [] ℓ hl ((prep Q X).bi ℓ j) ((prep Q X).row ℓ j)
  have h2 := backFrom_le (X := X) hB #[] [] ℓ hl (-(prep Q X).bi ℓ j)
    (((prep Q X).row ℓ j).map (- ·))
  rw [dotF_neg] at h2
  simp only [dotF, add_zero] at h1 h2
  rw [V_odd, zv_row (X := X) hl x hj]
  exact ⟨(_root_.Englib.Float.downQ_le _).trans (by linarith),
    le_trans (by linarith) (_root_.Englib.Float.le_upQ _)⟩

/-- **The ranges found by going back keep the values of the variables in their intervals.** -/
theorem ranges_inv {x : List ℚ} {B : Bounds} (hB : Inv Q x B) :
    Inv Q x (ranges (prep Q X) B) := by
  have one : ∀ (B : Bounds) (ℓ : ℕ), Inv Q x B → ℓ < Q.net.length →
      Inv Q x (rangesAt (prep Q X) B ℓ) := by
    intro B ℓ hB hl
    simp only [rangesAt, Par.map_eq]
    have hq : ∀ q ∈ (((List.range ((prep Q X).nOut ℓ)).filter fun j =>
        decide ((B.get (2 * ℓ + 1, j)).1 < 0) && decide (0 < (B.get (2 * ℓ + 1, j)).2)).map
          fun j => (j, backRange (prep Q X) B ℓ j)),
        q.2.1 ≤ V Q x (2 * ℓ + 1, q.1) ∧ V Q x (2 * ℓ + 1, q.1) ≤ q.2.2 := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
      exact backRange_mem hB hl (List.mem_range.1 (List.mem_filter.1 hj).1)
    generalize (((List.range ((prep Q X).nOut ℓ)).filter fun j =>
        decide ((B.get (2 * ℓ + 1, j)).1 < 0) && decide (0 < (B.get (2 * ℓ + 1, j)).2)).map
          fun j => (j, backRange (prep Q X) B ℓ j)) = qs at hq
    clear * - hB hq
    induction qs generalizing B with
    | nil => exact hB
    | cons q qs ih =>
      exact ih _ (narrow_inv hB (hq q (by simp))) fun q' hq' => hq q' (by simp [hq'])
  have hls : ∀ ℓ ∈ List.range' 1 ((prep Q X).nL - 2), ℓ < Q.net.length := by
    intro ℓ h
    have := List.mem_range'_1.1 h
    have hnL : (prep Q X).nL = Q.net.length := rfl
    omega
  unfold ranges
  generalize List.range' 1 ((prep Q X).nL - 2) = ls at hls
  induction ls generalizing B with
  | nil => exact hB
  | cons ℓ ls ih =>
    exact ih (one B ℓ hB (hls ℓ (by simp))) fun ℓ' h => hls ℓ' (by simp [h])

/-- A claim holds for the input `x`: `c · y ≤ d` for its output `y`. -/
def Meets (Q : Query) (x : List ℚ) (cd : List ℚ × ℚ) : Prop := dot cd.1 (eval Q.net x) ≤ cd.2

lemma leafObls_sound (hn : 0 < Q.net.length) {x : List ℚ} {B : Bounds} (hB : Inv Q x B)
    (hP : InPoly X.A X.b x) (hV : Broken Q X x) (ess : List (List Entry))
    (h : ∀ o ∈ leafObls (prep Q X) B ess, oblOk (prep Q X) o = true) :
    X.any = [] ∧ ∀ i < (claims Q X).length, Meets Q x ((claims Q X).getD i ([], 0)) := by
  rcases List.eq_nil_or_concat X.any with ha | ⟨as, a, ha⟩
  swap
  · refine (noneOk_sound hn hB hP hV (es := ess.getD 0 [])
      (h (B, .farkas none (ess.getD 0 [])) ?_)).elim
    simp [leafObls, prep, ha]
  refine ⟨ha, fun i hi => ?_⟩
  have hs : (prep Q X).cl.size = (claims Q X).length := by
    rw [show (prep Q X).cl = (claims Q X).toArray from rfl, List.size_toArray]
  have hm : (B, Goal.farkas (some (target (prep Q X) i)) (ess.getD i [])) ∈
      leafObls (prep Q X) B ess := by
    have he : (prep Q X).any.isEmpty = true := by simp [prep, ha]
    rw [leafObls, he]
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by rw [hs]; exact hi), rfl⟩
  have := leafOk_sound hB hP hV (h _ hm)
  rw [target_eval Q X hn] at this
  unfold Meets
  linarith

lemma backObls_sound (hn : 0 < Q.net.length) {x : List ℚ} {B : Bounds} (hB : Inv Q x B)
    (hP : InPoly X.A X.b x) (hV : Broken Q X x) (bs : List Back)
    (h : ∀ o ∈ backObls (prep Q X) B bs, oblOk (prep Q X) o = true) :
    X.any = [] ∧ ∀ i < (claims Q X).length, Meets Q x ((claims Q X).getD i ([], 0)) := by
  rcases List.eq_nil_or_concat X.any with ha | ⟨as, a, ha⟩
  swap
  · refine (backNone_sound hn hB hP hV (b := bs.getD 0 {})
      (h (B, .back none (bs.getD 0 {})) ?_)).elim
    simp [backObls, prep, ha]
  refine ⟨ha, fun i hi => ?_⟩
  have hs : (prep Q X).cl.size = (claims Q X).length := by
    rw [show (prep Q X).cl = (claims Q X).toArray from rfl, List.size_toArray]
  have hm : (B, Goal.back (some i) (bs.getD i {})) ∈ backObls (prep Q X) B bs := by
    have he : (prep Q X).any.isEmpty = true := by simp [prep, ha]
    rw [backObls, he]
    exact List.mem_map.2 ⟨i, List.mem_range.2 (by rw [hs]; exact hi), rfl⟩
  exact backOk_sound hn hB hP (h _ hm)

lemma obls_sound (hn : 0 < Q.net.length) {x : List ℚ} (hP : InPoly X.A X.b x)
    (hV : Broken Q X x) :
    ∀ (t : PTree) (B : Bounds), Inv Q x B →
      (∀ o ∈ obls (prep Q X) B t, oblOk (prep Q X) o = true) →
        X.any = [] ∧ ∀ i < (claims Q X).length, Meets Q x ((claims Q X).getD i ([], 0))
  | .leaf es, B, hB, h => leafObls_sound hn hB hP hV [es] h
  | .leaves ess, B, hB, h => leafObls_sound hn hB hP hV ess h
  | .back bs, B, hB, h => backObls_sound hn hB hP hV bs h
  | .ranges t, B, hB, h => obls_sound hn hP hV t _ (ranges_inv hB) fun o ho => h o ho
  | .split k v t0 t1, B, hB, h => by
    rcases le_total (V Q x k) v with hv | hv
    · exact obls_sound hn hP hV t0 _ (narrow_inv hB (side_mem hB k true v (by simpa using hv)))
        fun o ho => h o (by rw [obls]; exact List.mem_append_left _ ho)
    · exact obls_sound hn hP hV t1 _ (narrow_inv hB (side_mem hB k false v (by simpa using hv)))
        fun o ho => h o (by rw [obls]; exact List.mem_append_right _ ho)
  | .lemma k up v es t, B, hB, h => by
    have hl := leafOk_sound hB hP hV
      (h (B, .farkas (some (boundForm k up v)) es) (by rw [obls]; exact List.mem_cons_self ..))
    refine obls_sound hn hP hV t _ (narrow_inv hB (side_mem hB k up v ?_))
      fun o ho => h o (by rw [obls]; exact List.mem_cons_of_mem _ ho)
    cases up
    · simp only [boundForm, Bool.false_eq_true, ite_false, Form.eval, evalTerms, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil] at hl ⊢
      linarith
    · simp only [boundForm, ite_true, Form.eval, evalTerms, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hl ⊢
      linarith

/-- What a passing check says of an input in the box that meets the input constraints and breaks
every claim of `any`: there is no such claim, and the input meets every claim of `claims`. -/
lemma check_sound {t : PTree} (h : check (prep Q X) t = true) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) (hP : InPoly X.A X.b x) (hV : Broken Q X x) :
    X.any = [] ∧ ∀ i < (claims Q X).length, Meets Q x ((claims Q X).getD i ([], 0)) := by
  rw [check, Bool.and_eq_true, Par.all_eq, List.all_eq_true] at h
  exact obls_sound (Q := Q) (of_decide_eq_true h.1) hP hV t (prep Q X).B0 (init_inv hx)
    fun o ho => h.2 o ho

section Root

/-- Going back depends on the network and the intervals only. -/
lemma backRow_bare (B : Bounds) (ℓ : ℕ) : ∀ (As : List ℚ) (j : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ)
    (acc : List ℤ), backRow (prep Q X) B ℓ j As ps c acc =
      backRow (prep ⟨Q.net, Q.lo, Q.hi, [], 0⟩) B ℓ j As ps c acc
  | [], _, _, _, _ => rfl
  | A :: As, j, ps, c, acc => by
    simp only [backRow, backRow_bare B ℓ As]; rfl

lemma backFrom_bare (B : Bounds) (sl : Slopes) (e : List ℚ) : ∀ (ℓ : ℕ) (c : ℚ) (A : List ℚ),
    backFrom (prep Q X) B sl e ℓ c A =
      backFrom (prep ⟨Q.net, Q.lo, Q.hi, [], 0⟩) B sl e ℓ c A
  | 0, _, _ => rfl
  | ℓ + 1, c, A => by
    simp only [backFrom, backFrom_bare B sl e ℓ, backRow_bare B ℓ]; rfl

variable (Q X) in
/-- The intervals of `rootRanges` are those of any query on the same network and box. -/
theorem ranges_root : ranges (prep Q X) (prep Q X).B0 = rootRanges Q.net Q.lo Q.hi := by
  have h : rangesAt (prep Q X) = rangesAt (prep ⟨Q.net, Q.lo, Q.hi, [], 0⟩) := by
    funext B ℓ
    have hr : (fun j => (j, backRange (prep Q X) B ℓ j)) =
        fun j => (j, backRange (prep ⟨Q.net, Q.lo, Q.hi, [], 0⟩) B ℓ j) := by
      funext j
      simp only [backRange, backFrom_bare]; rfl
    simp only [rangesAt, hr]; rfl
  simp only [ranges, rootRanges, h]; rfl

end Root

/-- The tables of `basePrep` serve every query on the same network and box. -/
theorem reuse_eq (Q : Query) (X : Extra) : (basePrep Q.net Q.lo Q.hi).reuse Q X = prep Q X := rfl

/-- `checkFrom` is `check`, when it is given the right intervals. -/
theorem checkFrom_eq {R : Thunk Bounds} (hR : R.get = rootRanges Q.net Q.lo Q.hi) (t : PTree) :
    checkFrom (prep Q X) R t = check (prep Q X) t := by
  cases t <;> simp only [checkFrom]
  rw [hR, ← ranges_root Q X]; rfl

/-- **If the check passes, every input in the box that meets the input constraints meets at least
one of the claims `X.any`**, when there are some: `a · x + c · y ≤ d` (`<` for a strict claim),
with the output `y` of the network (in exact arithmetic). Which one may depend on the input. -/
theorem sound_any {t : PTree} (h : check (prep Q X) t = true) (ha : X.any ≠ []) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) (hP : InPoly X.A X.b x) :
    ∃ v ∈ X.any, v.Holds x (eval Q.net x) := by
  by_contra hV
  push Not at hV
  exact ha (check_sound h hx hP hV).1

/-- **If the check passes, every input in the box that meets the input constraints meets every
claim**: `c · y ≤ d` for each claim `(c, d)` (`Q.c`, `Q.d` and those of `X.more`) and the output
`y` of the network (in exact arithmetic). With claims in `X.any` this says nothing
(`claims Q X` is empty): see `sound_any`. -/
theorem sound_all {t : PTree} (h : check (prep Q X) t = true) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) (hP : InPoly X.A X.b x) :
    ∀ cd ∈ claims Q X, dot cd.1 (eval Q.net x) ≤ cd.2 := by
  intro cd hcd
  have ha : X.any = [] := by
    by_contra ha
    simp [claims, ha] at hcd
  have := (check_sound h hx hP (by simp [Broken, ha])).2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcd
  have h' := this i hi
  simp only [Meets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some] at h'
  exact h'

/-- **If the check passes, every input in the box meets the claim**: `c · y ≤ d` for the output
`y` of the network (in exact arithmetic). The case without input constraints or further claims. -/
theorem sound {t : PTree} (h : check (prep Q) t = true) {x : List ℚ} (hx : InBox Q.lo Q.hi x) :
    dot Q.c (eval Q.net x) ≤ Q.d :=
  sound_all h hx (fun i hi => by simp at hi) (Q.c, Q.d) (by simp [claims])

end Farkas

end NeuralNet

end Englib
