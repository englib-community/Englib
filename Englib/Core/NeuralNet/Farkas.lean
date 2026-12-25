/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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

/-- Each fact a leaf or a lemma may use holds for the true values, times its multiplier, when
the input meets the input constraints. -/
theorem entry_nonneg {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (hP : InPoly X.A X.b x)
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
  split_ifs at h with h0 h0' h1 h1' h2 h2' h3 h3' h4 h4'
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

/-- **A passing leaf or lemma proves its form**: `t ≥ 0` for the values of the variables, when
the intervals hold them. -/
theorem leafOk_sound {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (hP : InPoly X.A X.b x)
    {t : Form} {es : List Entry}
    (h : leafOk (prep Q X) B t es = true) : 0 ≤ t.eval (V Q x) := by
  unfold leafOk at h
  split at h
  · exact absurd h (by simp)
  · next fs hfs =>
    have h0 := of_decide_eq_true h
    have hlow := Form.low_le hB (rest t fs)
    rw [rest_eval] at hlow
    have hsum : 0 ≤ (fs.map fun q => q.1 * q.2.eval (V Q x)).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      obtain ⟨e, _, he⟩ := mem_of_mapM _ es fs hfs q hq
      exact entry_nonneg hB hP he
    linarith

lemma side_mem {x : List ℚ} {B : Bounds} (hB : Inv Q x B) (k : Key) (up : Bool) (v : ℚ)
    (h : if up then V Q x k ≤ v else v ≤ V Q x k) :
    (side B k up v).1 ≤ V Q x k ∧ V Q x k ≤ (side B k up v).2 := by
  cases up
  · simp only [Bool.false_eq_true, ite_false, side] at h ⊢; exact ⟨h, (hB k).2⟩
  · simp only [ite_true, side] at h ⊢; exact ⟨(hB k).1, h⟩

/-- A claim holds for the input `x`: `c · y ≤ d` for its output `y`. -/
def Meets (Q : Query) (x : List ℚ) (cd : List ℚ × ℚ) : Prop := dot cd.1 (eval Q.net x) ≤ cd.2

lemma leafObls_sound (hn : 0 < Q.net.length) {x : List ℚ} {B : Bounds} (hB : Inv Q x B)
    (hP : InPoly X.A X.b x) (ess : List (List Entry))
    (h : ∀ o ∈ leafObls (prep Q X) B ess, leafOk (prep Q X) o.1 o.2.1 o.2.2 = true) :
    ∀ i < (claims Q X).length, Meets Q x ((claims Q X).getD i ([], 0)) := by
  intro i hi
  have hs : (prep Q X).cl.size = (claims Q X).length := by
    rw [show (prep Q X).cl = (claims Q X).toArray from rfl, List.size_toArray]
  have hm : (B, target (prep Q X) i, ess.getD i []) ∈ leafObls (prep Q X) B ess :=
    List.mem_map.2 ⟨i, List.mem_range.2 (by rw [hs]; exact hi), rfl⟩
  have := leafOk_sound hB hP (h (B, target (prep Q X) i, ess.getD i []) hm)
  rw [target_eval Q X hn] at this
  unfold Meets
  linarith

lemma obls_sound (hn : 0 < Q.net.length) {x : List ℚ} (hP : InPoly X.A X.b x) :
    ∀ (t : PTree) (B : Bounds), Inv Q x B →
      (∀ o ∈ obls (prep Q X) B t, leafOk (prep Q X) o.1 o.2.1 o.2.2 = true) →
        ∀ i < (claims Q X).length, Meets Q x ((claims Q X).getD i ([], 0))
  | .leaf es, B, hB, h => leafObls_sound hn hB hP [es] h
  | .leaves ess, B, hB, h => leafObls_sound hn hB hP ess h
  | .split k v t0 t1, B, hB, h => by
    rcases le_total (V Q x k) v with hv | hv
    · exact obls_sound hn hP t0 _ (narrow_inv hB (side_mem hB k true v (by simpa using hv)))
        fun o ho => h o (by rw [obls]; exact List.mem_append_left _ ho)
    · exact obls_sound hn hP t1 _ (narrow_inv hB (side_mem hB k false v (by simpa using hv)))
        fun o ho => h o (by rw [obls]; exact List.mem_append_right _ ho)
  | .lemma k up v es t, B, hB, h => by
    have hl := leafOk_sound hB hP
      (h (B, boundForm k up v, es) (by rw [obls]; exact List.mem_cons_self ..))
    refine obls_sound hn hP t _ (narrow_inv hB (side_mem hB k up v ?_))
      fun o ho => h o (by rw [obls]; exact List.mem_cons_of_mem _ ho)
    cases up
    · simp only [boundForm, Bool.false_eq_true, ite_false, Form.eval, evalTerms, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil] at hl ⊢
      linarith
    · simp only [boundForm, ite_true, Form.eval, evalTerms, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hl ⊢
      linarith

/-- **If the check passes, every input in the box that meets the input constraints meets every
claim**: `c · y ≤ d` for each claim `(c, d)` (`Q.c`, `Q.d` and those of `X.more`) and the output
`y` of the network (in exact arithmetic). -/
theorem sound_all {t : PTree} (h : check (prep Q X) t = true) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) (hP : InPoly X.A X.b x) :
    ∀ cd ∈ claims Q X, dot cd.1 (eval Q.net x) ≤ cd.2 := by
  rw [check, Bool.and_eq_true, Par.all_eq, List.all_eq_true] at h
  have := obls_sound (Q := Q) (of_decide_eq_true h.1) hP t (prep Q X).B0 (init_inv hx)
    fun o ho => h.2 o ho
  intro cd hcd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcd
  have h' := this i hi
  simp only [Meets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some] at h'
  exact h'

/-- **If the check passes, every input in the box meets the claim**: `c · y ≤ d` for the output
`y` of the network (in exact arithmetic). The case without input constraints or further claims. -/
theorem sound {t : PTree} (h : check (prep Q) t = true) {x : List ℚ} (hx : InBox Q.lo Q.hi x) :
    dot Q.c (eval Q.net x) ≤ Q.d :=
  sound_all h hx (fun i hi => by simp at hi) _ (List.mem_cons_self ..)

end Farkas

end NeuralNet

end Englib
