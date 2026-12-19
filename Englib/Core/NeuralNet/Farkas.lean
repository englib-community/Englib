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
module checks a **complete** kind of proof, the one produced by search-based verifiers such as
Reluplex and Marabou (Katz, Barrett, Dill, Julian and Kochenderfer, CAV 2017; Isac, Barrett,
Zhang and Katz, FMCAD 2022): a tree of case splits on the phases of neurons, with a Farkas
certificate at each leaf.

The claim: for every input `x` in the box `[lo, hi]`, the output `y` of the network satisfies
`c · y ≤ d`.

The variables are the input of each layer (`(2ℓ, j)`) and the output of its affine map
(`(2ℓ + 1, j)`). On a path of case splits, each variable lies in an interval (`bnd`): the input
box, interval propagation, narrowed by the phases chosen (active: `z ≥ 0`; inactive: `z ≤ 0` and
`a = 0`). A leaf gives multipliers `m` for linear facts that hold for the true values: the affine
maps (`z = W x + b`), `a ≥ z`, the triangle `a ≤ u (z − l) / (u − l)` (for `l < 0 < u`), and
`a = z` for an active neuron. The checker forms `R = (d − c · y) − Σ m · fact` and bounds it from
below over the intervals (as in Lemma 2 of Isac et al., where a Farkas vector meets the bounds of
the variables). If that bound is at least 0 then `d − c · y ≥ R ≥ 0`. Any multipliers are sound,
so a producer may compute them in floating point; only their quality depends on it.

## Main definitions

* `Farkas.V`: the values of the variables for an input `x`. `Farkas.Consistent`: a path of case
  splits agrees with them.

## Main statements

* `Farkas.Form.low_le`: the lower bound of a form over intervals is below its value.
* `Farkas.bnd_mem`: on a consistent path, every variable lies in its interval.
* `Farkas.leaf_sound`: a passing leaf proves the claim for the inputs whose phases follow its path.
* `Farkas.sound`: **if the check passes, `c · y ≤ d` for every input in the box**.

## Implementation notes

Inputs and weights are exact fractions, as in `Englib.Core.NeuralNet`; a deployed network that
rounds needs a margin. The intervals of the neurons that are not split come from interval
propagation over the whole box (not narrowed by the splits above them).

## Summary

- Contents: proofs of properties of ReLU networks by case splits on neurons and Farkas
  multipliers (Reluplex, Marabou)
- Results: **a passing proof tree shows that every input in the box meets the claim**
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

/-- A path of case splits agrees with the input `x`: active neurons have `z ≥ 0`, inactive ones
`z ≤ 0`. -/
def Consistent (x : List ℚ) (path : List (ℕ × ℕ × Bool)) : Prop :=
  ∀ e ∈ path, (e.2.2 = true → 0 ≤ zv Q x e.1 e.2.1) ∧ (e.2.2 = false → zv Q x e.1 e.2.1 ≤ 0)

lemma V_even (x : List ℚ) (ℓ j : ℕ) : V Q x (2 * ℓ, j) = ((ins Q.net x).getD ℓ []).getD j 0 := by
  simp [V]

lemma V_odd (x : List ℚ) (ℓ j : ℕ) : V Q x (2 * ℓ + 1, j) = zv Q x ℓ j := by
  simp only [V]; rw [ite_eq_right (by omega)]; congr 1; omega

lemma V_post (x : List ℚ) {ℓ : ℕ} (h : ℓ + 1 < Q.net.length) (j : ℕ) :
    V Q x (2 * ℓ + 2, j) = max 0 (zv Q x ℓ j) := by
  rw [show 2 * ℓ + 2 = 2 * (ℓ + 1) by ring, V_even, ins_succ _ _ _ h, relu_getD]; rfl

lemma phaseOf_true {x : List ℚ} {path : List (ℕ × ℕ × Bool)} (hc : Consistent Q x path) {ℓ j : ℕ}
    (h : phaseOf path ℓ j = some true) : 0 ≤ zv Q x ℓ j := by
  unfold phaseOf at h
  obtain ⟨e, he, hb⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have := (hc e (List.mem_of_find?_eq_some he)).1 hb
  rwa [hp.1, hp.2] at this

lemma phaseOf_false {x : List ℚ} {path : List (ℕ × ℕ × Bool)} (hc : Consistent Q x path)
    {ℓ j : ℕ} (h : phaseOf path ℓ j = some false) : zv Q x ℓ j ≤ 0 := by
  unfold phaseOf at h
  obtain ⟨e, he, hb⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have := (hc e (List.mem_of_find?_eq_some he)).2 hb
  rwa [hp.1, hp.2] at this

lemma lb_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) :
    (prep Q).lb ℓ j = (affLo (Q.net.getD ℓ default) ((insB Q.net Q.lo Q.hi).getD ℓ ([], [])).1
      ((insB Q.net Q.lo Q.hi).getD ℓ ([], [])).2).getD j 0 := by
  have hb : ℓ < (insB Q.net Q.lo Q.hi).length := by rw [insB_length]; exact hl
  have hz : (Q.net.zip (insB Q.net Q.lo Q.hi))[ℓ]? =
      some (Q.net[ℓ], (insB Q.net Q.lo Q.hi)[ℓ]) := by
    rw [List.getElem?_eq_getElem (by simp; omega)]; simp
  simp only [Prep.lb, prep, preB, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map, hz]
  simp [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hb]

lemma ub_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) :
    (prep Q).ub ℓ j = (affHi (Q.net.getD ℓ default) ((insB Q.net Q.lo Q.hi).getD ℓ ([], [])).1
      ((insB Q.net Q.lo Q.hi).getD ℓ ([], [])).2).getD j 0 := by
  have hb : ℓ < (insB Q.net Q.lo Q.hi).length := by rw [insB_length]; exact hl
  have hz : (Q.net.zip (insB Q.net Q.lo Q.hi))[ℓ]? =
      some (Q.net[ℓ], (insB Q.net Q.lo Q.hi)[ℓ]) := by
    rw [List.getElem?_eq_getElem (by simp; omega)]; simp
  simp only [Prep.ub, prep, preB, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map, hz]
  simp [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hb]

/-- The output of each affine map lies in its interval. -/
lemma zv_mem {x : List ℚ} (hx : InBox Q.lo Q.hi x) {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) :
    (prep Q).lb ℓ j ≤ zv Q x ℓ j ∧ zv Q x ℓ j ≤ (prep Q).ub ℓ j := by
  rw [lb_eq Q hl, ub_eq Q hl]
  exact inBox_getD (affine_mem _ (ins_mem Q.net hx ℓ hl)) j

/-- **On a consistent path, every variable lies in its interval.** -/
theorem bnd_mem {x : List ℚ} (hx : InBox Q.lo Q.hi x) (hn : 0 < Q.net.length)
    {path : List (ℕ × ℕ × Bool)} (hc : Consistent Q x path) (k : Key) :
    (bnd (prep Q) path k).1 ≤ V Q x k ∧ V Q x k ≤ (bnd (prep Q) path k).2 := by
  obtain ⟨a, j⟩ := k
  have hnL : (prep Q).nL = Q.net.length := rfl
  unfold bnd
  simp only [hnL]
  by_cases ha : a % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
    have hm : 2 * m / 2 = m := by omega
    simp only [ha, ite_true, hm, V_even]
    by_cases h0 : m = 0
    · subst h0
      simp only [ite_true, ins_zero _ _ hn]
      exact inBox_getD hx j
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      by_cases hl : p + 1 < Q.net.length
      · rw [ite_eq_left hl, ins_succ _ _ _ hl, relu_getD]
        have hz := zv_mem Q hx (by omega : p < Q.net.length) j
        have hzv : (affine (Q.net.getD p default) ((ins Q.net x).getD p [])).getD j 0 =
            zv Q x p j := rfl
        rw [hzv]
        split
        · next hph =>
          have := phaseOf_false Q hc hph
          simp [max_eq_left this]
        · exact ⟨max_le_max hz.1 le_rfl |>.trans (by rw [max_comm]),
            (by rw [max_comm 0]; exact max_le_max hz.2 le_rfl)⟩
      · rw [ite_eq_right hl]
        simp [List.getElem?_eq_none (by rw [ins_length]; omega : (ins Q.net x).length ≤ p + 1)]
  · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
    have hm : (2 * m + 1) / 2 = m := by omega
    simp only [ha, ite_false, hm, V_odd]
    by_cases hl : m < Q.net.length
    · rw [ite_eq_left hl]
      have hz := zv_mem Q hx hl j
      split
      · next hph => exact ⟨max_le hz.1 (phaseOf_true Q hc hph), hz.2⟩
      · next hph => exact ⟨hz.1, le_min hz.2 (phaseOf_false Q hc hph)⟩
      · exact hz
    · rw [ite_eq_right hl]
      simp [zv, affine, List.getElem?_eq_none (show Q.net.length ≤ m by omega),
        show (default : Layer).W = [] from rfl]

/-! ### The facts -/

lemma row_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) :
    (prep Q).row ℓ j = (Q.net.getD ℓ default).W.getD j [] := by
  simp only [Prep.row, prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem hl]

lemma bi_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) (j : ℕ) :
    (prep Q).bi ℓ j = (Q.net.getD ℓ default).b.getD j 0 := by
  simp only [Prep.bi, prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem hl]

lemma nOut_eq {ℓ : ℕ} (hl : ℓ < Q.net.length) :
    (prep Q).nOut ℓ = min (Q.net.getD ℓ default).W.length (Q.net.getD ℓ default).b.length := by
  simp only [Prep.nOut, prep, arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem hl]

/-- Each fact a leaf may use holds for the true values, times its multiplier. -/
theorem entry_nonneg {x : List ℚ} (hx : InBox Q.lo Q.hi x) {path : List (ℕ × ℕ × Bool)}
    (hc : Consistent Q x path) {e : ℕ × ℕ × ℕ × ℚ} {f : Form}
    (h : entryForm (prep Q) path e = some f) : 0 ≤ e.2.2.2 * f.eval (V Q x) := by
  obtain ⟨kd, ℓ, j, m⟩ := e
  have hnL : (prep Q).nL = Q.net.length := rfl
  simp only [entryForm, hnL] at h
  -- `a − z` and its value
  have relu_eval : ∀ (h1 : ℓ + 1 < Q.net.length),
      (reluForm ℓ j).eval (V Q x) = max 0 (zv Q x ℓ j) - zv Q x ℓ j := by
    intro h1
    simp only [Form.eval, reluForm, evalTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, V_post Q x h1, V_odd]
    ring
  split_ifs at h with h0 h0' h1 h1' h2 h2' h3 h3'
  · -- the affine map
    obtain rfl := Option.some.inj h
    have hl := h0'.1
    have hj := h0'.2
    rw [nOut_eq Q hl] at hj
    have hv : (affForm (prep Q) ℓ j).eval (V Q x) = 0 := by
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
    have hz := zv_mem Q hx (by omega : ℓ < Q.net.length) j
    set l := (prep Q).lb ℓ j
    set u := (prep Q).ub ℓ j
    set z := zv Q x ℓ j
    have hd : 0 < u - l := by linarith
    have hv : (triForm (prep Q) ℓ j).eval (V Q x) =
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
  · -- `a = z` for an active neuron
    obtain rfl := Option.some.inj h
    obtain ⟨hl, hph⟩ := h3'
    have hz0 : 0 ≤ zv Q x ℓ j := by
      rcases hph with hph | hph
      · exact phaseOf_true Q hc hph
      · exact hph.trans (zv_mem Q hx (by omega) j).1
    rw [relu_eval hl, max_eq_right hz0, sub_self, mul_zero]

/-! ### A leaf, then the tree -/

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

lemma rest_eval (P : Prep) (W : Key → ℚ) (fs : List (ℚ × Form)) :
    (rest P fs).eval W = (target P).eval W - (fs.map fun q => q.1 * q.2.eval W).sum := by
  simp only [Form.eval, rest, evalTerms_append]
  induction fs with
  | nil => simp [evalTerms]
  | cons q fs ih =>
    simp only [List.flatMap_cons, evalTerms_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [evalTerms_scale]
    linarith

lemma target_eval (hn : 0 < Q.net.length) (x : List ℚ) :
    (target (prep Q)).eval (V Q x) = Q.d - dot Q.c (eval Q.net x) := by
  have hnL : (prep Q).nL = Q.net.length := rfl
  simp only [Form.eval, target, evalTerms_terms, hnL, Nat.zero_add, V_odd]
  rw [eval_eq _ _ hn, dot_eq_dotF]
  simp only [zv, show (prep Q).Q = Q from rfl]
  ring

/-- **A passing leaf proves the claim** for an input in the box whose phases follow its path. -/
theorem leaf_sound (hn : 0 < Q.net.length) {x : List ℚ} (hx : InBox Q.lo Q.hi x)
    {path : List (ℕ × ℕ × Bool)} (hc : Consistent Q x path) {es : List (ℕ × ℕ × ℕ × ℚ)}
    (h : leafOk (prep Q) path es = true) : dot Q.c (eval Q.net x) ≤ Q.d := by
  unfold leafOk at h
  split at h
  · exact absurd h (by simp)
  · next fs hfs =>
    have h0 := of_decide_eq_true h
    have hlow := Form.low_le (bnd_mem Q hx hn hc) (rest (prep Q) fs)
    rw [rest_eval, target_eval Q hn] at hlow
    have hsum : 0 ≤ (fs.map fun q => q.1 * q.2.eval (V Q x)).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      obtain ⟨e, _, he⟩ := mem_of_mapM _ es fs hfs q hq
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 he
      exact entry_nonneg Q hx hc hf
    linarith

lemma tree_sound (hn : 0 < Q.net.length) {x : List ℚ} (hx : InBox Q.lo Q.hi x) :
    ∀ (t : PTree) (path : List (ℕ × ℕ × Bool)), Consistent Q x path →
      (∀ q ∈ leaves path t, leafOk (prep Q) q.1 q.2 = true) → dot Q.c (eval Q.net x) ≤ Q.d
  | .leaf es, path, hc, h => leaf_sound Q hn hx hc (h (path, es) (by simp [leaves]))
  | .split ℓ j t0 t1, path, hc, h => by
    rcases le_total (zv Q x ℓ j) 0 with hz | hz
    · refine tree_sound hn hx t0 ((ℓ, j, false) :: path) ?_ fun q hq => h q ?_
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨fun h => by simp at h, fun _ => hz⟩
        · exact hc e he
      · simp [leaves, hq]
    · refine tree_sound hn hx t1 ((ℓ, j, true) :: path) ?_ fun q hq => h q ?_
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact ⟨fun _ => hz, fun h => by simp at h⟩
        · exact hc e he
      · simp [leaves, hq]

/-- **If the check passes, every input in the box meets the claim**: `c · y ≤ d` for the output
`y` of the network (in exact arithmetic). -/
theorem sound {t : PTree} (h : check (prep Q) t = true) {x : List ℚ} (hx : InBox Q.lo Q.hi x) :
    dot Q.c (eval Q.net x) ≤ Q.d := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Par.all_eq, List.all_eq_true] at h
  exact tree_sound Q h.1 hx t [] (fun e he => by simp at he)
    fun q hq => (h.2 q hq).2

end Farkas

end NeuralNet

end Englib
