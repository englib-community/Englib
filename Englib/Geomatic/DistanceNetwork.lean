/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.DistanceNetwork.Defs
public import Englib.Core.Optimization.LinearRange

/-!
# Networks of measured distances

## Summary

- Contents: points near drawing positions, joined by measured distances in 2D or 3D
- Results: **linear bounds on the displacements with exact fractions and no square roots**

## Method

Points stand near the positions of a drawing. A distance `|u₀ + w|`, with `u₀` the difference of
the drawing positions and `w` that of the displacements, has the square
`|u₀|² + 2 u₀·w + |w|²`. With `0 ≤ |w|² ≤ V`, where `V` follows from the range of each
displacement, limits on the distance are linear limits on `u₀·w`.

## Main definitions

* `DistanceNetwork.Holds`, `DistanceNetwork.row`, `DistanceNetwork.lower`,
  `DistanceNetwork.narrowed`.

## Main statements

* `DistanceNetwork.row_admits`, `DistanceNetwork.lower_le`, `DistanceNetwork.narrowed_sound`,
  `DistanceNetwork.square_range`.

## Field

ANZSRC 2020 `401306`
-/

@[expose] public section

namespace Englib.DistanceNetwork

open Englib.LinearRange

/-- The square of the distance of the points `i` and `j` displaced by `v`. -/
def square (at0 : Array Rat) (dim i j : Nat) (v : Nat → Rat) : Rat :=
  sumTo (fun c => (leg at0 dim i j c + (v (j * dim + c) - v (i * dim + c))) *
    (leg at0 dim i j c + (v (j * dim + c) - v (i * dim + c)))) dim

/-- The displacements `v` lie in the box. -/
def Inside (box : Box) (v : Nat → Rat) : Prop := ∀ k, (side box k).1 ≤ v k ∧ v k ≤ (side box k).2

/-- The displacements `v` put the two points at a distance within the limits. -/
def Holds (at0 : Array Rat) (dim : Nat) (v : Nat → Rat) (d : Dist) : Prop :=
  0 ≤ d.low ∧ 0 ≤ d.high ∧ d.low * d.low ≤ square at0 dim d.i d.j v ∧
    square at0 dim d.i d.j v ≤ d.high * d.high

variable {at0 : Array Rat} {dim : Nat} {box : Box} {v : Nat → Rat}

/-- The square of the difference of the displacements. -/
def moved (dim i j : Nat) (v : Nat → Rat) : Rat :=
  sumTo (fun c => (v (j * dim + c) - v (i * dim + c)) * (v (j * dim + c) - v (i * dim + c))) dim

lemma sumTo_le {f g : Nat → Rat} (h : ∀ c, f c ≤ g c) (n : Nat) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo]; exact add_le_add ih (h n)

lemma moved_nonneg (i j : Nat) : 0 ≤ moved dim i j v := by
  have := sumTo_le (f := fun _ => (0 : Rat))
    (g := fun c => (v (j * dim + c) - v (i * dim + c)) * (v (j * dim + c) - v (i * dim + c)))
    (fun c => mul_self_nonneg _) dim
  have h0 : ∀ n, sumTo (fun _ => (0 : Rat)) n = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [sumTo, ih]
  rw [h0] at this
  exact this

lemma moved_le (h : Inside box v) (i j : Nat) : moved dim i j v ≤ slack box dim i j := by
  refine sumTo_le (fun c => ?_) dim
  have h1 := h (j * dim + c)
  have h2 := h (i * dim + c)
  have hb : v (j * dim + c) - v (i * dim + c) ≤ reach box dim i j c :=
    le_trans (by linarith) (le_max_right _ _)
  have ha : -(reach box dim i j c) ≤ v (j * dim + c) - v (i * dim + c) := by
    have : -((side box (j * dim + c)).1 - (side box (i * dim + c)).2) ≤ reach box dim i j c :=
      le_max_left _ _
    linarith
  exact mul_self_le_mul_self_of_abs ha hb
where
  mul_self_le_mul_self_of_abs {a r : Rat} (h1 : -r ≤ a) (h2 : a ≤ r) : a * a ≤ r * r := by
    nlinarith

lemma value_flatMap (i j n : Nat) :
    value v ((List.range n).flatMap fun c =>
      [(j * dim + c, leg at0 dim i j c), (i * dim + c, -leg at0 dim i j c)]) =
    sumTo (fun c => leg at0 dim i j c * (v (j * dim + c) - v (i * dim + c))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, value_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, value, sumTo]
    ring

/-- **The square of a distance** is that of the drawing, twice the linear part, and the square of
the displacement. -/
lemma square_eq (i j : Nat) :
    square at0 dim i j v = drawn at0 dim i j + 2 * value v (along at0 dim i j) +
      moved dim i j v := by
  rw [along, value_flatMap]
  unfold square drawn moved
  generalize dim = n at *
  have : ∀ (f g : Nat → Rat) (m : Nat), sumTo (fun c => (f c + g c) * (f c + g c)) m =
      sumTo (fun c => f c * f c) m + 2 * sumTo (fun c => f c * g c) m +
        sumTo (fun c => g c * g c) m := by
    intro f g m
    induction m with
    | zero => simp [sumTo]
    | succ m ih => simp only [sumTo, ih]; ring
  exact this _ _ _

/-- A distance within its limits satisfies its linear row. -/
theorem row_admits (h : Inside box v) {d : Dist} (hd : Holds at0 dim v d) :
    (row at0 dim box d).admits (value v (row at0 dim box d).terms) = true := by
  have e := square_eq (at0 := at0) (dim := dim) (v := v) d.i d.j
  have m0 := moved_nonneg (dim := dim) (v := v) d.i d.j
  have m1 := moved_le (dim := dim) h d.i d.j
  obtain ⟨_, _, hl, hh⟩ := hd
  have l : (d.low * d.low - drawn at0 dim d.i d.j - slack box dim d.i d.j) / 2 ≤
      value v (along at0 dim d.i d.j) := by linarith
  have u : value v (along at0 dim d.i d.j) ≤
      (d.high * d.high - drawn at0 dim d.i d.j) / 2 := by linarith
  simp [row, Row.admits, l, u]

lemma value_mergeRuns (ts : Terms) (j : Nat) (s : Rat) :
    value v (mergeRuns j s ts) = s * v j + value v ts := by
  induction ts generalizing j s with
  | nil => simp [mergeRuns, value]
  | cons t ts ih =>
    rw [mergeRuns]
    split
    next hj => rw [ih, value, hj]; ring
    next => rw [value, ih, value]

lemma value_merged (ts : Terms) : value v (merged ts) = value v ts := by
  rw [← value_perm v (List.mergeSort_perm ts fun a b => decide (a.1 ≤ b.1))]
  unfold merged
  split
  next e => rw [e]
  next t rest e => rw [e, value_mergeRuns, value]

lemma boxMin_le (h : Inside box v) (ts : Terms) : boxMin box ts ≤ value v ts := by
  induction ts with
  | nil => simp [boxMin, value]
  | cons t ts ih =>
    simp only [boxMin, value]
    refine add_le_add ?_ ih
    split
    next ht => exact mul_le_mul_of_nonneg_left (h t.1).1 ht
    next ht => exact mul_le_mul_of_nonpos_left (h t.1).2 (le_of_not_ge ht)

/-- **Every choice of multipliers gives a true bound.** -/
theorem lower_le {rs : Array Row} {c : Terms} {y : List (Nat × Rat)} {b : Rat}
    (h : lower rs box c y = some b) (hv : Inside box v)
    (hr : ∀ r ∈ rs, r.admits (value v r.terms) = true) : b ≤ value v c := by
  unfold lower at h
  split at h
  next ts s hc =>
    rw [Option.some.injEq] at h
    have h1 := combine_sound v rs y ts s hc fun p _ r hp =>
      hr r (Array.mem_of_getElem? hp)
    have h2 := boxMin_le hv (merged (c ++ negate ts))
    rw [value_merged, value_append, value_negate] at h2
    linarith
  next => simp at h

lemma rows_admit (h : Inside box v) {ds : Array Dist} (hd : ∀ d ∈ ds, Holds at0 dim v d) :
    ∀ r ∈ rows at0 dim box ds, r.admits (value v r.terms) = true := by
  intro r hr
  obtain ⟨d, hm, rfl⟩ := Array.mem_map.mp hr
  exact row_admits h (hd d hm)

lemma tighten_sound {rs : Array Row} {next : Box} {t : Tighten} (hv : Inside box v)
    (hr : ∀ r ∈ rs, r.admits (value v r.terms) = true) (hn : Inside next v) :
    Inside (tighten rs box next t) v := by
  intro k
  have hk := hn t.k
  set lo := (match t.low.bind (lower rs box [(t.k, 1)]) with
    | some b => max (side next t.k).1 b
    | none => (side next t.k).1) with hlo
  set hi := (match t.high.bind (lower rs box [(t.k, -1)]) with
    | some b => min (side next t.k).2 (-b)
    | none => (side next t.k).2) with hhi
  have e : tighten rs box next t = next.setIfInBounds t.k (lo, hi) := rfl
  have l : lo ≤ v t.k := by
    rw [hlo]
    split
    next b hb =>
      obtain ⟨y, _, hy⟩ := Option.bind_eq_some_iff.mp hb
      have := lower_le hy hv hr
      simp only [value, one_mul, add_zero] at this
      exact max_le hk.1 this
    next => exact hk.1
  have u : v t.k ≤ hi := by
    rw [hhi]
    split
    next b hb =>
      obtain ⟨y, _, hy⟩ := Option.bind_eq_some_iff.mp hb
      have := lower_le hy hv hr
      simp only [value, neg_one_mul, add_zero] at this
      exact le_min hk.2 (by linarith)
    next => exact hk.2
  rw [e]
  unfold side
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  split
  next hik =>
    split
    next => exact hik ▸ ⟨l, u⟩
    next hs =>
      have := hn k
      unfold side at this
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at this
      exact this
  next =>
    have := hn k
    unfold side at this
    rwa [Array.getD_eq_getD_getElem?] at this

/-- **The narrowed box still holds the truth**: displacements in the starting box that meet every
distance are in the box after any rounds. -/
theorem narrowed_sound {ds : Array Dist} (hd : ∀ d ∈ ds, Holds at0 dim v d)
    (rounds : List (List Tighten)) (hv : Inside box v) :
    Inside (narrowed at0 dim ds box rounds) v := by
  unfold narrowed
  induction rounds generalizing box with
  | nil => exact hv
  | cons ts rounds ih =>
    refine ih ?_
    unfold round
    have hr := rows_admit hv hd
    suffices ∀ next, Inside next v →
        Inside (ts.foldl (tighten (rows at0 dim box ds) box) next) v from this box hv
    induction ts with
    | nil => exact fun _ h => h
    | cons t ts iht => exact fun next h => iht _ (tighten_sound hv hr h)

/-- **Limits on any distance**, measured or not, from bounds on its linear part. -/
theorem square_range (h : Inside box v) {i j : Nat} {a b : Rat}
    (ha : a ≤ value v (along at0 dim i j)) (hb : value v (along at0 dim i j) ≤ b) :
    drawn at0 dim i j + 2 * a ≤ square at0 dim i j v ∧
      square at0 dim i j v ≤ drawn at0 dim i j + 2 * b + slack box dim i j := by
  have e := square_eq (at0 := at0) (dim := dim) (v := v) i j
  have m0 := moved_nonneg (dim := dim) (v := v) i j
  have m1 := moved_le (dim := dim) h i j
  constructor <;> linarith

end Englib.DistanceNetwork
