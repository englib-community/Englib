/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validation.FewTests.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# A bound over a whole domain from a few tests

A test tells the value of a quantity at one point. To say anything between the tests one must
assume something about the quantity there. Here the assumption is a range of slopes along each
input: a known trend (from `0` up, without limit), a greatest slope (from `-L` to `L`), or any
mixture. From it, one test bounds the quantity everywhere: moving from the test to another point,
the quantity rises by at most the sum, over the inputs, of the greatest rise the slopes allow.

The quantity `f` is a function of real inputs: a measured quantity itself, or the error of a model
(the model's value minus the real one).

## Main definitions

* `FewTests.HasSlopes s R f`: **the assumption**: when one input rises alone, inside `R`, `f`
  changes by at least the least slope and at most the greatest slope times the move.
* `FewTests.costR s x y`: the most `f` can rise from `x` to `y`, a real number or `∞`.
* `FewTests.Test.Holds`: a test is true of `f`: `f` is in its interval at some point of its box.
* `FewTests.Slope`, `FewTests.Cover`, `FewTests.Problem.check` (in `FewTests.Defs`): the
  assumption, the evidence and the check.

## Main statements

* `FewTests.HasSlopes.of_deriv`: **bounds on the partial derivatives give the assumption** (mean
  value theorem).
* `FewTests.HasSlopes.le_add_costR`: `f y ≤ f x + costR s x y`.
* `FewTests.Problem.le_high`, `FewTests.Problem.low_le`: **a checked claim holds on the whole
  domain**, for every `f` with the assumed slopes that agrees with the tests.
* `FewTests.exists_of_agree`: **if no two tests contradict the assumption, some `f` meets it and
  all the tests** (the extension theorem of McShane and of Whitney, with slopes that may be
  infinite), so the claim is never about nothing (`FewTests.Problem.exists_fit`).
* `FewTests.exists_through`: **the bound is the best possible**: every value between the lower and
  the upper bound of all the tests together, at any point, is taken by some such `f`.

## Implementation notes

The slopes are an assumption about reality. Tests can contradict it; they cannot prove it. The
extension theorem is E. J. McShane, *Extension of range of functions*, Bulletin of the American
Mathematical Society 40 (1934) 837–842, <https://doi.org/10.1090/S0002-9904-1934-05978-0>. With an
infinite slope the usual formula may give `∞`; since the tests are finite in number, a large finite
slope in its place does the same work.

`exists_through` is about tests whose inputs are known exactly. When the inputs of a test are only
known to lie in a box, the bound is valid but may not be the least one.

## Tags

validation, few tests, Lipschitz, monotone, extension theorem, domain of use

## Summary

- Contents: a bound of a quantity, or of the error of a model, over a whole box of inputs, from a
  few tests and an assumed range of slopes along each input (a trend, a greatest slope, or both)
- Results: **the bound holds at every point of the domain; tests that no such quantity can meet are
  refused, and if none are, one exists; the bound is the best possible for exact test inputs**
-/

@[expose] public section

open Function Set

namespace Englib

namespace FewTests

variable {n : ℕ}

/-! ### The assumption and the greatest rise -/

/-- **The assumption**: inside `R`, when input `j` alone rises from `x j` to `t`, the quantity `f`
changes by at least `lo * (t - x j)` and at most `hi * (t - x j)`, where `lo` and `hi` are the
slopes allowed for that input (a missing one is no limit). It is a statement about reality: nothing
here shows that a real quantity has it. -/
def HasSlopes (s : Fin n → Slope) (R : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ R, ∀ (j : Fin n) (t : ℝ), x j ≤ t → update x j t ∈ R →
    (∀ a ∈ (s j).lo, (a : ℝ) * (t - x j) ≤ f (update x j t) - f x) ∧
      ∀ b ∈ (s j).hi, f (update x j t) - f x ≤ (b : ℝ) * (t - x j)

/-- An optional limit as a real number, `∞` when there is none. -/
noncomputable def lim : Option ℚ → WithTop ℝ
  | none => ⊤
  | some c => ((c : ℝ) : WithTop ℝ)

/-- The most a quantity with the slopes `s` can rise when the input moves by the real `h`. -/
noncomputable def Slope.riseR (s : Slope) (h : ℝ) : WithTop ℝ :=
  if 0 < h then s.hi.elim ⊤ (fun b => (((b : ℝ) * h : ℝ) : WithTop ℝ))
  else if h < 0 then s.lo.elim ⊤ (fun a => (((a : ℝ) * h : ℝ) : WithTop ℝ)) else 0

/-- **The most the quantity can rise from `x` to `y`**: the sum over the inputs; `∞` if the slopes
give no limit. -/
noncomputable def costR (s : Fin n → Slope) (x y : Fin n → ℝ) : WithTop ℝ :=
  ∑ j, (s j).riseR (y j - x j)

theorem HasSlopes.mono {s : Fin n → Slope} {R S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h : HasSlopes s R f) (hS : S ⊆ R) : HasSlopes s S f :=
  fun x hx j t ht hu => h x (hS hx) j t ht (hS hu)

/-- The slopes of `-f`. -/
theorem HasSlopes.neg {s : Fin n → Slope} {R : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h : HasSlopes s R f) : HasSlopes (fun j => (s j).neg) R (fun x => - f x) := by
  intro x hx j t ht hu
  obtain ⟨h1, h2⟩ := h x hx j t ht hu
  constructor
  · intro a ha
    simp only [Slope.neg, Option.mem_def, Option.map_eq_some_iff] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have := h2 b hb
    push_cast
    linarith
  · intro b hb
    simp only [Slope.neg, Option.mem_def, Option.map_eq_some_iff] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have := h1 a ha
    push_cast
    linarith

/-- **Bounds on the partial derivatives give the assumption.** If along every line of the box
`[l, u]` parallel to an axis `f` is continuous, and inside it has a derivative between the least
and the greatest slope of that input, then `f` has those slopes on the box. -/
theorem HasSlopes.of_deriv {s : Fin n → Slope} {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (h : ∀ x ∈ Icc l u, ∀ j,
      ContinuousOn (fun t => f (update x j t)) (Icc (l j) (u j)) ∧
      ∀ t ∈ Ioo (l j) (u j), ∃ m, HasDerivAt (fun t => f (update x j t)) m t ∧
        (∀ a ∈ (s j).lo, (a : ℝ) ≤ m) ∧ ∀ b ∈ (s j).hi, m ≤ (b : ℝ)) :
    HasSlopes s (Icc l u) f := by
  intro x hx j t ht hu
  obtain ⟨hc, hd⟩ := h x hx j
  rcases ht.eq_or_lt with rfl | hlt
  · simp
  have hl : l j ≤ x j := hx.1 j
  have ht' : t ≤ u j := by simpa using hu.2 j
  have hpos : 0 < t - x j := sub_pos.2 hlt
  have hin : ∀ y ∈ Ioo (x j) t, y ∈ Ioo (l j) (u j) := fun y hy =>
    ⟨hl.trans_lt hy.1, hy.2.trans_le ht'⟩
  obtain ⟨c, hcm, hce⟩ := exists_hasDerivAt_eq_slope (fun t => f (update x j t))
    (deriv fun t => f (update x j t)) hlt (hc.mono (Icc_subset_Icc hl ht'))
    (fun y hy => by
      obtain ⟨m, hm, -⟩ := hd y (hin y hy)
      rw [hm.deriv]; exact hm)
  obtain ⟨m, hm, hma, hmb⟩ := hd c (hin c hcm)
  rw [hm.deriv, eq_div_iff hpos.ne'] at hce
  simp only [update_eq_self] at hce
  constructor
  · intro a ha
    rw [← hce]
    exact mul_le_mul_of_nonneg_right (hma a ha) hpos.le
  · intro b hb
    rw [← hce]
    exact mul_le_mul_of_nonneg_right (hmb b hb) hpos.le

/-- One input moves: `f` rises by at most `riseR`. -/
theorem HasSlopes.le_update {s : Fin n → Slope} {R : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h : HasSlopes s R f) {z : Fin n → ℝ} (hz : z ∈ R) {j : Fin n} {t : ℝ}
    (hu : update z j t ∈ R) :
    (f (update z j t) : WithTop ℝ) ≤ f z + (s j).riseR (t - z j) := by
  unfold Slope.riseR
  rcases lt_trichotomy (z j) t with hlt | heq | hgt
  · rw [ite_eq_left (sub_pos.2 hlt)]
    cases hb : (s j).hi with
    | none => simp
    | some b =>
      have := (h z hz j t hlt.le hu).2 b hb
      simp only [Option.elim]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · subst heq; simp
  · rw [ite_eq_right (by linarith), ite_eq_left (sub_neg.2 hgt)]
    cases ha : (s j).lo with
    | none => simp
    | some a =>
      have := (h (update z j t) hu j (z j) (by simpa using hgt.le) (by simpa using hz)).1 a ha
      simp only [update_self, update_idem, update_eq_self] at this
      simp only [Option.elim]
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith

/-- **From `x` to `y` the quantity rises by at most `costR s x y`**, on a box: move the inputs one
after the other. -/
theorem HasSlopes.le_add_costR {s : Fin n → Slope} {l u : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (h : HasSlopes s (Icc l u) f) {x y : Fin n → ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    (f y : WithTop ℝ) ≤ f x + costR s x y := by
  classical
  have mem : ∀ S : Finset (Fin n), S.piecewise y x ∈ Icc l u := fun S =>
    ⟨fun j => by by_cases hj : j ∈ S <;> simp [hj, hx.1 j, hy.1 j],
      fun j => by by_cases hj : j ∈ S <;> simp [hj, hx.2 j, hy.2 j]⟩
  have key : ∀ S : Finset (Fin n), (f (S.piecewise y x) : WithTop ℝ) ≤
      f x + ∑ j ∈ S, (s j).riseR (y j - x j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      have hm := mem (insert j S)
      rw [Finset.piecewise_insert] at hm ⊢
      have h1 := h.le_update (mem S) hm
      rw [Finset.piecewise_eq_of_notMem _ _ _ hj] at h1
      rw [Finset.sum_insert hj, add_comm ((s j).riseR _), ← add_assoc]
      exact h1.trans (add_le_add_left ih _)
  simpa [costR] using key Finset.univ

/-! ### The check is right -/

/-- The points of a box. -/
def boxSet (n : ℕ) (B : Box) : Set (Fin n → ℝ) :=
  Icc (fun j => ((B.getD j (0, 0)).1 : ℝ)) (fun j => ((B.getD j (0, 0)).2 : ℝ))

/-- **The test is true of `f`**: at some point of the box of the test, `f` is in its interval. -/
def Test.Holds (n : ℕ) (t : Test) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ ξ ∈ boxSet n t.range, (t.lo : ℝ) ≤ f ξ ∧ f ξ ≤ t.hi

theorem lim_rise (s : Slope) (h : ℚ) : lim (s.rise h) = s.riseR h := by
  unfold Slope.rise Slope.riseR
  simp only [Rat.cast_pos, Rat.cast_lt_zero]
  split_ifs
  · cases s.hi <;> simp [lim]
  · cases s.lo <;> simp [lim]
  · simp [lim]

theorem lim_total (g : ℕ → Option ℚ) (m : ℕ) :
    lim (total g m) = ∑ j ∈ Finset.range m, lim (g j) := by
  induction m with
  | zero => simp [total, lim]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, total]
    cases g m with
    | none => simp [lim]
    | some b => cases total g m <;> simp [lim]

theorem lim_cost (s : Array Slope) (x y : Array Rat) (n : ℕ) :
    lim (cost s x y n) = costR (fun j : Fin n => s.getD j default)
      (fun j => (x.getD j 0 : ℝ)) (fun j => (y.getD j 0 : ℝ)) := by
  rw [cost, lim_total, costR,
    ← Fin.sum_univ_eq_sum_range (fun j => lim ((s.getD j default).rise (y.getD j 0 - x.getD j 0)))]
  exact Finset.sum_congr rfl fun j _ => by rw [lim_rise]; push_cast; rfl

/-- The greatest rise over an interval of moves is at one of its ends. -/
theorem riseR_le_riseIn {s : Slope} (hs : s.ok = true) {p q : ℚ} {h : ℝ} (hp : (p : ℝ) ≤ h)
    (hq : h ≤ (q : ℝ)) : s.riseR h ≤ lim (s.riseIn p q) := by
  obtain ⟨lo, hi⟩ := s
  unfold Slope.riseIn
  have ep := lim_rise ⟨lo, hi⟩ p
  have eq := lim_rise ⟨lo, hi⟩ q
  cases h1 : Slope.rise ⟨lo, hi⟩ p with
  | none => simp [lim]
  | some a =>
    cases h2 : Slope.rise ⟨lo, hi⟩ q with
    | none => simp [lim]
    | some b =>
      simp only [lim, h1] at ep
      simp only [lim, h2] at eq
      simp only [lim, Rat.cast_max]
      unfold Slope.riseR at ep eq ⊢
      simp only at ep eq ⊢
      rcases lt_trichotomy h 0 with hn | rfl | hpos
      · have hp0 : (p : ℝ) < 0 := hp.trans_lt hn
        rw [ite_eq_right hn.not_gt, ite_eq_left hn]
        rw [ite_eq_right hp0.not_gt, ite_eq_left hp0] at ep
        cases lo with
        | none => simp at ep
        | some A =>
          simp only [Option.elim, WithTop.coe_inj, WithTop.coe_le_coe] at ep ⊢
          rcases le_total (A : ℝ) 0 with hA | hA
          · exact le_max_of_le_left (by rw [ep]; nlinarith)
          · rcases lt_trichotomy (q : ℝ) 0 with hq0 | hq0 | hq0
            · rw [ite_eq_right hq0.not_gt, ite_eq_left hq0] at eq
              simp only [Option.elim, WithTop.coe_inj] at eq
              exact le_max_of_le_right (by rw [eq]; nlinarith)
            · rw [hq0] at eq
              simp only [lt_irrefl, ite_false] at eq
              have eq' : (b : ℝ) = 0 := by exact_mod_cast eq
              exact le_max_of_le_right (by rw [eq']; nlinarith)
            · rw [ite_eq_left hq0] at eq
              cases hi with
              | none => simp at eq
              | some B =>
                simp only [Option.elim, WithTop.coe_inj] at eq
                have hAB : (A : ℝ) ≤ B := by
                  exact_mod_cast (by simpa [Slope.ok] using hs : A ≤ B)
                exact le_max_of_le_right (by rw [eq]; nlinarith)
      · simp only [lt_irrefl, ite_false]
        rw [← WithTop.coe_zero, WithTop.coe_le_coe]
        rcases hp.eq_or_lt with hp0 | hp0
        · rw [hp0] at ep
          simp only [lt_irrefl, ite_false] at ep
          have ep' : (a : ℝ) = 0 := by exact_mod_cast ep
          exact le_max_of_le_left ep'.ge
        rcases hq.eq_or_lt with hq0 | hq0
        · rw [← hq0] at eq
          simp only [lt_irrefl, ite_false] at eq
          have eq' : (b : ℝ) = 0 := by exact_mod_cast eq
          exact le_max_of_le_right eq'.ge
        rw [ite_eq_right hp0.not_gt, ite_eq_left hp0] at ep
        rw [ite_eq_left hq0] at eq
        cases lo with
        | none => simp at ep
        | some A =>
          cases hi with
          | none => simp at eq
          | some B =>
            simp only [Option.elim, WithTop.coe_inj] at ep eq
            have hAB : (A : ℝ) ≤ B := by
              exact_mod_cast (by simpa [Slope.ok] using hs : A ≤ B)
            rcases le_total (A : ℝ) 0 with hA | hA
            · exact le_max_of_le_left (by rw [ep]; nlinarith)
            · exact le_max_of_le_right (by rw [eq]; nlinarith)
      · have hq0 : 0 < (q : ℝ) := hpos.trans_le hq
        rw [ite_eq_left hpos]
        rw [ite_eq_left hq0] at eq
        cases hi with
        | none => simp at eq
        | some B =>
          simp only [Option.elim, WithTop.coe_inj, WithTop.coe_le_coe] at eq ⊢
          rcases le_total 0 (B : ℝ) with hB | hB
          · exact le_max_of_le_right (by rw [eq]; nlinarith)
          · rcases lt_trichotomy (p : ℝ) 0 with hp0 | hp0 | hp0
            · rw [ite_eq_right hp0.not_gt, ite_eq_left hp0] at ep
              cases lo with
              | none => simp at ep
              | some A =>
                simp only [Option.elim, WithTop.coe_inj] at ep
                have hAB : (A : ℝ) ≤ B := by
                  exact_mod_cast (by simpa [Slope.ok] using hs : A ≤ B)
                exact le_max_of_le_left (by rw [ep]; nlinarith)
            · rw [hp0] at ep
              simp only [lt_irrefl, ite_false] at ep
              have ep' : (a : ℝ) = 0 := by exact_mod_cast ep
              exact le_max_of_le_left (by rw [ep']; nlinarith)
            · rw [ite_eq_left hp0] at ep
              simp only [Option.elim, WithTop.coe_inj] at ep
              exact le_max_of_le_left (by rw [ep]; nlinarith)

theorem costR_le_costIn {s : Array Slope} {n : ℕ}
    (hs : ∀ j < n, (s.getD j default).ok = true) {T C : Box} {x y : Fin n → ℝ}
    (hx : x ∈ boxSet n T) (hy : y ∈ boxSet n C) :
    costR (fun j : Fin n => s.getD j default) x y ≤ lim (costIn s T C n) := by
  rw [costIn, lim_total, costR, ← Fin.sum_univ_eq_sum_range (fun j => lim
    ((s.getD j default).riseIn ((C.getD j (0, 0)).1 - (T.getD j (0, 0)).2)
      ((C.getD j (0, 0)).2 - (T.getD j (0, 0)).1)))]
  refine Finset.sum_le_sum fun j _ => riseR_le_riseIn (hs j j.isLt) ?_ ?_
  · have h1 := hy.1 j
    have h2 := hx.2 j
    push_cast
    exact sub_le_sub h1 h2
  · have h1 := hy.2 j
    have h2 := hx.1 j
    push_cast
    exact sub_le_sub h1 h2

theorem mem_boxSet_set {n : ℕ} {C : Box} {j : ℕ} {a b c d : ℚ} (hj : C[j]? = some (a, b))
    {x : Fin n → ℝ} (hx : x ∈ boxSet n C)
    (h : ∀ hn : j < n, (c : ℝ) ≤ x ⟨j, hn⟩ ∧ x ⟨j, hn⟩ ≤ d) :
    x ∈ boxSet n (C.set! j (c, d)) := by
  have hlt : j < C.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (by omega)] at hj
    simp at hj
  have key : ∀ i : Fin n, ((C.set! j (c, d)).getD i (0, 0)).1 ≤ x i ∧
      x i ≤ ((C.set! j (c, d)).getD i (0, 0)).2 := by
    intro i
    by_cases hi : j = i
    · subst hi
      simpa [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds, hlt] using h i.isLt
    · simpa [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds, hi] using And.intro (hx.1 i) (hx.2 i)
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

/-- A checked cover proves `f ≤ H` in its cell. -/
theorem Cover.le_of_check {s : Array Slope} {n : ℕ}
    (hs : ∀ j < n, (s.getD j default).ok = true) {ts : Array Test} {H : ℚ} {R : Box}
    {f : (Fin n → ℝ) → ℝ} (hf : HasSlopes (fun j : Fin n => s.getD j default) (boxSet n R) f)
    (hR : ∀ t ∈ ts, boxSet n t.range ⊆ boxSet n R) (ht : ∀ t ∈ ts, t.Holds n f) :
    ∀ (p : Cover) (C : Box), p.check s n ts H C = true →
      ∀ x ∈ boxSet n C, x ∈ boxSet n R → f x ≤ H := by
  intro p
  induction p with
  | test i =>
    intro C h x hx hxR
    simp only [Cover.check] at h
    cases hi : ts[i]? with
    | none => simp [hi] at h
    | some t =>
      simp only [hi, leafOk] at h
      have hm : t ∈ ts := Array.mem_of_getElem? hi
      obtain ⟨ξ, hξ, -, hv⟩ := ht t hm
      have h1 := hf.le_add_costR (hR t hm hξ) hxR
      have h2 := costR_le_costIn hs hξ hx
      cases hc : costIn s t.range C n with
      | none => simp [hc] at h
      | some c =>
        simp only [hc, decide_eq_true_eq] at h
        rw [hc] at h2
        have h3 : (f x : WithTop ℝ) ≤ ((f ξ + c : ℝ) : WithTop ℝ) := by
          rw [WithTop.coe_add]
          exact h1.trans (add_le_add_right h2 _)
        rw [WithTop.coe_le_coe] at h3
        have h4 : (t.hi : ℝ) + c ≤ H := by exact_mod_cast h
        linarith
  | cut j v p q ihp ihq =>
    intro C h x hx hxR
    simp only [Cover.check] at h
    cases hj : C[j]? with
    | none => simp [hj] at h
    | some ab =>
      obtain ⟨a, b⟩ := ab
      simp only [hj, Bool.and_eq_true] at h
      have hget : C.getD j (0, 0) = (a, b) := by
        simp [Array.getD_eq_getD_getElem?, hj]
      by_cases hn : j < n
      · have hxl := hx.1 ⟨j, hn⟩
        have hxu := hx.2 ⟨j, hn⟩
        simp only [hget] at hxl hxu
        rcases le_total (x ⟨j, hn⟩) v with hle | hle
        · exact ihp _ h.1 x (mem_boxSet_set hj hx fun _ => ⟨hxl, hle⟩) hxR
        · exact ihq _ h.2 x (mem_boxSet_set hj hx fun _ => ⟨hle, hxu⟩) hxR
      · exact ihp _ h.1 x (mem_boxSet_set hj hx fun hn' => absurd hn' hn) hxR

theorem within_subset {n : ℕ} {A B : Box} (h : within n A B = true) :
    boxSet n B ⊆ boxSet n A := by
  simp only [within, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  intro x hx
  exact ⟨fun j => (Rat.cast_le.2 (h j j.isLt).1).trans (hx.1 j),
    fun j => (hx.2 j).trans (Rat.cast_le.2 (h j j.isLt).2)⟩

/-- The slopes of a problem, input by input. -/
def Problem.slope (P : Problem) : Fin P.n → Slope := fun j => P.slopes.getD j default

variable {P : Problem}

theorem Problem.parts (h : P.check = true) :
    (P.slopesOk = true ∧ P.placesOk = true) ∧ P.agree = true ∧ P.lowOk = true ∧
      P.highOk = true := by
  simp only [Problem.check, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem Problem.slope_ok (h : P.check = true) : ∀ j < P.n, (P.slopes.getD j default).ok = true := by
  simpa [Problem.slopesOk] using (Problem.parts h).1.1

theorem Problem.dom_subset (h : P.check = true) : boxSet P.n P.dom ⊆ boxSet P.n P.region := by
  have := (Problem.parts h).1.2
  simp only [Problem.placesOk, Bool.and_eq_true] at this
  exact within_subset this.1

theorem Problem.range_subset (h : P.check = true) :
    ∀ t ∈ P.tests, boxSet P.n t.range ⊆ boxSet P.n P.region := by
  have := (Problem.parts h).1.2
  simp only [Problem.placesOk, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at this
  exact fun t ht => within_subset (this.2 t ht).1

/-- **`f ≤ high` on the whole domain**, for a checked claim and every quantity `f` that has the
assumed slopes on the region and of which the tests are true. -/
theorem Problem.le_high (h : P.check = true) {f : (Fin P.n → ℝ) → ℝ}
    (hf : HasSlopes P.slope (boxSet P.n P.region) f) (ht : ∀ t ∈ P.tests, t.Holds P.n f)
    {H : ℚ} {p : Cover} (hH : P.high = some (H, p)) : ∀ x ∈ boxSet P.n P.dom, f x ≤ H := by
  have hc := (Problem.parts h).2.2.2
  simp only [Problem.highOk, hH] at hc
  exact fun x hx => p.le_of_check (Problem.slope_ok h) hf (Problem.range_subset h) ht _ hc x hx
    (Problem.dom_subset h hx)

theorem getD_map_neg (s : Array Slope) (j : ℕ) :
    (s.map Slope.neg).getD j default = (s.getD j default).neg := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases s[j]? <;> rfl

theorem Slope.neg_ok {s : Slope} (h : s.ok = true) : s.neg.ok = true := by
  obtain ⟨lo, hi⟩ := s
  cases lo <;> cases hi <;> simp_all [Slope.ok, Slope.neg]

theorem Test.Holds.neg {t : Test} {f : (Fin n → ℝ) → ℝ} (h : t.Holds n f) :
    t.neg.Holds n (fun x => - f x) := by
  obtain ⟨ξ, hξ, h1, h2⟩ := h
  exact ⟨ξ, hξ, by simpa [Test.neg] using h2, by simpa [Test.neg] using h1⟩

/-- **`low ≤ f` on the whole domain**, for a checked claim and every quantity `f` that has the
assumed slopes on the region and of which the tests are true. -/
theorem Problem.low_le (h : P.check = true) {f : (Fin P.n → ℝ) → ℝ}
    (hf : HasSlopes P.slope (boxSet P.n P.region) f) (ht : ∀ t ∈ P.tests, t.Holds P.n f)
    {L : ℚ} {p : Cover} (hL : P.low = some (L, p)) : ∀ x ∈ boxSet P.n P.dom, (L : ℝ) ≤ f x := by
  have hc := (Problem.parts h).2.2.1
  simp only [Problem.lowOk, hL] at hc
  intro x hx
  have key := p.le_of_check (s := P.slopes.map Slope.neg) (n := P.n) (R := P.region)
    (ts := P.tests.map Test.neg) (f := fun x => - f x)
    (fun j hj => by rw [getD_map_neg]; exact Slope.neg_ok (Problem.slope_ok h j hj))
    (by simpa only [getD_map_neg, Problem.slope] using hf.neg)
    (by
      intro t ht'
      obtain ⟨u, hu, rfl⟩ := Array.mem_map.1 ht'
      exact Problem.range_subset h u hu)
    (by
      intro t ht'
      obtain ⟨u, hu, rfl⟩ := Array.mem_map.1 ht'
      exact (ht u hu).neg)
    _ hc x hx (Problem.dom_subset h hx)
  push_cast at key
  linarith

/-! ### The tests and the assumption can be met together -/

/-- The least slope, `-M` when there is none. -/
def Slope.loAt (s : Slope) (M : ℕ) : ℝ := s.lo.elim (-(M : ℝ)) fun a => (a : ℝ)

/-- The greatest slope, `M` when there is none. -/
def Slope.hiAt (s : Slope) (M : ℕ) : ℝ := s.hi.elim (M : ℝ) fun b => (b : ℝ)

/-- The greatest rise with every missing limit replaced by a slope of size `M`. -/
noncomputable def costAt (s : Fin n → Slope) (M : ℕ) (x y : Fin n → ℝ) : ℝ :=
  ∑ j, max ((s j).loAt M * (y j - x j)) ((s j).hiAt M * (y j - x j))

theorem costAt_self (s : Fin n → Slope) (M : ℕ) (x : Fin n → ℝ) : costAt s M x x = 0 := by
  simp [costAt]

theorem costAt_triangle (s : Fin n → Slope) (M : ℕ) (x y z : Fin n → ℝ) :
    costAt s M x z ≤ costAt s M x y + costAt s M y z := by
  unfold costAt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => max_le ?_ ?_
  · rw [show z j - x j = (y j - x j) + (z j - y j) by ring, mul_add]
    exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · rw [show z j - x j = (y j - x j) + (z j - y j) by ring, mul_add]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Some slope is allowed, and it is between the two ends once `M` is large. -/
theorem Slope.exists_mem {s : Slope} (h : s.ok = true) :
    ∃ m : ℝ, ∀ M : ℕ, |m| ≤ M → s.loAt M ≤ m ∧ m ≤ s.hiAt M := by
  obtain ⟨lo, hi⟩ := s
  cases lo with
  | none =>
    cases hi with
    | none => exact ⟨0, fun M hM => by simp [Slope.loAt, Slope.hiAt]⟩
    | some b =>
      exact ⟨b, fun M hM => by simpa [Slope.loAt, Slope.hiAt] using neg_le.1 ((abs_le'.1 hM).2)⟩
  | some a =>
    cases hi with
    | none =>
      exact ⟨a, fun M hM => by simpa [Slope.loAt, Slope.hiAt] using (abs_le'.1 hM).1⟩
    | some b =>
      have : a ≤ b := by simpa [Slope.ok] using h
      exact ⟨a, fun M hM => by simpa [Slope.loAt, Slope.hiAt] using this⟩

/-- Once `M` is large, the finite slopes allow any finite rise that the given slopes allow. -/
theorem eventually_le_costAt {s : Fin n → Slope} (hs : ∀ j, (s j).ok = true)
    {x y : Fin n → ℝ} {p q : ℝ} (h : (q : WithTop ℝ) ≤ p + costR s x y) :
    ∀ᶠ M : ℕ in Filter.atTop, q ≤ p + costAt s M x y := by
  by_cases ht : costR s x y = ⊤
  · obtain ⟨j, -, hj⟩ := WithTop.sum_eq_top.1 ht
    choose m hm using fun i => Slope.exists_mem (hs i)
    have hh : y j - x j ≠ 0 := by
      intro h0
      simp [Slope.riseR, h0] at hj
    have habs : 0 < |y j - x j| := abs_pos.2 hh
    have hbig : ∀ᶠ M : ℕ in Filter.atTop, ∀ i, |m i| ≤ M :=
      Filter.eventually_all.2 fun i =>
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |m i|
    filter_upwards [hbig, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      ((q - p - ∑ i ∈ Finset.univ.erase j, m i * (y i - x i)) / |y j - x j|)] with M h1 h2
    rw [div_le_iff₀ habs] at h2
    unfold costAt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h3 : ∑ i ∈ Finset.univ.erase j, m i * (y i - x i) ≤ ∑ i ∈ Finset.univ.erase j,
        max ((s i).loAt M * (y i - x i)) ((s i).hiAt M * (y i - x i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨h4, h5⟩ := hm i M (h1 i)
      rcases le_total 0 (y i - x i) with h6 | h6
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_right h5 h6)
      · exact le_max_of_le_left (mul_le_mul_of_nonpos_right h4 h6)
    have h4 : (M : ℝ) * |y j - x j| ≤
        max ((s j).loAt M * (y j - x j)) ((s j).hiAt M * (y j - x j)) := by
      unfold Slope.riseR at hj
      rcases lt_or_gt_of_ne hh with hneg | hpos
      · rw [ite_eq_right hneg.not_gt, ite_eq_left hneg] at hj
        cases hl : (s j).lo with
        | some a => rw [hl] at hj; exact absurd hj WithTop.coe_ne_top
        | none =>
          refine le_max_of_le_left ?_
          rw [abs_of_neg hneg]
          simp only [Slope.loAt, hl, Option.elim]
          exact (by ring : (M : ℝ) * -(y j - x j) = -(M : ℝ) * (y j - x j)).le
      · rw [ite_eq_left hpos] at hj
        cases hl : (s j).hi with
        | some a => rw [hl] at hj; exact absurd hj WithTop.coe_ne_top
        | none =>
          refine le_max_of_le_right ?_
          simp [Slope.hiAt, hl, abs_of_pos hpos]
    linarith
  · refine Filter.Eventually.of_forall fun M => ?_
    have key : costR s x y ≤ (costAt s M x y : WithTop ℝ) := by
      unfold costR costAt at *
      rw [WithTop.coe_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : (s j).riseR (y j - x j) ≠ ⊤ := fun h => ht (WithTop.sum_eq_top.2 ⟨j, hj, h⟩)
      unfold Slope.riseR at hne ⊢
      split_ifs at hne ⊢ with h1 h2
      · cases hb : (s j).hi with
        | none => simp [hb] at hne
        | some b =>
          simp only [Option.elim, WithTop.coe_le_coe]
          exact le_max_of_le_right (by simp [Slope.hiAt, hb])
      · cases hb : (s j).lo with
        | none => simp [hb] at hne
        | some b =>
          simp only [Option.elim, WithTop.coe_le_coe]
          exact le_max_of_le_left (by simp [Slope.loAt, hb])
      · have : y j - x j = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
        simp [this]
    have h2 : (q : WithTop ℝ) ≤ ((p + costAt s M x y : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_add]
      exact h.trans (add_le_add_right key _)
    exact WithTop.coe_le_coe.1 h2

/-- A function that rises by at most `costAt` between any two points has the slopes `s`. -/
theorem hasSlopes_of_costAt {s : Fin n → Slope} {M : ℕ}
    (hM : ∀ j, (s j).loAt M ≤ (s j).hiAt M) {f : (Fin n → ℝ) → ℝ}
    (h : ∀ x y, f y ≤ f x + costAt s M x y) : HasSlopes s univ f := by
  classical
  intro x _ j t ht _
  have h0 : 0 ≤ t - x j := sub_nonneg.2 ht
  have one : ∀ (z w : Fin n → ℝ), (∀ i, i ≠ j → w i = z i) → costAt s M z w =
      max ((s j).loAt M * (w j - z j)) ((s j).hiAt M * (w j - z j)) := by
    intro z w hzw
    unfold costAt
    rw [Finset.sum_eq_single j]
    · intro i _ hi; simp [hzw i hi]
    · simp
  have h1 := h x (update x j t)
  have h2 := h (update x j t) x
  rw [one _ _ fun i hi => by simp [hi]] at h1
  rw [one _ _ fun i hi => by simp [hi]] at h2
  simp only [update_self] at h1 h2
  rw [max_eq_right (mul_le_mul_of_nonneg_right (hM j) h0)] at h1
  rw [max_eq_left (mul_le_mul_of_nonpos_right (hM j) (by linarith))] at h2
  constructor
  · intro a ha
    have : (s j).loAt M = a := by simp [Slope.loAt, Option.mem_def.1 ha]
    rw [this] at h2
    linarith
  · intro b hb
    have : (s j).hiAt M = b := by simp [Slope.hiAt, Option.mem_def.1 hb]
    rw [this] at h1
    linarith

/-- **The assumption and the tests can be met together** (after McShane 1934). Tests at the points
`ξ i`, each allowing the values from `lo i` to `hi i`: if no pair contradicts the slopes, that is
`lo k ≤ hi i + costR s (ξ i) (ξ k)` for all `i`, `k`, then some function has the slopes everywhere
and agrees with every test. -/
theorem exists_of_agree {ι : Type*} [Finite ι] [Nonempty ι] {s : Fin n → Slope}
    (hs : ∀ j, (s j).ok = true) {ξ : ι → Fin n → ℝ} {lo hi : ι → ℝ}
    (h : ∀ i k, (lo k : WithTop ℝ) ≤ hi i + costR s (ξ i) (ξ k)) :
    ∃ f : (Fin n → ℝ) → ℝ, HasSlopes s univ f ∧ ∀ i, lo i ≤ f (ξ i) ∧ f (ξ i) ≤ hi i := by
  classical
  have := Fintype.ofFinite ι
  choose m hm using fun j => Slope.exists_mem (hs j)
  have e1 : ∀ᶠ M : ℕ in Filter.atTop, ∀ i k, lo k ≤ hi i + costAt s M (ξ i) (ξ k) :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k =>
      eventually_le_costAt hs (h i k)
  have e2 : ∀ᶠ M : ℕ in Filter.atTop, ∀ j, |m j| ≤ M :=
    Filter.eventually_all.2 fun j =>
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |m j|
  obtain ⟨M, h1, h2⟩ := (e1.and e2).exists
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine ⟨fun x => Finset.univ.inf' hne fun i => hi i + costAt s M (ξ i) x,
    hasSlopes_of_costAt (M := M) (fun j => (hm j M (h2 j)).1.trans (hm j M (h2 j)).2) ?_,
    fun k => ⟨?_, ?_⟩⟩
  · intro x y
    rw [← sub_le_iff_le_add]
    refine Finset.le_inf' _ _ fun i hi' => ?_
    have a := Finset.inf'_le (fun i => hi i + costAt s M (ξ i) y) hi'
    have b := costAt_triangle s M (ξ i) x y
    linarith
  · exact Finset.le_inf' _ _ fun i _ => h1 i k
  · refine (Finset.inf'_le _ (Finset.mem_univ k)).trans ?_
    rw [costAt_self, add_zero]

/-- **The bound is the best possible.** Take a point `x` and a value `v` that no test excludes:
`v ≤ hi i + costR s (ξ i) x` and `lo i ≤ v + costR s x (ξ i)` for every test `i`. Then some
function has the slopes, agrees with every test, and takes the value `v` at `x`. So the least of
the upper bounds of the single tests cannot be improved, nor the greatest of the lower bounds. -/
theorem exists_through {ι : Type*} [Finite ι] {s : Fin n → Slope}
    (hs : ∀ j, (s j).ok = true) {ξ : ι → Fin n → ℝ} {lo hi : ι → ℝ}
    (h : ∀ i k, (lo k : WithTop ℝ) ≤ hi i + costR s (ξ i) (ξ k)) {x : Fin n → ℝ} {v : ℝ}
    (h1 : ∀ i, (v : WithTop ℝ) ≤ hi i + costR s (ξ i) x)
    (h2 : ∀ i, (lo i : WithTop ℝ) ≤ v + costR s x (ξ i)) :
    ∃ f : (Fin n → ℝ) → ℝ, HasSlopes s univ f ∧ (∀ i, lo i ≤ f (ξ i) ∧ f (ξ i) ≤ hi i) ∧
      f x = v := by
  have h0 : costR s x x = 0 := by simp [costR, Slope.riseR]
  obtain ⟨f, hf, ht⟩ := exists_of_agree (ι := Option ι) hs
    (ξ := fun o => o.elim x ξ) (lo := fun o => o.elim v lo) (hi := fun o => o.elim v hi)
    (by
      rintro (_ | i) (_ | k)
      · simp [h0]
      · exact h2 k
      · exact h1 i
      · exact h i k)
  exact ⟨f, hf, fun i => ht (some i), le_antisymm (ht none).2 (ht none).1⟩

/-- The inputs of a test as set, as a point. -/
def Test.point (n : ℕ) (t : Test) : Fin n → ℝ := fun j => (t.at_.getD j 0 : ℝ)

/-- Some quantity has the assumed slopes, everywhere, and agrees with every test at the inputs as
set. -/
theorem Problem.exists_at (h : P.check = true) :
    ∃ f, HasSlopes P.slope univ f ∧
      ∀ t ∈ P.tests, (t.lo : ℝ) ≤ f (t.point P.n) ∧ f (t.point P.n) ≤ t.hi := by
  have hs := Problem.slope_ok h
  have hag := (Problem.parts h).2.1
  simp only [Problem.agree, Array.all_eq_true_iff_forall_mem] at hag
  rcases Nat.eq_zero_or_pos P.tests.size with h0 | hpos
  · have he : P.tests = #[] := Array.eq_empty_of_size_eq_zero h0
    obtain ⟨f, hf, -⟩ := exists_through (ι := Empty) (s := P.slope) (fun j => hs j j.isLt)
      (ξ := fun i => i.elim) (lo := fun i => i.elim) (hi := fun i => i.elim)
      (fun i => i.elim) (x := 0) (v := 0) (fun i => i.elim) (fun i => i.elim)
    exact ⟨f, hf, by simp [he]⟩
  have : Nonempty (Fin P.tests.size) := ⟨⟨0, hpos⟩⟩
  obtain ⟨f, hf, ht⟩ := exists_of_agree (ι := Fin P.tests.size) (s := P.slope)
    (fun j => hs j j.isLt)
    (ξ := fun i j => (P.tests[i].at_.getD j 0 : ℝ))
    (lo := fun i => (P.tests[i].lo : ℝ)) (hi := fun i => (P.tests[i].hi : ℝ)) (by
      intro i k
      have hp := hag _ (Array.getElem_mem i.isLt) _ (Array.getElem_mem k.isLt)
      have hc := lim_cost P.slopes P.tests[i].at_ P.tests[k].at_ P.n
      unfold Problem.slope
      rw [← hc]
      unfold pairOk at hp
      cases hv : cost P.slopes P.tests[i].at_ P.tests[k].at_ P.n with
      | none => simp [lim]
      | some c =>
        simp only [Fin.getElem_fin] at hv
        simp only [hv, decide_eq_true_eq] at hp
        simp only [lim]
        rw [← WithTop.coe_add, WithTop.coe_le_coe]
        exact_mod_cast hp)
  refine ⟨f, hf, fun t htm => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem htm
  exact ht ⟨i, hi⟩

/-- **A checked claim is never about nothing**: some quantity has the assumed slopes, everywhere,
and all the tests are true of it. -/
theorem Problem.exists_fit (h : P.check = true) :
    ∃ f, HasSlopes P.slope univ f ∧ ∀ t ∈ P.tests, t.Holds P.n f := by
  obtain ⟨f, hf, ht⟩ := Problem.exists_at h
  refine ⟨f, hf, fun t htm => ⟨t.point P.n, ?_, ht t htm⟩⟩
  have hin := (Problem.parts h).1.2
  simp only [Problem.placesOk, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at hin
  have hr := (hin.2 t htm).2
  simp only [Test.inside, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hr
  exact ⟨fun j => Rat.cast_le.2 (hr j j.isLt).1, fun j => Rat.cast_le.2 (hr j j.isLt).2⟩

end FewTests

end Englib
