/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Signal.Temporal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Requirements with times on recorded signals

A requirement such as "within 2 s of a stop request the speed is at most 0.1" is a formula of
signal temporal logic (`Temporal.Formula`). `Temporal.holds` and `Temporal.fails` say what it
means on a set of times `D` with signals `x`, and `Cells.eval` decides it on a record cut into
cells, with bounds of the signals on each cell. `Cells.sound` proves that what `Cells.eval`
claims is true for every signal inside those bounds.

Times are real. The same meaning covers two readings of a record. By samples, `D` is the set of
sample times and the claim is about the samples only. Between samples, `D` is the whole duration
and the claim is about every signal through the samples that changes no faster than a stated rate.

A requirement that looks further ahead than the record is not decided: `always` holds, and
`eventually` fails, only when the whole window is on record. Likewise `once` fails and
`historically` holds only when their past window is on record.

The logic is that of O. Maler and D. Nickovic, *Monitoring temporal properties of continuous
signals* (2004); the margin is a claimed lower bound of the robustness of A. Donzé and
O. Maler, *Robust satisfaction of temporal logic over real-valued signals* (2010).

What it does not cover: that the sensor reads the true value; that the clock is right; a signal
that changes faster than the stated rate.

## Field

400702 (Automation engineering).

## Summary

- Contents: signal temporal logic on recorded signals, by samples or between them with a rate
  limit
- Results: **what the evaluation claims holds, or fails, for every signal within the bounds**
-/

@[expose] public section

namespace Englib.Temporal

variable (D : Set ℝ) (start stop : ℚ) (x : ℝ → ℕ → ℝ) (margin : ℚ)

/-- What it means for a requirement to hold, and to fail, at time `t`: the first component is
"holds", the second "fails". The times are those of `D`; the record runs from `start` to
`stop`. -/
def meaning : Formula → ℝ → Prop × Prop
  | .atom i atLeast v => fun t =>
    if atLeast then ((v + margin : ℚ) ≤ x t i, x t i < (v - margin : ℚ))
    else (x t i ≤ (v - margin : ℚ), ((v + margin : ℚ) : ℝ) < x t i)
  | .not f => fun t => ((meaning f t).2, (meaning f t).1)
  | .and f g => fun t =>
    ((meaning f t).1 ∧ (meaning g t).1, (meaning f t).2 ∨ (meaning g t).2)
  | .or f g => fun t =>
    ((meaning f t).1 ∨ (meaning g t).1, (meaning f t).2 ∧ (meaning g t).2)
  | .always a b f => fun t =>
    (t + b ≤ stop ∧ ∀ s ∈ D, t + a ≤ s → s ≤ t + b → (meaning f s).1,
     ∃ s ∈ D, t + a ≤ s ∧ s ≤ t + b ∧ (meaning f s).2)
  | .eventually a b f => fun t =>
    (∃ s ∈ D, t + a ≤ s ∧ s ≤ t + b ∧ (meaning f s).1,
     t + b ≤ stop ∧ ∀ s ∈ D, t + a ≤ s → s ≤ t + b → (meaning f s).2)
  | .once a b f => fun t =>
    (∃ s ∈ D, t - b ≤ s ∧ s ≤ t - a ∧ (meaning f s).1,
     start ≤ t - b ∧ ∀ s ∈ D, t - b ≤ s → s ≤ t - a → (meaning f s).2)
  | .historically a b f => fun t =>
    (start ≤ t - b ∧ ∀ s ∈ D, t - b ≤ s → s ≤ t - a → (meaning f s).1,
     ∃ s ∈ D, t - b ≤ s ∧ s ≤ t - a ∧ (meaning f s).2)
  | .since a b f g => fun t =>
    (∃ s ∈ D, t - b ≤ s ∧ s ≤ t - a ∧ (meaning g s).1 ∧
        ∀ u ∈ D, s ≤ u → u ≤ t → (meaning f u).1,
     start ≤ t - b ∧ ∀ s ∈ D, t - b ≤ s → s ≤ t - a →
        (meaning g s).2 ∨ ∃ u ∈ D, s ≤ u ∧ u ≤ t ∧ (meaning f u).2)
  | .upTo a b f g => fun t =>
    (∃ s ∈ D, t + a ≤ s ∧ s ≤ t + b ∧ (meaning g s).1 ∧
        ∀ u ∈ D, t ≤ u → u ≤ s → (meaning f u).1,
     t + b ≤ stop ∧ ∀ s ∈ D, t + a ≤ s → s ≤ t + b →
        (meaning g s).2 ∨ ∃ u ∈ D, t ≤ u ∧ u ≤ s ∧ (meaning f u).2)

/-- The requirement holds at `t`. -/
def holds (f : Formula) (t : ℝ) : Prop := (meaning D start stop x margin f t).1

/-- The requirement fails at `t`. -/
def fails (f : Formula) (t : ℝ) : Prop := (meaning D start stop x margin f t).2

/-! ### The runs of a row -/

lemma runs_spec : ∀ (l : List Bool) (i k : ℕ), k < (runs l).getD i 0 → l[i + k]? = some true
  | [], i, k, h => by simp [runs] at h
  | b :: bs, i + 1, k, h => by
    have := runs_spec bs i k (by simpa [runs] using h)
    rw [show i + 1 + k = (i + k) + 1 by omega]
    simpa using this
  | b :: bs, 0, k, h => by
    cases b
    · simp [runs] at h
    · cases k with
      | zero => simp
      | succ k =>
        have h' : k < (runs bs).getD 0 0 := by
          have he : (runs bs).headD 0 = (runs bs).getD 0 0 := by
            cases runs bs <;> rfl
          simp only [runs, ↓reduceIte, List.getD_cons_zero, he] at h
          omega
        have := runs_spec bs 0 k h'
        simpa using this

lemma Row.get_of (m : ℕ) (p : ℕ → Bool) (j : ℕ) :
    (Row.of m p).get j = (decide (j < m) && p j) := by
  by_cases h : j < m <;> simp [Row.of, Row.get, Array.getD_eq_getD_getElem?, h]

lemma Row.all_of {m : ℕ} {p : ℕ → Bool} {lo hi k : ℕ} (h : (Row.of m p).all lo hi = true)
    (hlo : lo ≤ k) (hhi : k < hi) : k < m ∧ p k = true := by
  have hk : k - lo < (Row.of m p).run.getD lo 0 := by
    have := of_decide_eq_true h
    omega
  have := runs_spec (Row.of m p).val.toList lo (k - lo)
    (by simpa [Row.of, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD] using hk)
  rw [show lo + (k - lo) = k by omega] at this
  have hv : (Row.of m p).val.toList[k]? = if k < m then some (p k) else none := by
    by_cases hm : k < m <;> simp [Row.of, hm]
  rw [hv] at this
  split at this
  case isTrue hm => exact ⟨hm, Option.some.inj this⟩
  case isFalse => exact absurd this (by simp)

/-! ### Soundness -/

/-- The cells are in order, and the times of the record are the union of the cells. -/
structure Cells.Fits (c : Cells) (D : Set ℝ) (x : ℝ → ℕ → ℝ) : Prop where
  l_le_r : ∀ j < c.m, c.l j ≤ c.r j
  l_mono : ∀ i j, i ≤ j → j < c.m → c.l i ≤ c.l j
  r_mono : ∀ i j, i ≤ j → j < c.m → c.r i ≤ c.r j
  r_le_l : ∀ i j, i < j → j < c.m → c.r i ≤ c.l j
  times : ∀ t : ℝ, t ∈ D ↔ ∃ j < c.m, (c.l j : ℝ) ≤ t ∧ t ≤ c.r j
  lo_le : ∀ (i j : ℕ) (t : ℝ), j < c.m → (c.l j : ℝ) ≤ t → t ≤ c.r j → (c.lo i j : ℝ) ≤ x t i
  le_hi : ∀ (i j : ℕ) (t : ℝ), j < c.m → (c.l j : ℝ) ≤ t → t ≤ c.r j → x t i ≤ (c.hi i j : ℝ)

/-- The claim of a row: where it says true, `P` holds at all times of the cell. -/
def Cells.Claims (c : Cells) (a : Row) (P : ℝ → Prop) : Prop :=
  ∀ j, a.get j = true → j < c.m ∧ ∀ t : ℝ, (c.l j : ℝ) ≤ t → t ≤ c.r j → P t

variable {D start stop x margin} {c : Cells}

lemma Cells.claims_of {p : ℕ → Bool} {P : ℝ → Prop}
    (h : ∀ j < c.m, p j = true → ∀ t : ℝ, (c.l j : ℝ) ≤ t → t ≤ c.r j → P t) :
    c.Claims (Row.of c.m p) P := by
  intro j hj
  rw [Row.get_of, Bool.and_eq_true, decide_eq_true_eq] at hj
  exact ⟨hj.1, h j hj.1 hj.2⟩

/-- A time of `D` in `[x, y]` lies in a cell between `first x` and `past y`. -/
lemma Cells.in_range (hf : c.Fits D x) {X Y : ℚ} {s : ℝ} (h1 : (c.first X).2 = true)
    (h2 : (c.past Y).2 = true) (hX : (X : ℝ) ≤ s) (hY : s ≤ Y) {k : ℕ} (hk : k < c.m)
    (hl : (c.l k : ℝ) ≤ s) (hr : s ≤ c.r k) : (c.first X).1 ≤ k ∧ k < (c.past Y).1 := by
  have h1' : (c.first X).1 ≤ c.m ∧ ((c.first X).1 = 0 ∨ c.r ((c.first X).1 - 1) < X) := by
    simpa [Cells.first, Bool.and_eq_true, Bool.or_eq_true] using h1
  have h2' : c.m ≤ (c.past Y).1 ∨ Y < c.l (c.past Y).1 := by
    simpa [Cells.past, Bool.or_eq_true, decide_eq_true_eq] using h2
  constructor
  · rcases Nat.lt_or_ge k (c.first X).1 with hlt | hge
    · exfalso
      have h0 : (c.first X).1 ≠ 0 := by omega
      have hr' := h1'.2.resolve_left h0
      have hle := h1'.1
      rcases Nat.lt_or_ge ((c.first X).1 - 1) c.m with hm | hm
      · have h3 := hf.r_mono k ((c.first X).1 - 1) (by omega) hm
        have : (X : ℝ) ≤ c.r ((c.first X).1 - 1) := le_trans hX (le_trans hr (mod_cast h3))
        exact absurd hr' (not_lt.2 (mod_cast this))
      · omega
    · exact hge
  · rcases Nat.lt_or_ge k (c.past Y).1 with hlt | hge
    · exact hlt
    · exfalso
      rcases h2' with h' | h'
      · omega
      · have h3 := hf.l_mono _ k hge hk
        have : (c.l (c.past Y).1 : ℝ) ≤ Y := le_trans (mod_cast h3) (le_trans hl hY)
        exact absurd h' (not_lt.2 (mod_cast this))

lemma Cells.everywhere_sound (hf : c.Fits D x) {p : ℕ → Bool} {P : ℝ → Prop} {X Y : ℚ}
    (hp : c.Claims (Row.of c.m p) P) (h : c.everywhere (Row.of c.m p) X Y = true) :
    ∀ s ∈ D, (X : ℝ) ≤ s → s ≤ Y → P s := by
  intro s hs hX hY
  simp only [Cells.everywhere, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨k, hk, hl, hr⟩ := (hf.times s).1 hs
  obtain ⟨ha, hb⟩ := Cells.in_range hf h1 h2 hX hY hk hl hr
  obtain ⟨hk', hpk⟩ := Row.all_of h3 ha hb
  exact (hp k (by rw [Row.get_of]; simp [hk', hpk])).2 s hl hr

/-- A cell that meets `[x, y]` gives a time of `D` in it. -/
lemma Cells.meets (hf : c.Fits D x) {k : ℕ} (hk : k < c.m) {X Y : ℚ} (hXY : X ≤ Y)
    (h1 : X ≤ c.r k) (h2 : c.l k ≤ Y) :
    ∃ s : ℚ, (s : ℝ) ∈ D ∧ X ≤ s ∧ s ≤ Y ∧ c.l k ≤ s ∧ s ≤ c.r k ∧ s = max (c.l k) X := by
  have hr := hf.l_le_r k hk
  refine ⟨max (c.l k) X, (hf.times _).2 ⟨k, hk, ?_, ?_⟩, le_max_right _ _, max_le h2 hXY,
    le_max_left _ _, max_le hr h1, rfl⟩
  · exact_mod_cast le_max_left (c.l k) X
  · exact_mod_cast max_le hr h1

lemma Cells.somewhere_sound (hf : c.Fits D x) {a no : Row} {P : ℝ → Prop} {X Y : ℚ}
    (hp : c.Claims a P) (h : c.somewhere a no X Y = true) :
    ∃ s ∈ D, (X : ℝ) ≤ s ∧ s ≤ Y ∧ P s := by
  simp only [Cells.somewhere, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk, ha⟩, hXY⟩, h1⟩, h2⟩ := h
  obtain ⟨s, hs, hX, hY, hl, hr, -⟩ := Cells.meets hf hk hXY h1 h2
  exact ⟨s, hs, mod_cast hX, mod_cast hY, (hp _ ha).2 s (mod_cast hl) (mod_cast hr)⟩

/-- A row made by `Row.of` for the cells. -/
def Cells.Made (c : Cells) (a : Row) : Prop := ∃ p, a = Row.of c.m p

lemma Cells.eval_made (margin : ℚ) (f : Formula) :
    c.Made (c.eval margin f).1 ∧ c.Made (c.eval margin f).2 := by
  induction f with
  | not f ih =>
    simp only [Cells.eval]
    exact ⟨ih.2, ih.1⟩
  | atom i atLeast v =>
    cases atLeast <;> simp only [Cells.eval, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  | _ =>
    simp only [Cells.eval]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

lemma Cells.upToHolds_sound (hf : c.Fits D x) {pf pg : ℕ → Bool} {gNo : Row} {a b : ℚ}
    {P Q : ℝ → Prop} (hP : c.Claims (Row.of c.m pf) P) (hQ : c.Claims (Row.of c.m pg) Q)
    {j : ℕ} (hj : j < c.m)
    (h : c.upToHolds a b (Row.of c.m pf) (Row.of c.m pg) gNo j = true) {t : ℝ}
    (ht : (c.l j : ℝ) ≤ t) (ht' : t ≤ c.r j) :
    ∃ s ∈ D, t + a ≤ s ∧ s ≤ t + b ∧ Q s ∧ ∀ u ∈ D, t ≤ u → u ≤ s → P u := by
  simp only [Cells.upToHolds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hk, hg⟩, hXY⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨s, hs, hX, hY, hl, hr, hsm⟩ := Cells.meets hf hk hXY h1 h2
  have hX' : (c.r j : ℝ) + a ≤ s := by exact_mod_cast hX
  have hY' : (s : ℝ) ≤ c.l j + b := by exact_mod_cast hY
  refine ⟨s, hs, by linarith, by linarith, (hQ _ hg).2 s (mod_cast hl) (mod_cast hr),
    fun u hu htu hus => ?_⟩
  obtain ⟨i, hi, hil, hir⟩ := (hf.times u).1 hu
  rw [← hsm] at h3 h4
  have h3' : c.m ≤ (c.past s).1 ∨ s < c.l (c.past s).1 := by
    simpa [Cells.past, Bool.or_eq_true, decide_eq_true_eq] using h3
  have below : ∀ i < c.m, (c.l i : ℝ) ≤ s → i < (c.past s).1 := fun i hi hil => by
    rcases Nat.lt_or_ge i (c.past s).1 with h | hge
    · exact h
    · rcases h3' with h' | h'
      · omega
      · have h0 := hf.l_mono _ i hge hi
        have : (c.l (c.past s).1 : ℝ) ≤ s := le_trans (mod_cast h0) hil
        exact absurd h' (not_lt.2 (mod_cast this))
  rcases lt_or_ge i j with hij | hij
  · -- `u` is where cell `i` and cell `j` touch
    have h1 : (c.r i : ℝ) ≤ c.l j := by exact_mod_cast hf.r_le_l i j hij hj
    have hu' : u = c.l j := le_antisymm (le_trans hir h1) (le_trans ht htu)
    have hjlt := below j hj (by linarith)
    obtain ⟨hj', hpj⟩ := Row.all_of h4 le_rfl hjlt
    exact (hP j (by rw [Row.get_of]; simp [hj', hpj])).2 u (le_of_eq hu'.symm)
      (hu' ▸ mod_cast hf.l_le_r j hj)
  · obtain ⟨hi', hpi⟩ := Row.all_of h4 hij (below i hi (le_trans hil hus))
    exact (hP i (by rw [Row.get_of]; simp [hi', hpi])).2 u hil hir

lemma Cells.upToFails_sound (hf : c.Fits D x) {pf pg : ℕ → Bool} {fNo : Row} {a b : ℚ}
    {P Q : ℝ → Prop} (hP : c.Claims (Row.of c.m pf) P) (hQ : c.Claims (Row.of c.m pg) Q)
    (ha : 0 ≤ a) {j : ℕ} (hj : j < c.m)
    (h : c.upToFails a b (Row.of c.m pf) fNo (Row.of c.m pg) j = true) {t : ℝ}
    (ht : (c.l j : ℝ) ≤ t) (ht' : t ≤ c.r j) :
    t + b ≤ c.stop ∧ ∀ s ∈ D, t + a ≤ s → s ≤ t + b →
      Q s ∨ ∃ u ∈ D, t ≤ u ∧ u ≤ s ∧ P u := by
  simp only [Cells.upToFails, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hstop, h1⟩, h2⟩, h3⟩ := h
  have hstop' : (c.r j : ℝ) + b ≤ c.stop := by exact_mod_cast hstop
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨by linarith, fun s hs hsa hsb => ?_⟩
  obtain ⟨k, hk, hl, hr⟩ := (hf.times s).1 hs
  obtain ⟨hka, hkb⟩ := Cells.in_range hf h1 h2 (X := c.l j + a) (Y := c.r j + b) (s := s)
    (by push_cast; linarith) (by push_cast; linarith) hk hl hr
  have hg : ∀ hi, (Row.of c.m pg).all (c.first (c.l j + a)).1 hi = true → k < hi →
      Q s ∨ ∃ u ∈ D, t ≤ u ∧ u ≤ s ∧ P u := fun hi hall hlt => by
    obtain ⟨hk', hpk⟩ := Row.all_of hall hka hlt
    exact Or.inl ((hQ k (by rw [Row.get_of]; simp [hk', hpk])).2 s hl hr)
  generalize fNo.find j = i at h3
  split at h3
  case isFalse => exact hg _ h3 hkb
  case isTrue hc =>
    obtain ⟨⟨hi, hfi⟩, hji⟩ := hc
    have hPi := (hP i hfi).2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    have here : i = j → Q s ∨ ∃ u ∈ D, t ≤ u ∧ u ≤ s ∧ P u := fun hij =>
      Or.inr ⟨t, (hf.times t).2 ⟨j, hj, ht, ht'⟩, le_rfl, by linarith,
        hPi t (hij ▸ ht) (hij ▸ ht')⟩
    have later : j < i → (c.l i : ℝ) ≤ s → Q s ∨ ∃ u ∈ D, t ≤ u ∧ u ≤ s ∧ P u :=
      fun hij his => by
        have h0 : (c.r j : ℝ) ≤ c.l i := by exact_mod_cast hf.r_le_l j i hij hi
        have hir : (c.l i : ℝ) ≤ c.r i := by exact_mod_cast hf.l_le_r i hi
        exact Or.inr ⟨c.l i, (hf.times _).2 ⟨i, hi, le_rfl, hir⟩, by linarith, his,
          hPi _ le_rfl hir⟩
    rcases eq_or_lt_of_le hji with hij | hij
    · exact here hij.symm
    rcases h3 with (h | hix) | hall
    · exact here h
    · have : (c.l i : ℝ) ≤ c.l j + a := by exact_mod_cast hix
      exact later hij (by linarith)
    · rcases lt_or_ge k i with hki | hki
      · exact hg _ hall (lt_min hkb hki)
      · have h1 : (c.l i : ℝ) ≤ c.l k := by exact_mod_cast hf.l_mono i k hki hk
        exact later hij (le_trans h1 hl)

/-! ### The record run backwards -/

lemma Cells.mirror_fits (hf : c.Fits D x) :
    c.mirror.Fits (Neg.neg ⁻¹' D) fun t i => x (-t) i where
  l_le_r j hj := by
    replace hj : j < c.m := hj
    exact neg_le_neg (hf.l_le_r _ (by omega))
  l_mono i j hij hj := by
    replace hj : j < c.m := hj
    exact neg_le_neg (hf.r_mono _ _ (by omega) (by omega))
  r_mono i j hij hj := by
    replace hj : j < c.m := hj
    exact neg_le_neg (hf.l_mono _ _ (by omega) (by omega))
  r_le_l i j hij hj := by
    replace hj : j < c.m := hj
    exact neg_le_neg (hf.r_le_l _ _ (by omega) (by omega))
  times t := by
    rw [Set.mem_preimage, hf.times]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      refine ⟨c.m - 1 - j, show c.m - 1 - j < c.m by omega, ?_⟩
      have e : c.m - 1 - (c.m - 1 - j) = j := by omega
      simp only [Cells.mirror, e, Rat.cast_neg]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, hj, h1, h2⟩
      replace hj : j < c.m := hj
      simp only [Cells.mirror, Rat.cast_neg] at h1 h2
      exact ⟨c.m - 1 - j, by omega, by linarith, by linarith⟩
  lo_le i j t hj h1 h2 := by
    replace hj : j < c.m := hj
    simp only [Cells.mirror, Rat.cast_neg] at h1 h2
    exact hf.lo_le i _ (-t) (by omega) (by linarith) (by linarith)
  le_hi i j t hj h1 h2 := by
    replace hj : j < c.m := hj
    simp only [Cells.mirror, Rat.cast_neg] at h1 h2
    exact hf.le_hi i _ (-t) (by omega) (by linarith) (by linarith)

/-- A claim about the record is a claim about the record run backwards. -/
lemma Cells.claims_mirror {p : ℕ → Bool} {P : ℝ → Prop} (h : c.Claims (Row.of c.m p) P) :
    c.mirror.Claims (c.flip (Row.of c.m p)) fun t => P (-t) := by
  refine c.mirror.claims_of fun j hj hp t h1 h2 => ?_
  replace hj : j < c.m := hj
  simp only [Cells.mirror, Rat.cast_neg] at h1 h2
  exact (h _ hp).2 (-t) (by linarith) (by linarith)

/-- And back. -/
lemma Cells.claims_flip {p : ℕ → Bool} {P : ℝ → Prop}
    (h : c.mirror.Claims (Row.of c.m p) fun t => P (-t)) : c.Claims (c.flip (Row.of c.m p)) P := by
  refine c.claims_of fun j hj hp t h1 h2 => ?_
  have e : c.m - 1 - (c.m - 1 - j) = j := by omega
  have := (h _ hp).2 (-t) (by simp only [Cells.mirror, e, Rat.cast_neg]; linarith)
    (by simp only [Cells.mirror, e, Rat.cast_neg]; linarith)
  simpa using this

/-- **Soundness**: on a record that fits the signals, what the evaluation claims for a cell is
true at all its times. -/
theorem Cells.sound (hf : c.Fits D x) (f : Formula) (hw : f.forward = true) :
    c.Claims (c.eval margin f).1 (holds D (c.l 0) c.stop x margin f) ∧
      c.Claims (c.eval margin f).2 (fails D (c.l 0) c.stop x margin f) := by
  induction f with
  | atom i atLeast v =>
    cases atLeast <;> simp only [Cells.eval, Bool.false_eq_true, ↓reduceIte] <;>
      refine ⟨c.claims_of fun j hj h t ht ht' => ?_, c.claims_of fun j hj h t ht ht' => ?_⟩ <;>
    · have h' := of_decide_eq_true h
      have h1 := hf.lo_le i j t hj ht ht'
      have h2 := hf.le_hi i j t hj ht ht'
      simp only [holds, fails, meaning, Bool.false_eq_true, ↓reduceIte]
      first
        | exact le_trans (by exact_mod_cast h') h1
        | exact lt_of_le_of_lt h2 (by exact_mod_cast h')
        | exact le_trans h2 (by exact_mod_cast h')
        | exact lt_of_lt_of_le (by exact_mod_cast h') h1
  | not f ih => exact ⟨(ih hw).2, (ih hw).1⟩
  | and f g ihf ihg =>
    simp only [Formula.forward, Bool.and_eq_true] at hw
    obtain ⟨f1, f2⟩ := ihf hw.1
    obtain ⟨g1, g2⟩ := ihg hw.2
    refine ⟨c.claims_of fun j _ h t ht ht' => ?_, c.claims_of fun j _ h t ht ht' => ?_⟩
    · rw [Bool.and_eq_true] at h
      exact ⟨(f1 j h.1).2 t ht ht', (g1 j h.2).2 t ht ht'⟩
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl ((f2 j h).2 t ht ht')
      · exact Or.inr ((g2 j h).2 t ht ht')
  | or f g ihf ihg =>
    simp only [Formula.forward, Bool.and_eq_true] at hw
    obtain ⟨f1, f2⟩ := ihf hw.1
    obtain ⟨g1, g2⟩ := ihg hw.2
    refine ⟨c.claims_of fun j _ h t ht ht' => ?_, c.claims_of fun j _ h t ht ht' => ?_⟩
    · rcases Bool.or_eq_true_iff.1 h with h | h
      · exact Or.inl ((f1 j h).2 t ht ht')
      · exact Or.inr ((g1 j h).2 t ht ht')
    · rw [Bool.and_eq_true] at h
      exact ⟨(f2 j h.1).2 t ht ht', (g2 j h.2).2 t ht ht'⟩
  | always a b f ih =>
    simp only [Formula.forward, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨f1, f2⟩ := ih hw.2
    obtain ⟨p1, hp1⟩ := (c.eval_made margin f).1
    refine ⟨c.claims_of fun j hj h t ht ht' => ?_, c.claims_of fun j hj h t ht ht' => ?_⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hs' : (c.r j : ℝ) + b ≤ c.stop := by exact_mod_cast h.1
      refine ⟨by linarith, fun s hs h1 h2 => ?_⟩
      rw [hp1] at h f1
      exact c.everywhere_sound hf f1 h.2 s hs (by push_cast; linarith) (by push_cast; linarith)
    · obtain ⟨s, hs, h1, h2, hP⟩ := c.somewhere_sound hf f2 h
      push_cast at h1 h2
      exact ⟨s, hs, by linarith, by linarith, hP⟩
  | eventually a b f ih =>
    simp only [Formula.forward, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨f1, f2⟩ := ih hw.2
    obtain ⟨p2, hp2⟩ := (c.eval_made margin f).2
    refine ⟨c.claims_of fun j hj h t ht ht' => ?_, c.claims_of fun j hj h t ht ht' => ?_⟩
    · obtain ⟨s, hs, h1, h2, hP⟩ := c.somewhere_sound hf f1 h
      push_cast at h1 h2
      exact ⟨s, hs, by linarith, by linarith, hP⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hs' : (c.r j : ℝ) + b ≤ c.stop := by exact_mod_cast h.1
      refine ⟨by linarith, fun s hs h1 h2 => ?_⟩
      rw [hp2] at h f2
      exact c.everywhere_sound hf f2 h.2 s hs (by push_cast; linarith) (by push_cast; linarith)
  | once a b f ih =>
    simp only [Formula.forward, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨f1, f2⟩ := ih hw.2
    obtain ⟨p2, hp2⟩ := (c.eval_made margin f).2
    refine ⟨c.claims_of fun j hj h t ht ht' => ?_, c.claims_of fun j hj h t ht ht' => ?_⟩
    · obtain ⟨s, hs, h1, h2, hP⟩ := c.somewhere_sound hf f1 h
      push_cast at h1 h2
      exact ⟨s, hs, by linarith, by linarith, hP⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hs' : (c.l 0 : ℝ) ≤ c.l j - b := by exact_mod_cast h.1
      refine ⟨by linarith, fun s hs h1 h2 => ?_⟩
      rw [hp2] at h f2
      exact c.everywhere_sound hf f2 h.2 s hs (by push_cast; linarith) (by push_cast; linarith)
  | historically a b f ih =>
    simp only [Formula.forward, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨f1, f2⟩ := ih hw.2
    obtain ⟨p1, hp1⟩ := (c.eval_made margin f).1
    refine ⟨c.claims_of fun j hj h t ht ht' => ?_, c.claims_of fun j hj h t ht ht' => ?_⟩
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hs' : (c.l 0 : ℝ) ≤ c.l j - b := by exact_mod_cast h.1
      refine ⟨by linarith, fun s hs h1 h2 => ?_⟩
      rw [hp1] at h f1
      exact c.everywhere_sound hf f1 h.2 s hs (by push_cast; linarith) (by push_cast; linarith)
    · obtain ⟨s, hs, h1, h2, hP⟩ := c.somewhere_sound hf f2 h
      push_cast at h1 h2
      exact ⟨s, hs, by linarith, by linarith, hP⟩
  | since a b f g ihf ihg =>
    simp only [Formula.forward, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨f1, f2⟩ := ihf hw.1.2
    obtain ⟨g1, g2⟩ := ihg hw.2
    obtain ⟨pf1, hf1⟩ := (c.eval_made margin f).1
    obtain ⟨pf2, hf2⟩ := (c.eval_made margin f).2
    obtain ⟨pg1, hg1⟩ := (c.eval_made margin g).1
    obtain ⟨pg2, hg2⟩ := (c.eval_made margin g).2
    rw [hf1] at f1
    rw [hf2] at f2
    rw [hg1] at g1
    rw [hg2] at g2
    have hm := Cells.mirror_fits hf
    simp only [Cells.eval, hf1, hf2, hg1, hg2]
    refine ⟨Cells.claims_flip (c.mirror.claims_of fun j hj h t ht ht' => ?_),
      Cells.claims_flip (c.mirror.claims_of fun j hj h t ht ht' => ?_)⟩
    · obtain ⟨s, hs, h1, h2, hQ, hP⟩ := c.mirror.upToHolds_sound hm (Cells.claims_mirror f1)
        (Cells.claims_mirror g1) hj h ht ht'
      refine ⟨-s, hs, by linarith, by linarith, hQ, fun u hu hsu hut => ?_⟩
      have := hP (-u) (by simpa using hu) (by linarith) (by linarith)
      simpa only [neg_neg, holds] using this
    · obtain ⟨hstop, hall⟩ := c.mirror.upToFails_sound hm (Cells.claims_mirror f2)
        (Cells.claims_mirror g2) hw.1.1 hj h ht ht'
      simp only [Cells.mirror, Rat.cast_neg] at hstop
      refine ⟨by linarith, fun s hs h1 h2 => ?_⟩
      rcases hall (-s) (by simpa using hs) (by linarith) (by linarith) with hQ | ⟨u, hu, h3, h4, hP⟩
      · exact Or.inl (by simpa only [neg_neg, fails] using hQ)
      · exact Or.inr ⟨-u, hu, by linarith, by linarith, hP⟩
  | upTo a b f g ihf ihg =>
    simp only [Formula.forward, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨f1, f2⟩ := ihf hw.1.2
    obtain ⟨g1, g2⟩ := ihg hw.2
    obtain ⟨pf1, hf1⟩ := (c.eval_made margin f).1
    obtain ⟨pf2, hf2⟩ := (c.eval_made margin f).2
    obtain ⟨pg1, hg1⟩ := (c.eval_made margin g).1
    obtain ⟨pg2, hg2⟩ := (c.eval_made margin g).2
    rw [hf1] at f1
    rw [hf2] at f2
    rw [hg1] at g1
    rw [hg2] at g2
    refine ⟨c.claims_of fun j hj h t ht ht' => ?_, c.claims_of fun j hj h t ht ht' => ?_⟩
    · rw [hf1, hg1] at h
      exact c.upToHolds_sound hf f1 g1 hj h ht ht'
    · rw [hf2, hg2] at h
      exact c.upToFails_sound hf f2 g2 hw.1.1 hj h ht ht'

/-! ### The two readings of a record -/

lemma Record.t_mono {d : Record} (h : d.increasing = true) {i j : ℕ} (hij : i ≤ j)
    (hj : j < d.times.size) : d.t i ≤ d.t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hk := of_decide_eq_true
      (List.all_eq_true.1 h k (List.mem_range.2 (by omega : k < d.times.size - 1)))
    exact (ih (by omega)).trans hk.le

/-- The sample times of a record. -/
def Record.sampleTimes (d : Record) : Set ℝ := {t | ∃ j < d.times.size, t = (d.t j : ℝ)}

/-- By samples: signals that take the recorded values at the sample times fit. -/
lemma Record.fits_samples {d : Record} (h : d.increasing = true) {x : ℝ → ℕ → ℝ}
    (hx : ∀ i j, j < d.times.size → x (d.t j) i = d.v i j) :
    d.bySamples.Fits d.sampleTimes x where
  l_le_r _ _ := le_rfl
  l_mono _ _ hij hj := Record.t_mono h hij hj
  r_mono _ _ hij hj := Record.t_mono h hij hj
  r_le_l _ _ hij hj := Record.t_mono h hij.le hj
  times t := by
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, le_rfl, le_rfl⟩
    · rintro ⟨j, hj, h1, h2⟩
      exact ⟨j, hj, le_antisymm h2 h1⟩
  lo_le i j t hj h1 h2 := by
    obtain rfl : t = (d.t j : ℝ) := le_antisymm h2 h1
    exact le_of_eq (hx i j hj).symm
  le_hi i j t hj h1 h2 := by
    obtain rfl : t = (d.t j : ℝ) := le_antisymm h2 h1
    exact le_of_eq (hx i j hj)

/-- The whole duration of a record. -/
def Record.duration (d : Record) : Set ℝ := Set.Icc (d.t 0 : ℝ) (d.t (d.times.size - 1))

/-- A signal through the samples that changes no faster than its rate limit. -/
structure Record.Admits (d : Record) (rate : Array ℚ) (x : ℝ → ℕ → ℝ) : Prop where
  through : ∀ i j, j < d.times.size → x (d.t j) i = d.v i j
  slow : ∀ i, ∀ s ∈ d.duration, ∀ u ∈ d.duration, |x s i - x u i| ≤ rateOf rate i * |s - u|

lemma Record.cover {d : Record} (hn : 0 < d.times.size) (t : ℝ) (ht : t ∈ d.duration) :
    ∃ j < d.times.size, (d.t (j - 1) : ℝ) ≤ t ∧ t ≤ d.t j := by
  have : ∀ k, t ≤ d.t k → ∃ j ≤ k, (d.t (j - 1) : ℝ) ≤ t ∧ t ≤ d.t j := by
    intro k
    induction k with
    | zero => exact fun h => ⟨0, le_rfl, ht.1, h⟩
    | succ k ih =>
      intro h
      rcases le_or_gt t (d.t k) with h' | h'
      · obtain ⟨j, hj, h1⟩ := ih h'
        exact ⟨j, by omega, h1⟩
      · exact ⟨k + 1, le_rfl, by simpa using h'.le, h⟩
  obtain ⟨j, hj, h⟩ := this _ ht.2
  exact ⟨j, by omega, h⟩

/-- Between samples: signals through the samples within the rate limit fit. -/
lemma Record.fits_between {d : Record} (h : d.increasing = true) (hn : 0 < d.times.size)
    {rate : Array ℚ} {x : ℝ → ℕ → ℝ} (hx : d.Admits rate x) :
    (d.between rate).Fits d.duration x := by
  have hm : (d.between rate).m = d.times.size := rfl
  have mono : ∀ i j, i ≤ j → j < d.times.size → (d.t i : ℝ) ≤ d.t j := fun i j hij hj => by
    exact_mod_cast Record.t_mono h hij hj
  have inside : ∀ j < d.times.size, ∀ t : ℝ, (d.t (j - 1) : ℝ) ≤ t → t ≤ d.t j →
      t ∈ d.duration := fun j hj t h1 h2 =>
    ⟨(mono 0 (j - 1) (Nat.zero_le _) (by omega)).trans h1,
      h2.trans (mono j _ (by omega) (by omega))⟩
  have near : ∀ i j, j < d.times.size → ∀ t : ℝ, (d.t (j - 1) : ℝ) ≤ t → t ≤ d.t j →
      |x t i - d.v i (j - 1)| ≤ rateOf rate i * (t - d.t (j - 1)) ∧
      |x t i - d.v i j| ≤ rateOf rate i * (d.t j - t) := by
    intro i j hj t h1 h2
    have ht := inside j hj t h1 h2
    have hle := mono (j - 1) j (by omega) hj
    have a := hx.slow i t ht _ (inside j hj _ le_rfl hle)
    have b := hx.slow i t ht _ (inside j hj _ hle le_rfl)
    rw [hx.through i (j - 1) (by omega), abs_of_nonneg (sub_nonneg.2 h1)] at a
    rw [hx.through i j hj, abs_sub_comm t, abs_of_nonneg (sub_nonneg.2 h2)] at b
    exact ⟨a, b⟩
  refine ⟨fun j hj => ?_, fun i j hij hj => ?_, fun i j hij hj => ?_, fun i j hij hj => ?_,
    fun t => ?_, fun i j t hj h1 h2 => ?_, fun i j t hj h1 h2 => ?_⟩
  · rw [hm] at hj
    exact Record.t_mono h (Nat.sub_le j 1) hj
  · rw [hm] at hj
    exact Record.t_mono h (Nat.sub_le_sub_right hij 1) (by omega)
  · rw [hm] at hj
    exact Record.t_mono h hij hj
  · rw [hm] at hj
    exact Record.t_mono h (Nat.le_sub_one_of_lt hij) (by omega)
  · constructor
    · exact fun ht => Record.cover hn t ht
    · rintro ⟨j, hj, h1, h2⟩
      exact inside j hj t h1 h2
  · obtain ⟨a, b⟩ := near i j hj t h1 h2
    have := (abs_le.1 a).1
    have := (abs_le.1 b).1
    simp only [Record.between]
    push_cast
    linarith
  · obtain ⟨a, b⟩ := near i j hj t h1 h2
    have := (abs_le.1 a).2
    have := (abs_le.1 b).2
    simp only [Record.between]
    push_cast
    linarith

end Englib.Temporal
