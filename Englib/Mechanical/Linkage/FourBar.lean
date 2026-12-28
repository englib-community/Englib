/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The four-bar linkage: the theorems of Grashof and Freudenstein

A four-bar linkage has a fixed link `AD` of length `d`, a crank `AB` of length `a`, a coupler `BC`
of length `b` and a rocker `CD` of length `c`. Here `A = (0, 0)`, `D = (d, 0)`, and the crank makes
the angle `θ` with the fixed link: `B = (a cos θ, a sin θ)`.

These theorems speak of lengths as real numbers and of all angles at once, by hand calculation. The
certificate kind `linkage` checks one given mechanism, also with several loops and sliders, and also
follows its motion.

## Main definitions

* `FourBar.Closes`: the point `C` closes the loop at the crank angle `θ`.
* `FourBar.Turns`: the loop can be closed at every angle of the crank.
* `FourBar.Flat`: coupler and rocker lie on one line, a dead position for the crank.

## Main results

* `FourBar.exists_closes_iff`: when the loop can be closed at one angle.
* `FourBar.turns_iff`: which cranks turn all around, for any four lengths.
* `FourBar.grashof`: **Grashof's theorem**: some link can turn all around against a neighbour
  exactly when the shortest and the longest link together are at most as long as the other two.
* `FourBar.turns_iff_of_shortest`: the same for a crank that is the shortest link.
* `FourBar.double_crank`, `FourBar.crank_rocker`, `FourBar.double_rocker`: which link turns, by the
  place of the shortest one.
* `FourBar.not_flat_of_lt`, `FourBar.exists_flat_of_eq`: with strict inequality there is no dead
  position; with equality there is one, although the crank reaches every angle.
* `FourBar.exists_motion`: with strict inequality the crank moves the linkage all around on one
  continuous branch.
* `FourBar.freudenstein`: **Freudenstein's equation**, as an equivalence.
* `FourBar.transmission`: the transmission angle from the crank angle.

## Limitations

Lengths only: no thickness of the links, no play, no forces. `Turns` says that every angle can be
reached, not that a crank drives the linkage through a dead position: see `exists_flat_of_eq`.

## Tags

four-bar linkage, Grashof, Freudenstein, crank-rocker, double crank, transmission angle

## Summary

- Contents: the four-bar linkage, with its lengths as real numbers
- Results: **Grashof's theorem** and **Freudenstein's equation**; which link turns, dead positions,
  the transmission angle

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

open Real

namespace Englib

namespace FourBar

variable {a b c d θ : ℝ}

/-- **The loop is closed**: `C = (x, y)` is at the distance `b` from the crank's end `B` and at the
distance `c` from the fixed pivot `D`. -/
def Closes (a b c d θ : ℝ) (C : ℝ × ℝ) : Prop :=
  (C.1 - a * cos θ) ^ 2 + (C.2 - a * sin θ) ^ 2 = b ^ 2 ∧ (C.1 - d) ^ 2 + C.2 ^ 2 = c ^ 2

/-- The square of the diagonal `BD` at the crank angle `θ`. -/
noncomputable def diagonal (a d θ : ℝ) : ℝ := a ^ 2 + d ^ 2 - 2 * a * d * cos θ

/-- **The crank turns all around** against the fixed link: at every angle the loop can be closed.
The arguments are the crank, the coupler, the rocker and the fixed link. -/
def Turns (a b c d : ℝ) : Prop := ∀ θ, ∃ C, Closes a b c d θ C

/-- Coupler and rocker lie on one line: a dead position, where the crank does not decide to which
side `C` goes on. -/
def Flat (a d θ : ℝ) (C : ℝ × ℝ) : Prop :=
  (a * cos θ - C.1) * (0 - C.2) - (a * sin θ - C.2) * (d - C.1) = 0

lemma diagonal_eq (a d θ : ℝ) :
    diagonal a d θ = (a * cos θ - d) ^ 2 + (a * sin θ) ^ 2 := by
  have := sin_sq_add_cos_sq θ
  rw [diagonal]
  linear_combination (-a ^ 2) * this

/-- **The transmission angle** `μ` at `C`, between coupler and rocker: `b c cos μ`, the scalar
product of the two links, is `(b² + c² − BD²) / 2`. It is extreme when `cos θ` is, at 0° and 180°.
-/
theorem transmission {C : ℝ × ℝ} (h : Closes a b c d θ C) :
    (a * cos θ - C.1) * (d - C.1) + (a * sin θ - C.2) * (0 - C.2) =
      (b ^ 2 + c ^ 2 - diagonal a d θ) / 2 := by
  rw [diagonal_eq]
  linear_combination (h.1 + h.2) / 2

/-- The area between coupler and rocker, from the diagonal (Heron). -/
lemma area_sq {C : ℝ × ℝ} (h : Closes a b c d θ C) :
    4 * ((a * cos θ - C.1) * (0 - C.2) - (a * sin θ - C.2) * (d - C.1)) ^ 2 =
      ((b + c) ^ 2 - diagonal a d θ) * (diagonal a d θ - (b - c) ^ 2) := by
  have h1 := transmission h
  obtain ⟨h2, h3⟩ := h
  set u₁ := a * cos θ - C.1 with e1
  set u₂ := a * sin θ - C.2 with e2
  have h2' : u₁ ^ 2 + u₂ ^ 2 = b ^ 2 := by rw [e1, e2, ← h2]; ring
  have h3' : (d - C.1) ^ 2 + (0 - C.2) ^ 2 = c ^ 2 := by rw [← h3]; ring
  have key : (u₁ * (0 - C.2) - u₂ * (d - C.1)) ^ 2 =
      b ^ 2 * c ^ 2 - ((b ^ 2 + c ^ 2 - diagonal a d θ) / 2) ^ 2 := by
    rw [← h1, ← h2', ← h3']; ring
  rw [key]
  ring

/-- **When the loop can be closed**: coupler, rocker and the diagonal `BD` must form a triangle. -/
theorem exists_closes_iff (hb : 0 < b) (hc : 0 < c) :
    (∃ C, Closes a b c d θ C) ↔
      (b - c) ^ 2 ≤ diagonal a d θ ∧ diagonal a d θ ≤ (b + c) ^ 2 := by
  constructor
  · rintro ⟨C, h⟩
    have h1 := area_sq h
    have h2 : 0 ≤ ((b + c) ^ 2 - diagonal a d θ) * (diagonal a d θ - (b - c) ^ 2) := by
      rw [← h1]; positivity
    have h3 : (b - c) ^ 2 < (b + c) ^ 2 := by nlinarith [mul_pos hb hc]
    constructor
    · by_contra hn
      nlinarith [not_le.1 hn]
    · by_contra hn
      nlinarith [not_le.1 hn]
  · rintro ⟨h1, h2⟩
    set e := diagonal a d θ with he
    have hd := diagonal_eq a d θ
    rw [← he] at hd
    rcases (show 0 ≤ e by rw [hd]; positivity).eq_or_lt with h0 | h0
    · -- `B` and `D` are the same point, and the two links have the same length.
      have hbc : b = c := by nlinarith [sq_nonneg (b - c)]
      have e1 : a * cos θ - d = 0 := by nlinarith [sq_nonneg (a * cos θ - d), sq_nonneg (a * sin θ)]
      have e2 : a * sin θ = 0 := by nlinarith [sq_nonneg (a * cos θ - d), sq_nonneg (a * sin θ)]
      refine ⟨(d + c, 0), ?_, ?_⟩
      · simp only [e2, hbc]
        linear_combination (a * cos θ - d - 2 * c) * e1
      · simp
    · set x := (e + c ^ 2 - b ^ 2) / (2 * e) with hx
      have hy : 0 ≤ c ^ 2 / e - x ^ 2 := by
        have : c ^ 2 / e - x ^ 2 = ((b + c) ^ 2 - e) * (e - (b - c) ^ 2) / (4 * e ^ 2) := by
          rw [hx]; field_simp; ring
        rw [this]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      set y := sqrt (c ^ 2 / e - x ^ 2) with hyd
      have hy2 : y ^ 2 = c ^ 2 / e - x ^ 2 := sq_sqrt hy
      have h3 : (x ^ 2 + y ^ 2) * e = c ^ 2 := by rw [hy2]; field_simp; ring
      have h4 : 2 * x * e = e + c ^ 2 - b ^ 2 := by rw [hx]; field_simp
      refine ⟨(d + x * (a * cos θ - d) - y * (a * sin θ),
        x * (a * sin θ) + y * (a * cos θ - d)), ?_, ?_⟩
      · have : ((x - 1) ^ 2 + y ^ 2) * e = b ^ 2 := by linear_combination h3 - h4
        rw [← this, hd]; ring
      · rw [← h3, hd]; ring

/-- **Which cranks turn all around**, for any four lengths: fixed link and crank together must not
be longer than the other two, and must differ at least as much as they do. -/
theorem turns_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Turns a b c d ↔ a + d ≤ b + c ∧ |b - c| ≤ |a - d| := by
  have had := mul_pos ha hd
  constructor
  · intro h
    have h1 := ((exists_closes_iff hb hc).1 (h 0)).1
    have h2 := ((exists_closes_iff hb hc).1 (h π)).2
    rw [diagonal, cos_zero] at h1
    rw [diagonal, cos_pi] at h2
    refine ⟨?_, sq_le_sq.1 (by linarith)⟩
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rintro ⟨h1, h2⟩ θ
    refine (exists_closes_iff hb hc).2 ⟨?_, ?_⟩
    · have h3 := sq_le_sq.2 h2
      rw [diagonal]
      nlinarith [cos_le_one θ]
    · have h3 := pow_le_pow_left₀ (by positivity) h1 2
      rw [diagonal]
      nlinarith [neg_one_le_cos θ]

/-- **Grashof's rule for a crank that is the shortest link**: it turns all around exactly when it
is, together with the longest link, at most as long as the other two. -/
theorem turns_iff_of_shortest (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c) (had : a ≤ d) :
    Turns a b c d ↔ 2 * (a + max (max b c) d) ≤ a + b + c + d := by
  rw [turns_iff ha (ha.trans_le hab) (ha.trans_le hac) (ha.trans_le had), abs_sub_comm a d,
    abs_of_nonneg (sub_nonneg.2 had), abs_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases max_choice (max b c) d with h | h <;> rw [h]
    · rcases max_choice b c with h' | h' <;> rw [h'] <;> linarith
    · linarith
  · intro h
    have h1 : b ≤ max (max b c) d := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : c ≤ max (max b c) d := (le_max_right _ _).trans (le_max_left _ _)
    have h3 : d ≤ max (max b c) d := le_max_right _ _
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A link that turns against its neighbour: one of the two is the shortest link, and Grashof's
inequality holds. -/
lemma grashof_of_turns (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : Turns a b c d) :
    2 * (min (min a b) (min c d) + max (max a b) (max c d)) ≤ a + b + c + d := by
  obtain ⟨h1, h2⟩ := (turns_iff ha hb hc hd).1 h
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  have big : ∀ s, s ≤ a → s ≤ b → s ≤ c → s ≤ d → 2 * (s + a) ≤ a + b + c + d →
      2 * (s + b) ≤ a + b + c + d → 2 * (s + c) ≤ a + b + c + d → 2 * (s + d) ≤ a + b + c + d →
      2 * (s + max (max a b) (max c d)) ≤ a + b + c + d := by
    intro s _ _ _ _ h1 h2 h3 h4
    rcases max_choice (max a b) (max c d) with h | h <;> rw [h]
    · rcases max_choice a b with h' | h' <;> rw [h'] <;> assumption
    · rcases max_choice c d with h' | h' <;> rw [h'] <;> assumption
  have m1 : min (min a b) (min c d) ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min a b) (min c d) ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min a b) (min c d) ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : min (min a b) (min c d) ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  refine big _ m1 m2 m3 m4 ?_ ?_ ?_ ?_ <;>
    rcases abs_cases (a - d) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h3 h4 <;> linarith

/-- **Grashof's theorem.** For four links in a loop, in the order `a`, `b`, `c`, `d`: some link can
turn all around against one of its neighbours **exactly when** the shortest and the longest link
together are at most as long as the other two. (Twice this sum is compared with the sum of all
four.) In the case of equality every angle can be reached, but the linkage has a dead position on
the way: `exists_flat_of_eq`. -/
theorem grashof (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (Turns a b c d ∨ Turns b c d a ∨ Turns c d a b ∨ Turns d a b c) ↔
      2 * (min (min a b) (min c d) + max (max a b) (max c d)) ≤ a + b + c + d := by
  constructor
  · rintro (h | h | h | h)
    · exact grashof_of_turns ha hb hc hd h
    · have := grashof_of_turns hb hc hd ha h
      rw [show min (min b c) (min d a) = min (min a b) (min c d) by ac_rfl,
        show max (max b c) (max d a) = max (max a b) (max c d) by ac_rfl] at this
      linarith
    · have := grashof_of_turns hc hd ha hb h
      rw [show min (min c d) (min a b) = min (min a b) (min c d) by ac_rfl,
        show max (max c d) (max a b) = max (max a b) (max c d) by ac_rfl] at this
      linarith
    · have := grashof_of_turns hd ha hb hc h
      rw [show min (min d a) (min b c) = min (min a b) (min c d) by ac_rfl,
        show max (max d a) (max b c) = max (max a b) (max c d) by ac_rfl] at this
      linarith
  · intro h
    have m1 : a ≤ max (max a b) (max c d) := (le_max_left _ _).trans (le_max_left _ _)
    have m2 : b ≤ max (max a b) (max c d) := (le_max_right _ _).trans (le_max_left _ _)
    have m3 : c ≤ max (max a b) (max c d) := (le_max_left _ _).trans (le_max_right _ _)
    have m4 : d ≤ max (max a b) (max c d) := (le_max_right _ _).trans (le_max_right _ _)
    -- The shortest link turns against the neighbour before it in the list.
    have key : ∀ {x y z w : ℝ}, 0 < x → 0 < y → 0 < z → 0 < w → x ≤ y → x ≤ z → x ≤ w →
        2 * (x + max (max a b) (max c d)) ≤ x + y + z + w → y ≤ max (max a b) (max c d) →
        z ≤ max (max a b) (max c d) → w ≤ max (max a b) (max c d) → Turns x y z w := by
      intro x y z w hx _ _ _ h1 h2 h3 h4 h5 h6 h7
      refine (turns_iff_of_shortest hx h1 h2 h3).2 ?_
      have := max_le (max_le h5 h6) h7
      linarith
    have n1 : min (min a b) (min c d) ≤ a := (min_le_left _ _).trans (min_le_left _ _)
    have n2 : min (min a b) (min c d) ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    have n3 : min (min a b) (min c d) ≤ c := (min_le_right _ _).trans (min_le_left _ _)
    have n4 : min (min a b) (min c d) ≤ d := (min_le_right _ _).trans (min_le_right _ _)
    rcases min_choice (min a b) (min c d) with e | e <;> rw [e] at h n1 n2 n3 n4
    · rcases min_choice a b with e' | e' <;> rw [e'] at h n1 n2 n3 n4
      · exact Or.inl (key ha hb hc hd n2 n3 n4 h m2 m3 m4)
      · exact Or.inr (Or.inl (key hb hc hd ha n3 n4 n1 (by linarith) m3 m4 m1))
    · rcases min_choice c d with e' | e' <;> rw [e'] at h n1 n2 n3 n4
      · exact Or.inr (Or.inr (Or.inl (key hc hd ha hb n4 n1 n2 (by linarith) m4 m1 m2)))
      · exact Or.inr (Or.inr (Or.inr (key hd ha hb hc n1 n2 n3 (by linarith) m1 m2 m3)))

/-! ### Which link turns -/

/-- **Double crank**: with Grashof's inequality and the shortest link fixed, both the crank and the
rocker turn all around. -/
theorem double_crank (hd : 0 < d) (hda : d ≤ a) (hdb : d ≤ b) (hdc : d ≤ c)
    (h : 2 * (d + max (max a b) c) ≤ a + b + c + d) : Turns a b c d ∧ Turns c b a d := by
  have h1 : a ≤ max (max a b) c := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : b ≤ max (max a b) c := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : c ≤ max (max a b) c := le_max_right _ _
  have ha := hd.trans_le hda
  have hb := hd.trans_le hdb
  have hc := hd.trans_le hdc
  refine ⟨(turns_iff ha hb hc hd).2 ⟨by linarith, ?_⟩, (turns_iff hc hb ha hd).2 ⟨by linarith, ?_⟩⟩
  · rw [abs_of_nonneg (sub_nonneg.2 hda), abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.2 hdc), abs_le]; exact ⟨by linarith, by linarith⟩

/-- **Crank-rocker**: with Grashof's inequality and the crank as the only shortest link, the crank
turns all around and the rocker does not. -/
theorem crank_rocker (ha : 0 < a) (hab : a < b) (hac : a < c) (had : a < d)
    (h : 2 * (a + max (max b c) d) ≤ a + b + c + d) : Turns a b c d ∧ ¬ Turns c b a d := by
  refine ⟨(turns_iff_of_shortest ha hab.le hac.le had.le).2 h, fun h' => ?_⟩
  obtain ⟨h1, h2⟩ := (turns_iff (ha.trans hac) (ha.trans hab) ha (ha.trans had)).1 h'
  rw [abs_of_pos (sub_pos.2 hab)] at h2
  rcases abs_cases (c - d) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h2 <;> linarith

/-- **Double rocker**: with the coupler as the only shortest link, neither crank nor rocker turns
all around. (With Grashof's inequality the coupler does, against both of them: `grashof`.) -/
theorem double_rocker (hb : 0 < b) (hba : b < a) (hbc : b < c) (hbd : b < d) :
    ¬ Turns a b c d ∧ ¬ Turns c b a d := by
  constructor <;> intro h
  · obtain ⟨h1, h2⟩ := (turns_iff (hb.trans hba) hb (hb.trans hbc) (hb.trans hbd)).1 h
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hbc)] at h2
    rcases abs_cases (a - d) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h2 <;> linarith
  · obtain ⟨h1, h2⟩ := (turns_iff (hb.trans hbc) hb (hb.trans hba) (hb.trans hbd)).1 h
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hba)] at h2
    rcases abs_cases (c - d) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h2 <;> linarith

/-! ### Dead positions -/

/-- Coupler and rocker lie on one line exactly when the diagonal is their sum or difference. -/
lemma flat_iff {C : ℝ × ℝ} (h : Closes a b c d θ C) :
    Flat a d θ C ↔ diagonal a d θ = (b + c) ^ 2 ∨ diagonal a d θ = (b - c) ^ 2 := by
  have h1 := area_sq h
  rw [Flat]
  constructor
  · intro h2
    rw [h2] at h1
    have h3 : ((b + c) ^ 2 - diagonal a d θ) * (diagonal a d θ - (b - c) ^ 2) = 0 := by
      rw [← h1]; ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h2 | h2) <;> rw [h2] at h1 <;>
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- **With strict inequality there is no dead position**: at no angle of the crank do coupler and
rocker lie on one line. -/
theorem not_flat_of_lt (ha : 0 < a) (hd : 0 < d) (h1 : a + d < b + c)
    (h2 : |b - c| < |a - d|) {C : ℝ × ℝ} (h : Closes a b c d θ C) : ¬ Flat a d θ C := by
  rw [flat_iff h, diagonal]
  have had := mul_pos ha hd
  have h3 := sq_lt_sq.2 h2
  have h4 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  rintro (e | e)
  · nlinarith [neg_one_le_cos θ]
  · nlinarith [cos_le_one θ]

/-- **With equality there is a dead position**: the crank reaches every angle, but at 0° or at 180°
the four pivots lie on one line, and the linkage may go on to its other branch. -/
theorem exists_flat_of_eq (ht : Turns a b c d) (h : a + d = b + c ∨ |b - c| = |a - d|) :
    ∃ θ C, Closes a b c d θ C ∧ Flat a d θ C := by
  rcases h with h | h
  · obtain ⟨C, hC⟩ := ht π
    refine ⟨π, C, hC, (flat_iff hC).2 (Or.inl ?_)⟩
    rw [diagonal, cos_pi, ← h]; ring
  · obtain ⟨C, hC⟩ := ht 0
    refine ⟨0, C, hC, (flat_iff hC).2 (Or.inr ?_)⟩
    have h1 : (b - c) ^ 2 = (a - d) ^ 2 := by rw [← sq_abs, h, sq_abs]
    rw [diagonal, cos_zero, h1]; ring

/-- **One continuous motion**: with strict inequality, the crank moves the linkage through all
angles on one continuous branch, which repeats after each turn. -/
theorem exists_motion (ha : 0 < a) (hd : 0 < d) (h1 : a + d < b + c)
    (h2 : |b - c| < |a - d|) : ∃ C : ℝ → ℝ × ℝ, Continuous C ∧ (∀ θ, C (θ + 2 * π) = C θ) ∧
      ∀ θ, Closes a b c d θ (C θ) ∧ ¬ Flat a d θ (C θ) := by
  have had := mul_pos ha hd
  have h3 := sq_lt_sq.2 h2
  have h4 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have hlo : ∀ θ, (b - c) ^ 2 < diagonal a d θ := fun θ => by
    rw [diagonal]; nlinarith [cos_le_one θ]
  have hhi : ∀ θ, diagonal a d θ < (b + c) ^ 2 := fun θ => by
    rw [diagonal]; nlinarith [neg_one_le_cos θ]
  have he : ∀ θ, 0 < diagonal a d θ := fun θ => (sq_nonneg _).trans_lt (hlo θ)
  have hec : Continuous (diagonal a d) := by unfold diagonal; fun_prop
  let x : ℝ → ℝ := fun θ => (diagonal a d θ + c ^ 2 - b ^ 2) / (2 * diagonal a d θ)
  let y : ℝ → ℝ := fun θ => sqrt (c ^ 2 / diagonal a d θ - x θ ^ 2)
  have hx : Continuous x := ((hec.add continuous_const).sub continuous_const).div
    (continuous_const.mul hec) fun θ => (mul_pos two_pos (he θ)).ne'
  have hy : Continuous y :=
    ((continuous_const.div hec fun θ => (he θ).ne').sub (hx.pow 2)).sqrt
  refine ⟨fun θ => (d + x θ * (a * cos θ - d) - y θ * (a * sin θ),
    x θ * (a * sin θ) + y θ * (a * cos θ - d)), by fun_prop, fun θ => ?_, fun θ => ?_⟩
  · simp only [x, y, diagonal, cos_add_two_pi, sin_add_two_pi]
  · have hcl : Closes a b c d θ (d + x θ * (a * cos θ - d) - y θ * (a * sin θ),
        x θ * (a * sin θ) + y θ * (a * cos θ - d)) := by
      have h0 := he θ
      have hD := diagonal_eq a d θ
      have hxe : x θ = (diagonal a d θ + c ^ 2 - b ^ 2) / (2 * diagonal a d θ) := rfl
      have hy0 : 0 ≤ c ^ 2 / diagonal a d θ - x θ ^ 2 := by
        have : c ^ 2 / diagonal a d θ - x θ ^ 2 = ((b + c) ^ 2 - diagonal a d θ) *
            (diagonal a d θ - (b - c) ^ 2) / (4 * diagonal a d θ ^ 2) := by
          rw [hxe]; field_simp; ring
        rw [this]
        exact div_nonneg (mul_nonneg (by linarith [hhi θ]) (by linarith [hlo θ])) (by positivity)
      have hy2 : y θ ^ 2 = c ^ 2 / diagonal a d θ - x θ ^ 2 := sq_sqrt hy0
      have k3 : (x θ ^ 2 + y θ ^ 2) * diagonal a d θ = c ^ 2 := by rw [hy2]; field_simp; ring
      have k4 : 2 * x θ * diagonal a d θ = diagonal a d θ + c ^ 2 - b ^ 2 := by
        rw [hxe]; field_simp
      constructor
      · have : ((x θ - 1) ^ 2 + y θ ^ 2) * diagonal a d θ = b ^ 2 := by linear_combination k3 - k4
        rw [← this, hD]; ring
      · rw [← k3, hD]; ring
    exact ⟨hcl, not_flat_of_lt ha hd h1 h2 hcl⟩

/-! ### Freudenstein's equation -/

/-- **Freudenstein's equation.** Let the crank make the angle `θ` and the rocker the angle `ψ` with
the direction `AD` of the fixed link. Then the coupler has the length `b` **exactly when**

`K₁ cos ψ − K₂ cos θ + K₃ = cos (θ − ψ)`, with `K₁ = d / a`, `K₂ = d / c` and
`K₃ = (a² − b² + c² + d²) / (2 a c)`.

Both directions need a crank and a rocker of a length other than 0. The equation fixes `b` only up
to its sign, and does not say on which branch the linkage is. -/
theorem freudenstein (ha : a ≠ 0) (hc : c ≠ 0) (ψ : ℝ) :
    (d + c * cos ψ - a * cos θ) ^ 2 + (c * sin ψ - a * sin θ) ^ 2 = b ^ 2 ↔
      d / a * cos ψ - d / c * cos θ + (a ^ 2 - b ^ 2 + c ^ 2 + d ^ 2) / (2 * a * c) =
        cos (θ - ψ) := by
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq ψ
  have key : d / a * cos ψ - d / c * cos θ + (a ^ 2 - b ^ 2 + c ^ 2 + d ^ 2) / (2 * a * c) -
      cos (θ - ψ) = ((d + c * cos ψ - a * cos θ) ^ 2 + (c * sin ψ - a * sin θ) ^ 2 - b ^ 2) /
        (2 * a * c) := by
    rw [cos_sub]
    field_simp
    linear_combination (-(a ^ 2)) * h1 - c ^ 2 * h2
  constructor
  · intro h
    rw [h, sub_self, zero_div] at key
    linarith
  · intro h
    rw [h, sub_self] at key
    have := (div_eq_zero_iff.1 key.symm).resolve_right (by positivity)
    linarith

/-- **Every closed position has a rocker angle that solves Freudenstein's equation**, and every
solution gives a closed position. -/
theorem closes_iff_freudenstein (ha : 0 < a) (hc : 0 < c) (C : ℝ × ℝ) :
    Closes a b c d θ C ↔ ∃ ψ, C = (d + c * cos ψ, c * sin ψ) ∧
      d / a * cos ψ - d / c * cos θ + (a ^ 2 - b ^ 2 + c ^ 2 + d ^ 2) / (2 * a * c) =
        cos (θ - ψ) := by
  constructor
  · rintro ⟨h1, h2⟩
    -- The direction of the rocker.
    let z : ℂ := ⟨C.1 - d, C.2⟩
    have hz : ‖z‖ = c := by
      rw [Complex.norm_def, Complex.normSq_mk]
      rw [show (C.1 - d) * (C.1 - d) + C.2 * C.2 = c ^ 2 by rw [← h2]; ring]
      exact sqrt_sq hc.le
    have e1 : c * cos z.arg = C.1 - d := by rw [← hz]; exact Complex.norm_mul_cos_arg z
    have e2 : c * sin z.arg = C.2 := by rw [← hz]; exact Complex.norm_mul_sin_arg z
    refine ⟨z.arg, Prod.ext (by simp only; linarith) (by simp only; linarith), ?_⟩
    rw [← freudenstein ha.ne' hc.ne', ← h1, e1, e2]
    ring
  · rintro ⟨ψ, rfl, h⟩
    refine ⟨(freudenstein ha.ne' hc.ne' ψ).2 h, ?_⟩
    have := sin_sq_add_cos_sq ψ
    simp only
    linear_combination c ^ 2 * this

end FourBar

end Englib
