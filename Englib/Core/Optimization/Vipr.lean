/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Optimization.Vipr.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Tauto

/-!
# Proofs of mixed-integer linear programs

A solver of mixed-integer programs can write down why its answer is right: which constraints it
combined, with which multipliers, where it rounded, and how it split on whole numbers. VIPR is a
format for such proofs (K. Cheung, A. Gleixner and D. Steffy, *Verifying integer programming
results*, IPCO 2017). `Vipr.Problem.check` verifies them, and `Problem.sound` says what an
accepted proof means: no point satisfies the constraints, or the optimum lies within the claimed
bounds, over real points that are whole in the integer variables.

What it does not cover: that the program is the model of anything; the two incomplete forms of
version 1.1 of the format.

## Field

490304 (Optimisation).

## Summary

- Contents: proofs of mixed-integer linear programs in the VIPR format
- Results: **an accepted proof shows that no point is feasible, or that the optimum lies within
  the claimed bounds**
-/

@[expose] public section

namespace Englib.Vipr

/-- The value of a linear form at a real point. -/
noncomputable def eval (x : ℕ → ℝ) (t : Terms) : ℝ := (t.map fun p => (p.2 : ℝ) * x p.1).sum

/-- The point satisfies the constraint. -/
def Row.Sat (x : ℕ → ℝ) (c : Row) : Prop :=
  if c.sense < 0 then eval x c.terms ≤ c.rhs
  else if c.sense = 0 then eval x c.terms = c.rhs
  else (c.rhs : ℝ) ≤ eval x c.terms

variable (x : ℕ → ℝ)

@[simp] lemma eval_nil : eval x [] = 0 := rfl

@[simp] lemma eval_cons (p : ℕ × ℚ) (t : Terms) :
    eval x (p :: t) = p.2 * x p.1 + eval x t := by simp [eval]

lemma eval_append (a b : Terms) : eval x (a ++ b) = eval x a + eval x b := by
  simp [eval]

lemma eval_scale (l : ℚ) (t : Terms) :
    eval x (t.map fun p => (p.1, l * p.2)) = l * eval x t := by
  induction t with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, eval_cons, ih]
    push_cast
    ring

lemma eval_collapse (t : Terms) : eval x (collapse t) = eval x t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨i, a⟩ := p
    rw [eval_cons, ← ih, collapse]
    split
    case h_1 j b r h =>
      rw [h]
      split
      case isTrue hij =>
        subst hij
        split
        case isTrue hab =>
          have : (a : ℝ) + b = 0 := by exact_mod_cast hab
          rw [eval_cons]
          linear_combination (-x i) * this
        case isFalse =>
          simp only [eval_cons]
          push_cast
          ring
      case isFalse =>
        split
        case isTrue ha => simp [ha]
        case isFalse => simp only [eval_cons]
    case h_2 h =>
      rw [h]
      split
      case isTrue ha => simp [ha]
      case isFalse => simp

lemma eval_norm (t : Terms) : eval x (norm t) = eval x t := by
  rw [norm, eval_collapse]
  exact ((List.mergeSort_perm t _).map _).sum_eq

variable {x}

lemma Row.absurd_sound {d : Row} (h : d.absurd = true) : ¬ d.Sat x := by
  simp only [Row.absurd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨ht, h⟩ := h
  intro hs
  simp only [Row.Sat, ht, eval_nil] at hs
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : (d.rhs : ℝ) < 0 := by exact_mod_cast h2
    split at hs
    · linarith
    split at hs
    · linarith
    · omega
  · have : (0 : ℝ) < d.rhs := by exact_mod_cast h2
    split at hs
    · omega
    split at hs
    · linarith
    · linarith

lemma Row.dominates_sound {d c : Row} (h : d.dominates c = true) (hd : d.Sat x) : c.Sat x := by
  simp only [Row.dominates, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨ht, h⟩
  · exact (Row.absurd_sound h hd).elim
  unfold Row.Sat at hd ⊢
  rw [ht] at hd
  rcases h with (⟨⟨hc, hs⟩, hr⟩ | ⟨⟨hc, hs⟩, hr⟩) | ⟨⟨hc, hs⟩, hr⟩
  · have : (c.rhs : ℝ) ≤ d.rhs := by exact_mod_cast hr
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ite_eq_right (by omega)] at hd
    split at hd <;> linarith
  · have : (d.rhs : ℝ) ≤ c.rhs := by exact_mod_cast hr
    rw [ite_eq_left hc]
    split at hd
    · linarith
    rw [ite_eq_left (by omega)] at hd
    linarith
  · rw [ite_eq_right (by omega), ite_eq_left hc]
    rw [ite_eq_right (by omega), ite_eq_left hs] at hd
    rw [hd, hr]

/-! ### Soundness of the steps -/

/-- The point takes whole values on the integer variables. -/
def Whole (isInt : ℕ → Bool) (x : ℕ → ℝ) : Prop := ∀ i, isInt i = true → ∃ z : ℤ, x i = z

lemma eval_whole {isInt : ℕ → Bool} (hx : Whole isInt x) {t : Terms}
    (h : integral isInt t = true) : ∃ z : ℤ, eval x t = z := by
  induction t with
  | nil => exact ⟨0, by simp⟩
  | cons p t ih =>
    simp only [integral, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hd, hi⟩, ht⟩ := h
    obtain ⟨z, hz⟩ := ih (by simpa [integral] using ht)
    obtain ⟨w, hw⟩ := hx _ hi
    refine ⟨p.2.num * w + z, ?_⟩
    have hp : (p.2 : ℝ) = p.2.num := by exact_mod_cast (Rat.intCast_num_of_den_eq_one hd).symm
    rw [eval_cons, hz, hw, hp]
    push_cast
    ring

lemma mem_union {a : ℕ} : ∀ {l m : List ℕ}, a ∈ union l m ↔ a ∈ l ∨ a ∈ m
  | [], m => by simp [union]
  | b :: l, m => by
    rw [union]
    split
    case isTrue h =>
      rw [mem_union]
      have : b ∈ m := by simpa using h
      constructor
      · rintro (h' | h')
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr h'
      · rintro (h' | h')
        · rcases List.mem_cons.1 h' with rfl | h'
          · exact Or.inr this
          · exact Or.inl h'
        · exact Or.inr h'
    case isFalse =>
      simp only [List.mem_cons, mem_union (l := l)]
      tauto

/-! ### Soundness of the steps -/

/-- The assumptions are satisfied at `x`. -/
def Assumed (done : Array Done) (x : ℕ → ℝ) (asm : List ℕ) : Prop :=
  ∀ a ∈ asm, ∀ e, done[a]? = some e → e.row.Sat x

/-- What has been shown: every constraint holds at the points of `G` that satisfy the
assumptions it rests on. -/
def Shown (G : Set (ℕ → ℝ)) (done : Array Done) : Prop :=
  ∀ (k : ℕ) (d : Done), done[k]? = some d →
    (∀ a ∈ d.asm, a < done.size) ∧ ∀ x ∈ G, Assumed done x d.asm → d.row.Sat x

/-- The combination of constraints that hold satisfies the inequality of its direction. -/
lemma gather_sound {G : Set (ℕ → ℝ)} {done : Array Done} (h : Shown G done) :
    ∀ {parts : List (ℕ × ℚ)} {s : Sum}, gather done parts = .ok s →
      (∀ a ∈ s.asm, a < done.size) ∧ ∀ x ∈ G, Assumed done x s.asm →
        (s.down = false → (s.rhs : ℝ) ≤ eval x s.terms) ∧
        (s.up = false → eval x s.terms ≤ s.rhs) := by
  intro parts
  induction parts with
  | nil =>
    intro s hs
    obtain rfl : s = ⟨[], 0, [], false, false⟩ := by simpa [gather] using hs.symm
    exact ⟨by simp, fun x _ _ => by simp⟩
  | cons p parts ih =>
    intro s hs
    obtain ⟨i, l⟩ := p
    cases hd : done[i]? with
    | none => simp [gather, hd] at hs
    | some d =>
    cases hs' : gather done parts with
    | error e => simp [gather, hd, hs'] at hs
    | ok s' =>
      simp only [gather, hd, hs'] at hs
      obtain ⟨ib, is⟩ := ih hs'
      obtain ⟨db, ds⟩ := h i d hd
      cases Except.ok.inj hs
      refine ⟨fun a ha => ?_, fun x hx hasm => ?_⟩
      · rcases mem_union.1 ha with ha | ha
        exacts [db a ha, ib a ha]
      have hd' := ds x hx fun a ha => hasm a (mem_union.2 (Or.inl ha))
      obtain ⟨g, le⟩ := is x hx fun a ha => hasm a (mem_union.2 (Or.inr ha))
      -- the new term satisfies the same inequality as the sum
      have term : (0 ≤ l * d.row.sense → (l : ℝ) * d.row.rhs ≤ l * eval x d.row.terms) ∧
          (l * d.row.sense ≤ 0 → (l : ℝ) * eval x d.row.terms ≤ l * d.row.rhs) := by
        unfold Row.Sat at hd'
        split at hd'
        case isTrue hneg =>
          constructor <;> intro hl
          · have : l ≤ 0 := by
              have : (d.row.sense : ℚ) < 0 := by exact_mod_cast hneg
              by_contra hc
              exact absurd hl (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 hc) this))
            exact mul_le_mul_of_nonpos_left hd' (by exact_mod_cast this)
          · have : 0 ≤ l := by
              have : (d.row.sense : ℚ) < 0 := by exact_mod_cast hneg
              by_contra hc
              exact absurd hl (not_le.2 (mul_pos_of_neg_of_neg (not_le.1 hc) this))
            exact mul_le_mul_of_nonneg_left hd' (by exact_mod_cast this)
        case isFalse hneg =>
          split at hd'
          case isTrue => simp [hd']
          case isFalse hz =>
            have hpos : (0 : ℚ) < d.row.sense := by exact_mod_cast (show 0 < d.row.sense by omega)
            constructor <;> intro hl
            · have : 0 ≤ l := by
                by_contra hc
                exact absurd hl (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hc) hpos))
              exact mul_le_mul_of_nonneg_left hd' (by exact_mod_cast this)
            · have : l ≤ 0 := by
                by_contra hc
                exact absurd hl (not_le.2 (mul_pos (not_le.1 hc) hpos))
              exact mul_le_mul_of_nonpos_left hd' (by exact_mod_cast this)
      constructor <;> intro hflag <;>
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hflag <;>
        rw [eval_append, eval_scale] <;> push_cast
      · linarith [g hflag.1, term.1 hflag.2]
      · linarith [le hflag.1, term.2 hflag.2]

lemma combine_sound {G : Set (ℕ → ℝ)} {done : Array Done} (h : Shown G done)
    {parts : List (ℕ × ℚ)} {c : Done} (hc : combine done parts = .ok c) :
    (∀ a ∈ c.asm, a < done.size) ∧ ∀ x ∈ G, Assumed done x c.asm → c.row.Sat x := by
  unfold combine at hc
  split at hc
  case h_1 => exact absurd hc (by simp)
  case h_2 s hs =>
    split at hc
    case isTrue => exact absurd hc (by simp)
    case isFalse hud =>
      cases Except.ok.inj hc
      obtain ⟨hb, hsat⟩ := gather_sound h hs
      refine ⟨hb, fun x hx hasm => ?_⟩
      obtain ⟨g, le⟩ := hsat x hx hasm
      unfold Row.Sat
      simp only [eval_norm]
      cases hup : s.up <;> cases hdown : s.down
      · simp only [Bool.false_eq_true, ↓reduceIte, lt_irrefl]
        exact le_antisymm (le hup) (g hdown)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left (show (-1 : ℤ) < 0 by omega)]
        exact le hup
      · simp only [↓reduceIte]
        rw [ite_eq_right (show ¬ (1 : ℤ) < 0 by omega), ite_eq_right (show ¬ (1 : ℤ) = 0 by omega)]
        exact g hdown
      · simp [hup, hdown] at hud

lemma round_sound {isInt : ℕ → Bool} {d r : Row} (hr : round isInt d = .ok r)
    (hx : Whole isInt x) (hd : d.Sat x) : r.Sat x := by
  unfold round at hr
  split at hr
  case isTrue => exact absurd hr (by simp)
  case isFalse hint =>
    obtain ⟨z, hz⟩ := eval_whole hx (t := d.terms) (by simpa using hint)
    split at hr
    case isTrue hpos =>
      cases Except.ok.inj hr
      unfold Row.Sat at hd ⊢
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hd ⊢
      rw [hz] at hd ⊢
      have : d.rhs ≤ (z : ℚ) := by exact_mod_cast hd
      have : d.rhs.ceil ≤ z := Rat.ceil_le_iff.2 this
      exact_mod_cast this
    case isFalse =>
      split at hr
      case isTrue hneg =>
        cases Except.ok.inj hr
        unfold Row.Sat at hd ⊢
        dsimp only
        rw [ite_eq_left hneg] at hd ⊢
        rw [hz] at hd ⊢
        have : (z : ℚ) ≤ d.rhs := by exact_mod_cast hd
        have : z ≤ d.rhs.floor := Rat.le_floor_iff.2 this
        exact_mod_cast this
      case isFalse => exact absurd hr (by simp)

/-- At a whole point, one of the two sides of a branch holds. -/
lemma splits_sound {isInt : ℕ → Bool} {a b : Row} (h : splits isInt a b = true)
    (hx : Whole isInt x) : a.Sat x ∨ b.Sat x := by
  simp only [splits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hint⟩, h⟩ := h
  obtain ⟨z, hz⟩ := eval_whole hx hint
  unfold Row.Sat
  rw [← ht, hz]
  rcases h with ⟨⟨⟨ha, hb⟩, hd⟩, hr⟩ | ⟨⟨⟨hb, ha⟩, hd⟩, hr⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, a.rhs = m := ⟨_, (Rat.intCast_num_of_den_eq_one hd).symm⟩
    rw [ite_eq_left ha, ite_eq_right (show ¬ b.sense < 0 by omega),
      ite_eq_right (show ¬ b.sense = 0 by omega),
      hr, hm]
    rcases le_or_gt z m with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast (show m + 1 ≤ z by omega))
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, b.rhs = m := ⟨_, (Rat.intCast_num_of_den_eq_one hd).symm⟩
    rw [ite_eq_left hb, ite_eq_right (show ¬ a.sense < 0 by omega),
      ite_eq_right (show ¬ a.sense = 0 by omega),
      hr, hm]
    rcases le_or_gt z m with h | h
    · exact Or.inr (by exact_mod_cast h)
    · exact Or.inl (by exact_mod_cast (show m + 1 ≤ z by omega))

lemma step_sound {isInt : ℕ → Bool} {cut : Option Row} {G : Set (ℕ → ℝ)} {done : Array Done}
    (hG : ∀ x ∈ G, Whole isInt x) (hcut : ∀ c, cut = some c → ∀ x ∈ G, c.Sat x)
    (h : Shown G done) {d : Deriv} {c : Done} (hs : step isInt cut done d = .ok c) :
    Shown G (done.push c) := by
  -- it is enough to show the new constraint
  suffices new : (∀ a ∈ c.asm, a < done.size + 1) ∧
      ∀ x ∈ G, Assumed (done.push c) x c.asm → c.row.Sat x by
    intro k e he
    rw [Array.getElem?_push] at he
    split at he
    case isTrue =>
      cases Option.some.inj he
      exact ⟨by simpa using new.1, new.2⟩
    case isFalse =>
      obtain ⟨hb, hsat⟩ := h k e he
      refine ⟨fun a ha => by rw [Array.size_push]; exact Nat.lt_succ_of_lt (hb a ha),
        fun x hx hasm => hsat x hx fun a ha e' he' => hasm a ha e' ?_⟩
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (hb a ha))]
      exact he'
  have back : ∀ x asm, (∀ a ∈ asm, a < done.size) → Assumed (done.push c) x asm →
      Assumed done x asm := fun x asm hb hasm a ha e he => hasm a ha e (by
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (hb a ha))]
    exact he)
  have old : ∀ asm : List ℕ, (∀ a ∈ asm, a < done.size) → ∀ a ∈ asm, a < done.size + 1 :=
    fun _ hb a ha => Nat.lt_succ_of_lt (hb a ha)
  unfold step at hs
  split at hs
  case h_1 =>
    cases Except.ok.inj hs
    refine ⟨by simp, fun x _ hasm => hasm done.size (by simp) ⟨d.row, [done.size]⟩ ?_⟩
    rw [Array.getElem?_push, ite_eq_left rfl]
  case h_2 parts _ =>
    split at hs
    case h_1 => exact absurd hs (by simp)
    case h_2 s hc =>
      split at hs
      case isFalse => exact absurd hs (by simp)
      case isTrue hdom =>
        cases Except.ok.inj hs
        obtain ⟨hb, hsat⟩ := combine_sound h hc
        exact ⟨old _ hb, fun x hx hasm =>
          Row.dominates_sound hdom (hsat x hx (back x _ hb hasm))⟩
  case h_3 parts _ =>
    split at hs
    case h_1 => exact absurd hs (by simp)
    case h_2 s hc =>
      split at hs
      case h_1 => exact absurd hs (by simp)
      case h_2 r hr =>
        split at hs
        case isFalse => exact absurd hs (by simp)
        case isTrue hdom =>
          cases Except.ok.inj hs
          obtain ⟨hb, hsat⟩ := combine_sound h hc
          exact ⟨old _ hb, fun x hx hasm => Row.dominates_sound hdom
            (round_sound hr (hG x hx) (hsat x hx (back x _ hb hasm)))⟩
  case h_4 i₁ l₁ i₂ l₂ _ =>
    split at hs
    case h_2 => exact absurd hs (by simp)
    case h_1 a b p q ha hb hp hq =>
      split at hs
      case isTrue => exact absurd hs (by simp)
      case isFalse hdom =>
        split at hs
        case isTrue => exact absurd hs (by simp)
        case isFalse hsp =>
          cases Except.ok.inj hs
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hdom hsp
          obtain ⟨ab, asat⟩ := h _ _ ha
          obtain ⟨bb, bsat⟩ := h _ _ hb
          have bound : ∀ n ∈ union (a.asm.filter (· ≠ l₁)) (b.asm.filter (· ≠ l₂)),
              n < done.size := fun n hn => by
            rcases mem_union.1 hn with hn | hn
            exacts [ab n (List.mem_filter.1 hn).1, bb n (List.mem_filter.1 hn).1]
          refine ⟨old _ bound, fun x hx hasm => ?_⟩
          have hasm' := back x _ bound hasm
          -- whichever side of the branch holds at `x`, that branch gives the constraint
          have side : ∀ (e : Done) (k : ℕ) (w : Done), done[k]? = some w → w.row.Sat x →
              (∀ n ∈ e.asm.filter (· ≠ k),
                n ∈ union (a.asm.filter (· ≠ l₁)) (b.asm.filter (· ≠ l₂))) →
              Assumed done x e.asm := fun e k w hk hw hsub n hn f hf => by
            by_cases hnk : n = k
            · subst hnk
              rw [hk] at hf
              cases Option.some.inj hf
              exact hw
            · exact hasm' n (hsub n (List.mem_filter.2 ⟨hn, by simpa using hnk⟩)) f hf
          rcases splits_sound hsp (hG x hx) with hw | hw
          · exact Row.dominates_sound hdom.1
              (asat x hx (side a l₁ p hp hw fun n hn => mem_union.2 (Or.inl hn)))
          · exact Row.dominates_sound hdom.2
              (bsat x hx (side b l₂ q hq hw fun n hn => mem_union.2 (Or.inr hn)))
  case h_5 =>
    split at hs
    case h_1 => exact absurd hs (by simp)
    case h_2 k =>
      split at hs
      case isFalse => exact absurd hs (by simp)
      case isTrue hdom =>
        cases Except.ok.inj hs
        exact ⟨by simp, fun x hx _ => Row.dominates_sound hdom (hcut k rfl x hx)⟩

lemma run_sound {isInt : ℕ → Bool} {cut : Option Row} {G : Set (ℕ → ℝ)}
    (hG : ∀ x ∈ G, Whole isInt x) (hcut : ∀ c, cut = some c → ∀ x ∈ G, c.Sat x) :
    ∀ {derivs : List Deriv} {done out : Array Done}, Shown G done →
      run isInt cut derivs done = .ok out → Shown G out := by
  intro derivs
  induction derivs with
  | nil =>
    intro done out h hr
    cases hr
    exact h
  | cons d rest ih =>
    intro done out h hr
    rw [run] at hr
    split at hr
    case h_1 c hc => exact ih (step_sound hG hcut h hc) hr
    case h_2 => exact absurd hr (by simp [throw, throwThe, MonadExceptOf.throw])

/-! ### The whole proof -/

/-- The point satisfies the constraints and is whole in the integer variables. -/
def Problem.Feasible (P : Problem) (x : ℕ → ℝ) : Prop :=
  (∀ c ∈ P.cons, c.Sat x) ∧ Whole P.isInt x

/-- A given point as a real point (zero beyond its last coordinate). -/
def point (pt : Array ℚ) (i : ℕ) : ℝ := (pt.getD i 0 : ℚ)

lemma eval_point (pt : Array ℚ) (t : Terms) : eval (point pt) t = (value pt t : ℚ) := by
  induction t with
  | nil => simp [value]
  | cons p t ih =>
    rw [eval_cons, ih]
    simp [value, point]

lemma feasible_point {P : Problem} {pt : Array ℚ} (h : P.feasibleAt pt = true) :
    P.Feasible (point pt) := by
  simp only [Problem.feasibleAt, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun c hc => ?_, fun i hi => ?_⟩
  · have hs := h.1 c hc
    unfold satAt at hs
    unfold Row.Sat
    rw [eval_point]
    split at hs
    case isTrue hneg =>
      rw [ite_eq_left hneg]
      exact_mod_cast of_decide_eq_true hs
    case isFalse hneg =>
      rw [ite_eq_right hneg]
      split at hs
      case isTrue hz =>
        rw [ite_eq_left hz]
        exact_mod_cast of_decide_eq_true hs
      case isFalse hz =>
        rw [ite_eq_right hz]
        exact_mod_cast of_decide_eq_true hs
  · unfold point
    rcases Nat.lt_or_ge i pt.size with hlt | hge
    · have := h.2 i (List.mem_range.2 hlt)
      rw [hi] at this
      have hd : (pt.getD i 0).den = 1 := by simpa using this
      exact ⟨(pt.getD i 0).num, by exact_mod_cast (Rat.intCast_num_of_den_eq_one hd).symm⟩
    · exact ⟨0, by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge]⟩

lemma best_attained {P : Problem} : ∀ {sols : List (Array ℚ)} {w : ℚ},
    P.best sols = some w → ∃ pt ∈ sols, value pt P.obj = w
  | [], w, h => by simp [Problem.best] at h
  | pt :: rest, w, h => by
    rw [Problem.best] at h
    cases hb : P.best rest with
    | none =>
      simp only [hb, Option.some.injEq] at h
      exact ⟨pt, List.mem_cons_self, h⟩
    | some v =>
      simp only [hb, Option.some.injEq] at h
      obtain ⟨q, hq, hv⟩ := best_attained hb
      have : w = value pt P.obj ∨ w = v := by
        subst h
        split
        · rcases min_choice (value pt P.obj) v with h | h <;> simp [h]
        · rcases max_choice (value pt P.obj) v with h | h <;> simp [h]
      rcases this with h' | h'
      · exact ⟨pt, List.mem_cons_self, h'.symm⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, by rw [hv, h']⟩

/-- What an accepted proof means. -/
def Problem.Means (P : Problem) : Claim → Prop
  | .infeasible => ∀ x, ¬ P.Feasible x
  | .range lower upper =>
    (∀ b, P.proven lower upper = some b → ∀ x, P.Feasible x →
      if P.isMin then (b : ℝ) ≤ eval x P.obj else eval x P.obj ≤ b) ∧
    (∀ a, P.attained lower upper = some a → ∃ x, P.Feasible x ∧
      if P.isMin then eval x P.obj ≤ a else (a : ℝ) ≤ eval x P.obj)

/-- A feasible point that the cut excludes is no better than the best given point. -/
lemma beyond_cut {P : Problem} {sols : List (Array ℚ)} {w : ℚ}
    (hs : sols.all P.feasibleAt = true) (hw : P.best sols = some w) {x : ℕ → ℝ}
    (hx : P.Feasible x) (hc : ¬ (P.cut w).Sat x) :
    if P.isMin then (w : ℝ) ≤ eval x P.obj else eval x P.obj ≤ w := by
  obtain ⟨pt, hpt, hv⟩ := best_attained hw
  have hf := feasible_point (List.all_eq_true.1 hs pt hpt)
  -- with whole values, "strictly better than `w`" means "by 1"
  have step : integral P.isInt P.obj = true →
      ∃ m n : ℤ, eval x P.obj = m ∧ (w : ℝ) = n := fun hint => by
    obtain ⟨m, hm⟩ := eval_whole hx.2 hint
    obtain ⟨n, hn⟩ := eval_whole hf.2 hint
    rw [eval_point, hv] at hn
    exact ⟨m, n, hm, hn⟩
  unfold Problem.cut Row.Sat at hc
  dsimp only at hc
  cases hmin : P.isMin <;> cases hint : integral P.isInt P.obj <;>
    simp only [hmin, hint, Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · rw [ite_eq_right (show ¬ (1 : ℤ) < 0 by omega), ite_eq_right (show ¬ (1 : ℤ) = 0 by omega),
      not_le] at hc
    push_cast at hc
    linarith
  · obtain ⟨m, n, hm, hn⟩ := step hint
    rw [ite_eq_right (show ¬ (1 : ℤ) < 0 by omega), ite_eq_right (show ¬ (1 : ℤ) = 0 by omega),
      not_le] at hc
    push_cast at hc
    rw [hm, hn] at hc ⊢
    have : m < n + 1 := by exact_mod_cast hc
    exact_mod_cast (show m ≤ n by omega)
  · rw [ite_eq_left (show (-1 : ℤ) < 0 by omega), not_le] at hc
    push_cast at hc
    linarith
  · obtain ⟨m, n, hm, hn⟩ := step hint
    rw [ite_eq_left (show (-1 : ℤ) < 0 by omega), not_le] at hc
    push_cast at hc
    rw [hm, hn] at hc ⊢
    have : n - 1 < m := by exact_mod_cast hc
    exact_mod_cast (show n ≤ m by omega)

/-- **Soundness**: if the check passes, the claim is true. -/
theorem Problem.sound {P : Problem} {claim : Claim} {sols : List (Array ℚ)}
    {derivs : List Deriv} (h : P.check claim sols derivs = .ok ()) : P.Means claim := by
  unfold Problem.check at h
  split at h
  case isTrue => exact absurd h (by simp)
  case isFalse hs' =>
  have hs : sols.all P.feasibleAt = true := by simpa using hs'
  split at h
  case h_1 => exact absurd h (by simp)
  case h_2 out hr =>
  -- every shown constraint holds at the feasible points that pass the cut
  let G : Set (ℕ → ℝ) :=
    {x | P.Feasible x ∧ ∀ c, (P.best sols).map P.cut = some c → c.Sat x}
  have start : Shown G (P.cons.map fun c => (⟨c, []⟩ : Done)).toArray := by
    intro k d hd
    rw [List.getElem?_toArray, List.getElem?_map] at hd
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hd
    refine ⟨by simp, fun x hx _ => ?_⟩
    have hx' : P.Feasible x := hx.1
    exact hx'.1 c (List.mem_of_getElem? hc)
  have whole : ∀ x ∈ G, Whole P.isInt x := fun x hx => by
    have hx' : P.Feasible x := hx.1
    exact hx'.2
  have shown : Shown G out := run_sound whole (fun c hc x hx => hx.2 c hc) start hr
  have last : ∀ d, out.back? = some d → d.asm = [] → ∀ x ∈ G, d.row.Sat x := fun d hd ha x hx =>
    (shown _ d (by rw [← Array.back?_eq_getElem?]; exact hd)).2 x hx
      (by simp [Assumed, ha])
  cases claim with
  | infeasible =>
    intro x hx
    dsimp only at h
    unfold showsNone at h
    split at h
    case isTrue => exact absurd h (by simp)
    case isFalse he =>
    obtain rfl : sols = [] := by simpa using he
    split at h
    case h_1 => exact absurd h (by simp)
    case h_2 d hb =>
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hd =>
    rw [Bool.and_eq_true, List.isEmpty_iff] at hd
    exact Row.absurd_sound hd.2 (last d hb hd.1 x ⟨hx, by simp [Problem.best]⟩)
  | range lower upper =>
    dsimp only at h
    split at h
    case h_1 => exact absurd h (by simp)
    case h_2 hbound =>
    refine ⟨fun b hb x hx => ?_, fun a ha => ?_⟩
    · rw [hb] at hbound
      unfold Problem.showsBound at hbound
      dsimp only at hbound
      split at hbound
      case h_1 => exact absurd hbound (by simp)
      case h_2 d hl =>
      cases hd : d.asm.isEmpty && d.row.dominates ⟨P.obj, if P.isMin then 1 else -1, b⟩ with
      | false =>
        rw [hd] at hbound
        exact absurd hbound (by simp)
      | true =>
      rw [hd] at hbound
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbound
      rw [Bool.and_eq_true, List.isEmpty_iff] at hd
      have goal : x ∈ G → if P.isMin then (b : ℝ) ≤ eval x P.obj else eval x P.obj ≤ b := by
        intro hxG
        have := Row.dominates_sound hd.2 (last d hl hd.1 x hxG)
        unfold Row.Sat at this
        cases hmin : P.isMin <;>
          simp only [hmin, Bool.false_eq_true, ↓reduceIte] at this ⊢
        · rwa [ite_eq_left (show (-1 : ℤ) < 0 by omega)] at this
        · rwa [ite_eq_right (show ¬ (1 : ℤ) < 0 by omega),
            ite_eq_right (show ¬ (1 : ℤ) = 0 by omega)] at this
      cases hw : P.best sols with
      | none => exact goal ⟨hx, by simp [hw]⟩
      | some w =>
        by_cases hcut : (P.cut w).Sat x
        · refine goal ⟨hx, fun c hc => ?_⟩
          rw [hw] at hc
          cases Option.some.inj hc
          exact hcut
        have far := beyond_cut hs hw hx hcut
        rw [hw] at hbound
        dsimp only at hbound
        have near : (if P.isMin then decide (b ≤ w) else decide (w ≤ b)) = true := by
          by_contra hne
          rw [ite_eq_right hne] at hbound
          exact absurd hbound (by simp)
        cases hmin : P.isMin <;>
          simp only [hmin, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at far near ⊢
        · exact far.trans (by exact_mod_cast near)
        · exact le_trans (by exact_mod_cast near) far
    · rw [ha] at h
      unfold Problem.showsPoint at h
      dsimp only at h
      split at h
      case h_1 => exact absurd h (by simp)
      case h_2 w hw =>
      have near : (if P.isMin then decide (w ≤ a) else decide (a ≤ w)) = true := by
        by_contra hne
        rw [ite_eq_right hne] at h
        exact absurd h (by simp)
      obtain ⟨pt, hpt, hv⟩ := best_attained hw
      refine ⟨point pt, feasible_point (List.all_eq_true.1 hs pt hpt), ?_⟩
      rw [eval_point, hv]
      cases hmin : P.isMin <;>
        simp only [hmin, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at near ⊢ <;>
        exact_mod_cast near

end Englib.Vipr
