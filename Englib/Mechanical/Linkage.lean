/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Linkage.Defs
public import Englib.Core.Equations.Tube
public import Englib.Core.Elementary.RatAbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order

/-!
# Planar linkages over a whole turn of the crank

A four-bar linkage, a slider-crank, a wiper: links of fixed length, joined by pins or guided on
lines, moved by a crank. For each angle `θ` of the crank, the positions of the moving joints solve
quadratic equations: "the distance of these two points is the length of the link". There may be two
solutions (the two ways to assemble the mechanism), or none (the crank is blocked), and at a
**singular** position the two solutions meet and the mechanism may leave its branch.

This module proves statements about **the whole motion**: for every angle of a range, or of a full
turn, the loops close; the joints move continuously, on the branch where they started; no position
is singular; and quantities such as distances and angles stay within limits.

The range is cut into pieces. In a half-turn, `t = tan (θ/2)` runs from −1 to 1, and `cos θ`, `sin
θ` are fractions of polynomials in `t`; no value of a sine is ever rounded without a bound. On a
piece, the search gives the joints as cubic polynomials in `t`, and the test of
`Core.Equations.Tube` shows that a thin tube around them holds exactly one position for each angle.
Where two pieces meet, the position at the end of the first lies in the tube of the second, so it is
the same motion.

## Main definitions

* `Linkage.Measure.value`: a coordinate, or a scalar product, for a position of the mechanism.
* `Linkage.System.Closes`: the loops close, at the angle `θ`, with the joints at `x`.
* `Linkage.System.jac`: the slopes of the equations; its determinant is 0 at a singular position.
* `Linkage.Moving`: what is proved for a continuous motion over a range of angles.

## Main statements

* `Linkage.chain_moving`: **a chain of pieces that pass gives one continuous motion over the whole
  range**, with closed loops, no singular position and every limit kept; and it is the only
  continuous motion with this start.
* `Linkage.exists_periodic`: **over a full turn, the motion comes back to its start and repeats**.

## Implementation notes

Rigid links, pins without play, one plane, links that do not hit each other unless a distance is
asked. Nothing is said about forces.

## Tags

mechanism, linkage, four-bar, slider-crank, kinematics, transmission angle, singular position

## Summary

- Contents: planar mechanisms moved by a crank: four-bar linkages, slider-cranks, several loops
- Results: **the loops close for every angle of a full turn**, on one continuous branch without a
  singular position; distances and angles within limits all along

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

open Set Matrix Real

namespace Englib

namespace Linkage

variable {n : ℕ}

/-! ### Quantities of a mechanism -/

/-- A coordinate of a point, for a crank direction `(c, s)` and joints at `x`. -/
noncomputable def Form.eval (f : Form n) (c s : ℝ) (x : Fin n → ℝ) : ℝ :=
  f.a + f.b * c + f.d * s + ∑ i, (f.e i : ℝ) * x i

/-- The value of a quantity, for a crank direction `(c, s)` and joints at `x`. -/
noncomputable def Measure.value (c s : ℝ) (x : Fin n → ℝ) : Measure n → ℝ
  | .lin f => f.eval c s x
  | .dot X₁ Y₁ X₂ Y₂ => X₁.eval c s x * X₂.eval c s x + Y₁.eval c s x * Y₂.eval c s x

/-- The slope of a quantity in the coordinate `j` of the joints. -/
noncomputable def Measure.slope (c s : ℝ) (x : Fin n → ℝ) (j : Fin n) : Measure n → ℝ
  | .lin f => f.e j
  | .dot X₁ Y₁ X₂ Y₂ => (X₁.e j * X₂.eval c s x + X₂.e j * X₁.eval c s x) +
      (Y₁.e j * Y₂.eval c s x + Y₂.e j * Y₁.eval c s x)

/-- **The loops close** at the angle `θ` of the crank, with the joints at `x`, for a mechanism whose
equations have the values `v θ`: the lengths of a real mechanism are not exactly the nominal ones,
and the error of a pin on the crank turns with it. -/
def System.ClosesAt (S : System n) (v : ℝ → Fin n → ℝ) (θ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ k, (S.m k).value (cos θ) (sin θ) x = v θ k

/-- The nominal values, as real numbers. -/
noncomputable abbrev System.vR (S : System n) (k : Fin n) : ℝ := (S.v k : ℝ)

/-- The loops close, for the nominal values. -/
abbrev System.Closes (S : System n) (θ : ℝ) (x : Fin n → ℝ) : Prop :=
  S.ClosesAt (fun _ => S.vR) θ x

/-- The values `v` are within the tolerances. -/
def System.Allows (S : System n) (v : Fin n → ℝ) : Prop := ∀ k, |v k - S.v k| ≤ |(S.tol k : ℝ)|

/-- The nominal values are within the tolerances. -/
lemma System.allows_nominal (S : System n) : S.Allows S.vR := fun k => by simp

/-- The values of a real mechanism, by the angle of the crank: within the tolerances, continuous,
and the same after a turn. -/
structure System.Real (S : System n) (v : ℝ → Fin n → ℝ) : Prop where
  /-- They are within the tolerances. -/
  allows : ∀ θ, S.Allows (v θ)
  /-- They change continuously. -/
  cont : Continuous v
  /-- They come back after a turn. -/
  periodic : ∀ θ, v (θ + 2 * π) = v θ

/-- The nominal mechanism is one of them. -/
lemma System.real_nominal (S : System n) : S.Real (fun _ => S.vR) :=
  ⟨fun _ => S.allows_nominal, continuous_const, fun _ => rfl⟩

/-- The slopes of the equations in the coordinates of the joints, for a crank direction `(c, s)`. -/
noncomputable def System.slopes (S : System n) (c s : ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun k j => (S.m k).slope c s x j

/-- The slopes of the equations at the crank angle `θ`, with the joints at `x`. A position is
**singular** when the determinant of this matrix is 0: the crank then does not decide how the joints
go on. -/
noncomputable def System.jac (S : System n) (θ : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S.slopes (cos θ) (sin θ) x

/-- A limit holds at the angle `θ`, with the joints at `x`. -/
def Limit.Holds (l : Limit n) (θ : ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ lo ∈ l.lo, (lo : ℝ) ≤ l.m.value (cos θ) (sin θ) x) ∧
    ∀ hi ∈ l.hi, l.m.value (cos θ) (sin θ) x ≤ (hi : ℝ)

lemma Form.eval_sub (f : Form n) (c s : ℝ) (x y : Fin n → ℝ) :
    f.eval c s x - f.eval c s y = ∑ i, (f.e i : ℝ) * (x i - y i) := by
  simp only [Form.eval, mul_sub, Finset.sum_sub_distrib]
  ring

lemma Form.eval_mid (f : Form n) (c s : ℝ) (x y : Fin n → ℝ) :
    f.eval c s (fun i => (x i + y i) / 2) = (f.eval c s x + f.eval c s y) / 2 := by
  have : ∑ i, (f.e i : ℝ) * ((x i + y i) / 2) =
      (∑ i, (f.e i : ℝ) * x i + ∑ i, (f.e i : ℝ) * y i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [Form.eval, this]
  ring

/-- The difference of a quantity at two positions is its slope in their middle times the difference
of the positions: exact, because the quantity is quadratic. -/
lemma Measure.value_sub (m : Measure n) (c s : ℝ) (x y : Fin n → ℝ) :
    m.value c s x - m.value c s y =
      ∑ j, m.slope c s (fun i => (x i + y i) / 2) j * (x j - y j) := by
  cases m with
  | lin f => exact f.eval_sub c s x y
  | dot X₁ Y₁ X₂ Y₂ =>
    have e : ∀ f g : Form n, f.eval c s x * g.eval c s x - f.eval c s y * g.eval c s y =
        (f.eval c s x - f.eval c s y) * ((g.eval c s x + g.eval c s y) / 2) +
          (g.eval c s x - g.eval c s y) * ((f.eval c s x + f.eval c s y) / 2) := by
      intro f g; ring
    simp only [Measure.value, Measure.slope, Form.eval_mid]
    have h : X₁.eval c s x * X₂.eval c s x + Y₁.eval c s x * Y₂.eval c s x -
        (X₁.eval c s y * X₂.eval c s y + Y₁.eval c s y * Y₂.eval c s y) =
        (X₁.eval c s x * X₂.eval c s x - X₁.eval c s y * X₂.eval c s y) +
          (Y₁.eval c s x * Y₂.eval c s x - Y₁.eval c s y * Y₂.eval c s y) := by ring
    rw [h, e, e]
    simp only [Form.eval_sub, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Polynomials -/

/-- The value of a polynomial at `δ`. -/
noncomputable def evalR (δ : ℝ) : Poly1 → ℝ
  | [] => 0
  | a :: p => a + δ * evalR δ p

lemma evalR_addP (δ : ℝ) : ∀ p q : Poly1, evalR δ (addP p q) = evalR δ p + evalR δ q
  | [], q => by simp [addP, evalR]
  | a :: p, [] => by simp [addP, evalR]
  | a :: p, b :: q => by
    simp only [addP, evalR, evalR_addP δ p q]
    push_cast
    ring

lemma evalR_smulP (δ : ℝ) (c : ℚ) (p : Poly1) : evalR δ (smulP c p) = c * evalR δ p := by
  unfold smulP
  split_ifs with h
  · simp [h, evalR]
  · induction p with
    | nil => simp [evalR]
    | cons a p ih =>
      simp only [List.map_cons, evalR, ih]
      push_cast
      ring

lemma evalR_mulP (δ : ℝ) : ∀ p q : Poly1, evalR δ (mulP p q) = evalR δ p * evalR δ q
  | [], q => by simp [mulP, evalR]
  | a :: p, q => by
    simp only [mulP, evalR_addP, evalR_smulP, evalR, evalR_mulP δ p q]
    push_cast
    ring

lemma evalR_sumP (δ : ℝ) (f : Fin n → Poly1) : evalR δ (sumP f) = ∑ j, evalR δ (f j) := by
  have h : ∀ l : List (Fin n),
      evalR δ (l.foldr (fun j acc => addP (f j) acc) []) = (l.map fun j => evalR δ (f j)).sum := by
    intro l
    induction l with
    | nil => simp [evalR]
    | cons j l ih => simp only [List.foldr_cons, evalR_addP, ih, List.map_cons, List.sum_cons]
  rw [sumP, h, Fin.sum_univ_def]

lemma cast_sumQ (f : Fin n → ℚ) : ((sumQ f : ℚ) : ℝ) = ∑ i, ((f i : ℚ) : ℝ) := by
  rw [sumQ, ← Fin.sum_univ_def]
  push_cast
  rfl

lemma evalR_cast (δ : ℚ) : ∀ p : Poly1, evalR (δ : ℝ) p = ((evalQ δ p : ℚ) : ℝ)
  | [] => by simp [evalR, evalQ]
  | a :: p => by simp [evalR, evalQ, evalR_cast δ p]

lemma continuous_evalR : ∀ p : Poly1, Continuous fun δ : ℝ => evalR δ p
  | [] => continuous_const
  | _ :: p => continuous_const.add (continuous_id.mul (continuous_evalR p))

/-- `bnd h p` bounds `|p|` wherever `|δ| ≤ h`. -/
lemma abs_evalR_le {h : ℚ} {δ : ℝ} (hδ : |δ| ≤ h) :
    ∀ p : Poly1, |evalR δ p| ≤ ((bnd h p : ℚ) : ℝ)
  | [] => by simp [evalR, bnd]
  | a :: p => by
    have ih := abs_evalR_le hδ p
    have h0 : (0 : ℝ) ≤ h := (abs_nonneg δ).trans hδ
    calc |(a : ℝ) + δ * evalR δ p| ≤ |(a : ℝ)| + |δ * evalR δ p| := abs_add_le _ _
      _ ≤ |(a : ℝ)| + h * bnd h p := by
        rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul hδ ih (abs_nonneg _) h0)
      _ = ((bnd h (a :: p) : ℚ) : ℝ) := by
        simp only [bnd, Rat.abs_eq_abs]
        push_cast
        rfl

lemma bnd_nonneg {h : ℚ} (h0 : 0 ≤ h) (p : Poly1) : 0 ≤ bnd h p := by
  have := (abs_nonneg _).trans (abs_evalR_le (h := h) (δ := 0) (by simpa using h0) p)
  exact_mod_cast this

lemma evalR_split (δ : ℝ) (p : Poly1) :
    evalR δ p = (p.getD 0 0 : ℚ) + δ * (p.getD 1 0 : ℚ) + δ ^ 2 * (p.getD 2 0 : ℚ) +
      δ ^ 3 * (p.getD 3 0 : ℚ) + δ ^ 4 * evalR δ (p.drop 4) := by
  match p with
  | [] => simp [evalR]
  | [a] => simp [evalR]
  | [a, b] => simp [evalR]
  | [a, b, c] => simp [evalR]; ring
  | a :: b :: c :: d :: r => simp [evalR]; ring

/-- What `below` checks: `p(δ) ≤ L` wherever `|δ| ≤ h`. -/
theorem below_spec {h L : ℚ} {p : Poly1} (hc : below h p L = true) {δ : ℝ} (hδ : |δ| ≤ h) :
    evalR δ p ≤ L := by
  have h0 : (0 : ℝ) ≤ h := (abs_nonneg δ).trans hδ
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := hc
  have n0 := Rat.cast_le (K := ℝ).2 c0
  have n1 := Rat.cast_le (K := ℝ).2 c1
  have n2 := Rat.cast_le (K := ℝ).2 c2
  have n3 := Rat.cast_le (K := ℝ).2 c3
  push_cast at n0 n1 n2 n3
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, |s| ≤ 1 ∧ δ = s * h := by
    rcases h0.eq_or_lt with h1 | h1
    · refine ⟨0, by simp, ?_⟩
      rw [← h1] at hδ
      simpa using abs_nonpos_iff.1 hδ
    · refine ⟨δ / h, ?_, by field_simp⟩
      rw [abs_div, abs_of_pos h1, div_le_one h1]
      exact hδ
  have tail : δ ^ 4 * evalR δ (p.drop 4) ≤ h * h * h * h * bnd h (p.drop 4) := by
    have h1 := (le_abs_self _).trans (abs_evalR_le hδ (p.drop 4))
    have h2 : δ ^ 4 ≤ (h : ℝ) ^ 4 := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ δ ^ 4), abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ 4
    have h3 : (0 : ℝ) ≤ bnd h (p.drop 4) := by
      exact_mod_cast bnd_nonneg (by exact_mod_cast h0) _
    calc δ ^ 4 * evalR δ (p.drop 4) ≤ δ ^ 4 * bnd h (p.drop 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (h : ℝ) ^ 4 * bnd h (p.drop 4) := mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by ring
  obtain ⟨hl, hu⟩ := abs_le.1 hs
  have a1 : 0 ≤ 1 - s := by linarith
  have a2 : 0 ≤ 1 + s := by linarith
  rw [evalR_split δ p]
  set a := ((p.getD 0 0 : ℚ) : ℝ)
  set b := ((p.getD 1 0 : ℚ) : ℝ)
  set c := ((p.getD 2 0 : ℚ) : ℝ)
  set d := ((p.getD 3 0 : ℚ) : ℝ)
  have e : a + δ * b + δ ^ 2 * c + δ ^ 3 * d =
      (1 - s) ^ 3 / 8 * (a + c * (h * h) - (b * h + d * (h * h * h))) +
      3 * (1 - s) ^ 2 * (1 + s) / 8 *
        (a - c * (h * h) / 3 + (-(b * h) / 3 + d * (h * h * h))) +
      3 * (1 - s) * (1 + s) ^ 2 / 8 *
        (a - c * (h * h) / 3 + (b * h / 3 - d * (h * h * h))) +
      (1 + s) ^ 3 / 8 * (a + c * (h * h) + (b * h + d * (h * h * h))) := by
    rw [hsd]; ring
  have m0 := mul_le_mul_of_nonneg_left n0 (by positivity : 0 ≤ (1 - s) ^ 3 / 8)
  have m1 := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ 3 * (1 - s) ^ 2 * (1 + s) / 8)
  have m2 := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ 3 * (1 - s) * (1 + s) ^ 2 / 8)
  have m3 := mul_le_mul_of_nonneg_left n3 (by positivity : 0 ≤ (1 + s) ^ 3 / 8)
  rw [e]
  linarith

/-! ### One piece -/

namespace Piece

variable (p : Piece n)

/-- The middle of the tube at `t = t₀ + δ`. -/
noncomputable def centre (δ : ℝ) (i : Fin n) : ℝ := evalR δ (p.x i)

/-- The sizes, as real numbers. -/
noncomputable def wR (i : Fin n) : ℝ := ((p.w i : ℚ) : ℝ)

/-- The matrix `Y`, with real entries. -/
noncomputable def YR : Matrix (Fin n) (Fin n) ℝ := fun i k => ((p.Y i k : ℚ) : ℝ)

/-- `(c, s)` is the direction of the crank at `t = t₀ + δ` in the half-turn of the piece. -/
def Dir (δ c s : ℝ) : Prop :=
  c = p.sgn * (2 * (1 / (1 + (p.t₀ + δ) ^ 2)) - 1) ∧
    s = p.sgn * (2 * (p.t₀ + δ) * (1 / (1 + (p.t₀ + δ) ^ 2)))

variable {p}

lemma abs_sgn : |((p.sgn : ℚ) : ℝ)| = 1 := by
  unfold sgn
  split_ifs <;> simp

/-- `cosP` and `sinP` are within `turnError` of the direction of the crank. -/
lemma dir_err {δ c s : ℝ} (hδ : |δ| ≤ p.h) (ht : |(p.t₀ : ℝ) + δ| ≤ 1) (hd : p.Dir δ c s) :
    |c - evalR δ p.cosP| ≤ p.turnError ∧ |s - evalR δ p.sinP| ≤ p.turnError := by
  obtain ⟨hc, hs⟩ := hd
  set T := (p.t₀ : ℝ) + δ with hT
  have h1 : (0 : ℝ) < 1 + T ^ 2 := by positivity
  set U := evalR δ p.u with hU
  have eT : evalR δ [p.t₀, 1] = T := by simp [evalR, hT]
  -- The error of `u`.
  have hu : |1 / (1 + T ^ 2) - U| ≤ ((bnd p.h
      (addP [1] (smulP (-1) (mulP (addP [1] (mulP [p.t₀, 1] [p.t₀, 1])) p.u))) : ℚ) : ℝ) := by
    have h2 := abs_evalR_le hδ
      (addP [1] (smulP (-1) (mulP (addP [1] (mulP [p.t₀, 1] [p.t₀, 1])) p.u)))
    simp only [evalR_addP, evalR_smulP, evalR_mulP, eT] at h2
    have e1 : evalR δ [1] = 1 := by simp [evalR]
    rw [e1, ← hU] at h2
    refine le_trans ?_ h2
    have e2 : 1 / (1 + T ^ 2) - U = (1 + ((-1 : ℚ) : ℝ) * ((1 + T * T) * U)) / (1 + T ^ 2) := by
      field_simp
      push_cast
      ring
    rw [e2, abs_div, abs_of_pos h1]
    exact div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg T])
  have e1 : evalR δ [-1] = -1 := by simp [evalR]
  constructor
  · have e : c - evalR δ p.cosP = p.sgn * (2 * (1 / (1 + T ^ 2) - U)) := by
      simp only [cosP, evalR_smulP, evalR_addP, e1, ← hU, hc]
      push_cast
      ring
    rw [e, abs_mul, abs_sgn, one_mul, abs_mul, abs_two, turnError]
    push_cast
    linarith
  · have e : s - evalR δ p.sinP = p.sgn * (2 * (T * (1 / (1 + T ^ 2) - U))) := by
      simp only [sinP, evalR_smulP, evalR_mulP, eT, ← hU, hs]
      push_cast
      ring
    rw [e, abs_mul, abs_sgn, one_mul, abs_mul, abs_two, abs_mul, turnError]
    push_cast
    have := mul_le_mul ht hu (abs_nonneg _) zero_le_one
    linarith

section Errors

variable {δ c s r : ℝ} {rq : ℚ} {x : Fin n → ℝ}

/-- `form` is within `formError` of the coordinate, for joints in the tube. -/
lemma form_err (hc : |c - evalR δ p.cosP| ≤ p.turnError)
    (hs : |s - evalR δ p.sinP| ≤ p.turnError) (hx : Tube.Near p.wR (p.centre δ) rq x)
    (f : Form n) : |f.eval c s x - evalR δ (p.form f)| ≤ ((p.formError rq f : ℚ) : ℝ) := by
  have e : f.eval c s x - evalR δ (p.form f) = f.b * (c - evalR δ p.cosP) +
      f.d * (s - evalR δ p.sinP) + ∑ i, (f.e i : ℝ) * (x i - p.centre δ i) := by
    have ea : evalR δ [f.a] = f.a := by simp [evalR]
    simp only [form, evalR_addP, evalR_smulP, evalR_sumP, Form.eval, mul_sub,
      Finset.sum_sub_distrib, centre, ea]
    ring
  rw [e, formError]
  push_cast
  rw [cast_sumQ]
  have h1 : |(f.b : ℝ) * (c - evalR δ p.cosP)| ≤ |(f.b : ℝ)| * p.turnError := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have h2 : |(f.d : ℝ) * (s - evalR δ p.sinP)| ≤ |(f.d : ℝ)| * p.turnError := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have h3 : |∑ i, (f.e i : ℝ) * (x i - p.centre δ i)| ≤
      rq * ∑ i, (((f.e i).abs * p.w i : ℚ) : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (hx i) (abs_nonneg (f.e i : ℝ))
    simp only [Rat.abs_eq_abs]
    push_cast
    simp only [wR] at this
    linarith
  simp only [Rat.abs_eq_abs] at h3 ⊢
  push_cast at h3 ⊢
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans
    (le_of_eq ?_))
  ring

/-- The error of a product. -/
lemma mul_err {X X' Z Z' A B ex ez : ℝ} (hX : |X - X'| ≤ ex) (hZ : |Z - Z'| ≤ ez)
    (hA : |X'| ≤ A) (hB : |Z'| ≤ B) : |X * Z - X' * Z'| ≤ A * ez + ex * B + ex * ez := by
  have e : X * Z - X' * Z' = X' * (Z - Z') + (X - X') * Z' + (X - X') * (Z - Z') := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
    rw [abs_mul]
  · exact mul_le_mul hA hZ (abs_nonneg _) ((abs_nonneg _).trans hA)
  · exact mul_le_mul hX hB (abs_nonneg _) ((abs_nonneg _).trans hX)
  · exact mul_le_mul hX hZ (abs_nonneg _) ((abs_nonneg _).trans hX)

/-- `meas` is within `measError` of the quantity, for joints in the tube. -/
lemma meas_err (hδ : |δ| ≤ p.h) (hc : |c - evalR δ p.cosP| ≤ p.turnError)
    (hs : |s - evalR δ p.sinP| ≤ p.turnError) (hx : Tube.Near p.wR (p.centre δ) rq x)
    (m : Measure n) : |m.value c s x - evalR δ (p.meas m)| ≤ ((p.measError rq m : ℚ) : ℝ) := by
  cases m with
  | lin f => exact form_err hc hs hx f
  | dot X₁ Y₁ X₂ Y₂ =>
    have a := mul_err (form_err hc hs hx X₁) (form_err hc hs hx X₂) (abs_evalR_le hδ _)
      (abs_evalR_le hδ _)
    have b := mul_err (form_err hc hs hx Y₁) (form_err hc hs hx Y₂) (abs_evalR_le hδ _)
      (abs_evalR_le hδ _)
    simp only [Measure.value, meas, evalR_addP, evalR_mulP, measError, prodError]
    push_cast
    have e : ∀ u v u' v' : ℝ, u + v - (u' + v') = (u - u') + (v - v') := by intros; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add a b)

/-- `grad` is within `gradError` of the slope, for joints in the tube. -/
lemma grad_err (hc : |c - evalR δ p.cosP| ≤ p.turnError)
    (hs : |s - evalR δ p.sinP| ≤ p.turnError) (hx : Tube.Near p.wR (p.centre δ) rq x)
    (m : Measure n) (j : Fin n) :
    |m.slope c s x j - evalR δ (p.grad j m)| ≤ ((p.gradError rq j m : ℚ) : ℝ) := by
  cases m with
  | lin f => simp [Measure.slope, grad, gradError, evalR]
  | dot X₁ Y₁ X₂ Y₂ =>
    have t : ∀ (a : ℚ) (f : Form n), |(a : ℝ) * f.eval c s x - a * evalR δ (p.form f)| ≤
        |(a : ℝ)| * p.formError rq f := fun a f => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (form_err hc hs hx f) (abs_nonneg _)
    simp only [Measure.slope, grad, evalR_addP, evalR_smulP, gradError, Rat.abs_eq_abs]
    push_cast
    have e : ∀ a b c' d a' b' c'' d' : ℝ, a + b + (c' + d) - (a' + b' + (c'' + d')) =
        (a - a') + (b - b') + ((c' - c'') + (d - d')) := by intros; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (t _ _) (t _ _)))
      ((abs_add_le _ _).trans (add_le_add (t _ _) (t _ _))))

end Errors

lemma le_maxOver (f : Fin n → ℚ) (i : Fin n) : f i ≤ maxOver f := by
  have h : ∀ l : List (Fin n), i ∈ l → f i ≤ l.foldr (fun i a => max (f i) a) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih =>
      intro hi
      rcases List.mem_cons.1 hi with rfl | h'
      · exact le_max_left _ _
      · exact (ih h').trans (le_max_right _ _)
  exact h _ (List.mem_finRange i)

lemma maxOver_nonneg (f : Fin n → ℚ) : 0 ≤ maxOver f := by
  have h : ∀ l : List (Fin n), 0 ≤ l.foldr (fun i a => max (f i) a) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k l ih => exact ih.trans (le_max_right _ _)
  exact h _

/-- What `tubeOk` checks. -/
structure Good (p : Piece n) (S : System n) : Prop where
  /-- The width is not negative. -/
  h_nonneg : 0 ≤ p.h
  /-- The piece starts in its half-turn. -/
  lo : -1 ≤ p.t₀ - p.h
  /-- The piece ends in its half-turn. -/
  hi : p.t₀ + p.h ≤ 1
  /-- The sizes are positive. -/
  w_pos : ∀ i, 0 < p.w i
  /-- The tube has a size. -/
  R_pos : 0 < p.R
  /-- Corrections shrink errors. -/
  factor_lt : p.factor S < 1
  /-- The correction in the middle is small. -/
  start_lt : p.start S < (1 - p.factor S) * p.R

lemma good_of_tubeOk {S : System n} (h : p.tubeOk S = true) : p.Good S := by
  simp only [tubeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The equations of the mechanism, as a function of the joints. -/
noncomputable def eqs (S : System n) (v : Fin n → ℝ) (c s : ℝ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  (S.m k).value c s x - v k

lemma abs_sum_YR_le {S : System n} {E : Fin n → ℝ} {B : Fin n → ℚ} (hE : ∀ k, |E k| ≤ B k)
    (i : Fin n) : |∑ k, (p.Y i k : ℝ) * E k| ≤ ((sumQ fun k => (p.Y i k).abs * B k : ℚ) : ℝ) := by
  have := S
  rw [cast_sumQ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, Rat.abs_eq_abs]
  push_cast
  exact mul_le_mul_of_nonneg_left (hE k) (abs_nonneg _)

/-- **The slopes in the tube pass the test**, at every angle of the piece. -/
lemma slope_le {S : System n} (hg : p.Good S) {δ c s : ℝ} (hδ : |δ| ≤ p.h)
    (hc : |c - evalR δ p.cosP| ≤ p.turnError) (hs : |s - evalR δ p.sinP| ≤ p.turnError)
    {x : Fin n → ℝ} (hx : Tube.Near p.wR (p.centre δ) p.R x) (i : Fin n) :
    ∑ j, |(1 - p.YR * S.slopes c s x) i j| *
      p.wR j ≤ p.factor S * p.wR i := by
  have hwi : (0 : ℚ) < p.w i := hg.w_pos i
  have h1 := le_maxOver (fun i => (sumQ fun j =>
    (bnd p.h (addP [if i = j then 1 else 0] (sumP fun k => smulP (-p.Y i k) (p.grad j (S.m k)))) +
      sumQ fun k => (p.Y i k).abs * p.gradError p.R j (S.m k)) * p.w j) / p.w i) i
  have e0 : p.factor S = maxOver fun i => (sumQ fun j =>
      (bnd p.h (addP [if i = j then 1 else 0] (sumP fun k => smulP (-p.Y i k) (p.grad j (S.m k)))) +
        sumQ fun k => (p.Y i k).abs * p.gradError p.R j (S.m k)) * p.w j) / p.w i := by
    simp [factor]
  rw [← e0, div_le_iff₀ hwi] at h1
  have h2 := Rat.cast_le (K := ℝ).2 h1
  rw [cast_sumQ] at h2
  push_cast at h2
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) h2
  have hwj : (0 : ℝ) ≤ p.wR j := by simp only [wR]; exact_mod_cast (hg.w_pos j).le
  refine mul_le_mul_of_nonneg_right ?_ hwj
  have a := abs_evalR_le hδ (addP [if i = j then 1 else 0]
    (sumP fun k => smulP (-p.Y i k) (p.grad j (S.m k))))
  have b := abs_sum_YR_le (S := S) (p := p)
    (E := fun k => evalR δ (p.grad j (S.m k)) - (S.m k).slope c s x j)
    (B := fun k => p.gradError p.R j (S.m k))
    (fun k => by rw [abs_sub_comm]; exact grad_err hc hs hx (S.m k) j) i
  have e1 : evalR δ [if i = j then 1 else 0] = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    simp only [evalR, mul_zero, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  have e : (1 - p.YR * S.slopes c s x) i j =
      evalR δ (addP [if i = j then 1 else 0] (sumP fun k => smulP (-p.Y i k) (p.grad j (S.m k)))) +
        ∑ k, (p.Y i k : ℝ) * (evalR δ (p.grad j (S.m k)) - (S.m k).slope c s x j) := by
    simp only [evalR_addP, evalR_sumP, evalR_smulP, e1, Matrix.sub_apply, Matrix.mul_apply, YR,
      System.slopes, mul_sub, Finset.sum_sub_distrib]
    push_cast
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add a b)

/-- **The correction in the middle of the tube is at most `start`**, for every value within the
tolerances. -/
lemma start_le {S : System n} (hw : ∀ i, 0 < p.w i) {v : Fin n → ℝ} (hv : S.Allows v)
    {δ c s : ℝ} (hδ : |δ| ≤ p.h) (hc : |c - evalR δ p.cosP| ≤ p.turnError)
    (hs : |s - evalR δ p.sinP| ≤ p.turnError) (i : Fin n) :
    |(p.YR *ᵥ eqs S v c s (p.centre δ)) i| ≤ p.start S * p.wR i := by
  have hwi : (0 : ℚ) < p.w i := hw i
  have h1 := le_maxOver (fun i =>
    (bnd p.h (sumP fun k => smulP (p.Y i k) (addP (p.meas (S.m k)) [-S.v k])) +
      sumQ fun k => (p.Y i k).abs * (p.measError 0 (S.m k) + (S.tol k).abs)) / p.w i) i
  have e0 : p.start S = maxOver fun i =>
      (bnd p.h (sumP fun k => smulP (p.Y i k) (addP (p.meas (S.m k)) [-S.v k])) +
        sumQ fun k => (p.Y i k).abs * (p.measError 0 (S.m k) + (S.tol k).abs)) / p.w i := by
    simp [start]
  rw [← e0, div_le_iff₀ hwi] at h1
  have h2 := Rat.cast_le (K := ℝ).2 h1
  push_cast at h2
  refine le_trans ?_ h2
  have hx : Tube.Near p.wR (p.centre δ) ((0 : ℚ) : ℝ) (p.centre δ) := fun i => by simp
  have a := abs_evalR_le hδ
    (sumP fun k => smulP (p.Y i k) (addP (p.meas (S.m k)) [-S.v k]))
  have b := abs_sum_YR_le (S := S) (p := p)
    (E := fun k => (S.m k).value c s (p.centre δ) - evalR δ (p.meas (S.m k)) - (v k - S.v k))
    (B := fun k => p.measError 0 (S.m k) + (S.tol k).abs) (fun k => by
      push_cast [Rat.abs_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (meas_err hδ hc hs hx (S.m k)) (hv k))) i
  have ev : ∀ k, evalR δ [-S.v k] = -(S.v k : ℝ) := fun k => by simp [evalR]
  have e : (p.YR *ᵥ eqs S v c s (p.centre δ)) i =
      evalR δ (sumP fun k => smulP (p.Y i k) (addP (p.meas (S.m k)) [-S.v k])) +
        ∑ k, (p.Y i k : ℝ) *
          ((S.m k).value c s (p.centre δ) - evalR δ (p.meas (S.m k)) - (v k - S.v k)) := by
    simp only [Matrix.mulVec, dotProduct, YR, eqs, evalR_sumP, evalR_smulP, evalR_addP, ev]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add a b)

/-- **The test of `Core.Equations.Tube` holds** at every angle of the piece. -/
theorem facts {S : System n} (hg : p.Good S) {v : Fin n → ℝ} (hv : S.Allows v)
    {δ c s : ℝ} (hδ : |δ| ≤ p.h)
    (hd : p.Dir δ c s) :
    Tube.Facts (eqs S v c s) p.YR p.wR (p.centre δ) p.R (p.factor S) (p.start S) := by
  have ht : |(p.t₀ : ℝ) + δ| ≤ 1 := by
    have h1 := Rat.cast_le (K := ℝ).2 hg.lo
    have h2 := Rat.cast_le (K := ℝ).2 hg.hi
    push_cast at h1 h2
    obtain ⟨a, b⟩ := abs_le.1 hδ
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hc, hs⟩ := dir_err hδ ht hd
  refine ⟨fun i => by simpa [wR] using hg.w_pos i, by exact_mod_cast hg.factor_lt,
    by exact_mod_cast maxOver_nonneg _, fun x y hx hy => ?_, fun i => ?_, ?_⟩
  · refine ⟨S.slopes c s fun i => (x i + y i) / 2, ?_, ?_⟩
    · funext k
      simp only [Pi.sub_apply, eqs, sub_sub_sub_cancel_right, Measure.value_sub, Matrix.mulVec,
        dotProduct, System.slopes]
    · refine slope_le hg hδ hc hs fun i => ?_
      have e : (x i + y i) / 2 - p.centre δ i =
          (x i - p.centre δ i) / 2 + (y i - p.centre δ i) / 2 := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_div, abs_two]
      linarith [hx i, hy i]
  · exact start_le hg.w_pos hv hδ hc hs i
  · have := Rat.cast_le (K := ℝ).2 hg.start_lt.le
    push_cast at this
    exact this

lemma tight_lt {S : System n} (hg : p.Good S) : ((p.tight S : ℚ) : ℝ) < p.R := by
  have h1 : 0 < 1 - p.factor S := by linarith [hg.factor_lt]
  have : p.tight S < p.R := by
    rw [tight, div_lt_iff₀ h1]
    linarith [hg.start_lt]
  exact_mod_cast this

/-- **The effect of the tolerances on a quantity**: the joints at `x` solve the equations with the
values `v`, so they differ from the middle by `Y (v − S.v)`, up to `remainder`. -/
lemma drift_err {S : System n} (hg : p.Good S) {v : Fin n → ℝ} (hv : S.Allows v) {δ c s : ℝ}
    (hδ : |δ| ≤ p.h) (hd : p.Dir δ c s) (hc : |c - evalR δ p.cosP| ≤ p.turnError)
    (hs : |s - evalR δ p.sinP| ≤ p.turnError) {x : Fin n → ℝ}
    (hx : Tube.Near p.wR (p.centre δ) (p.tight S) x) (h0 : eqs S v c s x = 0) (m : Measure n) :
    |m.value c s x - evalR δ (p.meas m)| ≤
      ((p.driftError S (p.tight S) (p.remainder S (p.tight S)) m : ℚ) : ℝ) := by
  have hwp : ∀ i, 0 < p.wR i := fun i => by simpa [wR] using hg.w_pos i
  have hr0 : ∀ i : Fin n, (0 : ℝ) ≤ p.tight S := fun i =>
    le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans (hx i)) (hwp i)
  have hp0 : Tube.Near p.wR (p.centre δ) ((0 : ℚ) : ℝ) (p.centre δ) := fun i => by simp
  have hF := facts hg hv hδ hd
  have hlt := (tight_lt hg).le
  have big : ∀ {y : Fin n → ℝ}, Tube.Near p.wR (p.centre δ) (p.tight S) y →
      Tube.Near p.wR (p.centre δ) p.R y := fun hy i =>
    (hy i).trans (mul_le_mul_of_nonneg_right hlt (hwp i).le)
  have hpR : Tube.Near p.wR (p.centre δ) p.R (p.centre δ) := fun i => by
    have : (0 : ℝ) < p.R := by exact_mod_cast hg.R_pos
    simpa using mul_nonneg this.le (hwp i).le
  -- The first-order part and the rest.
  set e : Fin n → ℝ := fun k => v k - S.v k with he
  set z : Fin n → ℝ := fun i => x i - p.centre δ i with hz
  have hrest : ∀ i, |z i - (p.YR *ᵥ e) i| ≤ p.remainder S (p.tight S) * p.wR i := by
    intro i
    obtain ⟨A, hA, hq⟩ := hF.slope x (p.centre δ) (big hx) hpR
    have hz' : z = x - p.centre δ := rfl
    have e1 : A *ᵥ z = e - eqs S S.vR c s (p.centre δ) := by
      rw [hz', ← hA, h0]
      funext k
      simp only [Pi.sub_apply, Pi.zero_apply, eqs, he, System.vR]
      ring
    have e2 : z i - (p.YR *ᵥ e) i =
        ((1 - p.YR * A) *ᵥ z) i - (p.YR *ᵥ eqs S S.vR c s (p.centre δ)) i := by
      have : p.YR *ᵥ (A *ᵥ z) = p.YR *ᵥ e - p.YR *ᵥ eqs S S.vR c s (p.centre δ) := by
        rw [e1, Matrix.mulVec_sub]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, this]
      simp only [Pi.sub_apply]
      ring
    have h1 : |((1 - p.YR * A) *ᵥ z) i| ≤ p.factor S * p.tight S * p.wR i := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2 : ∑ j, |(1 - p.YR * A) i j * z j| ≤
          (p.tight S : ℝ) * ∑ j, |(1 - p.YR * A) i j| * p.wR j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (hx j) (abs_nonneg ((1 - p.YR * A) i j))
        simp only [hz]
        linarith
      have := mul_le_mul_of_nonneg_left (hq i) (hr0 i)
      linarith
    have h2 := start_le (S := { S with tol := fun _ => 0 }) (v := S.vR) hg.w_pos
      (fun k => by simp) hδ hc hs i
    rw [e2, remainder]
    push_cast
    refine (abs_sub _ _).trans ?_
    have h3 : |(p.YR *ᵥ eqs S S.vR c s (p.centre δ)) i| ≤
        p.start { S with tol := fun _ => 0 } * p.wR i := h2
    linarith
  -- The slopes in the middle between the two positions.
  have hmid : Tube.Near p.wR (p.centre δ) ((p.tight S / 2 : ℚ) : ℝ)
      (fun i => (x i + p.centre δ i) / 2) := fun i => by
    have e3 : (x i + p.centre δ i) / 2 - p.centre δ i = (x i - p.centre δ i) / 2 := by ring
    rw [e3, abs_div, abs_two]
    push_cast
    linarith [hx i]
  have hval := m.value_sub c s x (p.centre δ)
  have h1 := meas_err hδ hc hs hp0 m
  set G : Fin n → ℝ := fun j => evalR δ (p.grad j m) with hG
  set D : Fin n → ℝ := fun j => m.slope c s (fun i => (x i + p.centre δ i) / 2) j with hD
  have hDG : ∀ j, |D j - G j| ≤ p.gradError (p.tight S / 2) j m := fun j =>
    grad_err hc hs hmid m j
  have hsplit : m.value c s x - evalR δ (p.meas m) =
      (m.value c s (p.centre δ) - evalR δ (p.meas m)) +
        ∑ k, (∑ j, (p.Y j k : ℝ) * G j) * e k +
        ∑ j, (G j * (z j - (p.YR *ᵥ e) j) + (D j - G j) * z j) := by
    have e4 : ∑ k, (∑ j, (p.Y j k : ℝ) * G j) * e k = ∑ j, G j * (p.YR *ᵥ e) j := by
      simp only [Matrix.mulVec, dotProduct, YR, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e4, add_assoc, ← Finset.sum_add_distrib]
    have e5 : ∑ j, (G j * (p.YR *ᵥ e) j +
        (G j * (z j - (p.YR *ᵥ e) j) + (D j - G j) * z j)) = ∑ j, D j * z j :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e5, ← hval]
    ring
  have h2 : |∑ k, (∑ j, (p.Y j k : ℝ) * G j) * e k| ≤ ((sumQ fun k =>
      bnd p.h (sumP fun j => smulP (p.Y j k) (p.grad j m)) * (S.tol k).abs : ℚ) : ℝ) := by
    rw [cast_sumQ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    push_cast [Rat.abs_eq_abs]
    have h3 := abs_evalR_le hδ (sumP fun j => smulP (p.Y j k) (p.grad j m))
    simp only [evalR_sumP, evalR_smulP] at h3
    exact mul_le_mul h3 (hv k) (abs_nonneg _) ((abs_nonneg _).trans h3)
  have h3 : |∑ j, (G j * (z j - (p.YR *ᵥ e) j) + (D j - G j) * z j)| ≤ ((sumQ fun j =>
      (bnd p.h (p.grad j m) * p.remainder S (p.tight S) +
        p.gradError (p.tight S / 2) j m * p.tight S) * p.w j : ℚ) : ℝ) := by
    rw [cast_sumQ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a := mul_le_mul (abs_evalR_le hδ (p.grad j m)) (hrest j) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_evalR_le hδ (p.grad j m)))
    have b := mul_le_mul (hDG j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (hDG j))
    simp only [wR] at a b
    push_cast at a b ⊢
    linarith
  rw [hsplit]
  have e6 : ((p.driftError S (p.tight S) (p.remainder S (p.tight S)) m : ℚ) : ℝ) =
      p.measError 0 m + ((sumQ fun k =>
        bnd p.h (sumP fun j => smulP (p.Y j k) (p.grad j m)) * (S.tol k).abs : ℚ) : ℝ) +
      ((sumQ fun j => (bnd p.h (p.grad j m) * p.remainder S (p.tight S) +
        p.gradError (p.tight S / 2) j m * p.tight S) * p.w j : ℚ) : ℝ) := by
    simp only [driftError, Vector.getElem_ofFn, Fin.getElem_fin, Fin.eta]
    push_cast
    ring
  rw [e6]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- `limitError` bounds the error of `meas`, for the joints that solve the equations. -/
lemma limit_err {S : System n} (hg : p.Good S) {v : Fin n → ℝ} (hv : S.Allows v) {δ c s : ℝ}
    (hδ : |δ| ≤ p.h) (hd : p.Dir δ c s) (hc : |c - evalR δ p.cosP| ≤ p.turnError)
    (hs : |s - evalR δ p.sinP| ≤ p.turnError) {x : Fin n → ℝ}
    (hx : Tube.Near p.wR (p.centre δ) (p.tight S) x) (h0 : eqs S v c s x = 0) (m : Measure n) :
    |m.value c s x - evalR δ (p.meas m)| ≤ ((p.limitError S (p.tight S)
      (if S.exact then 0 else p.remainder S (p.tight S)) m : ℚ) : ℝ) := by
  have h1 := meas_err hδ hc hs hx m
  unfold limitError
  split_ifs with h
  · exact h1
  · have h2 := drift_err hg hv hδ hd hc hs hx h0 m
    push_cast
    exact le_min h1 h2

/-- `limitOk`: the limit holds for every position where `meas` has at most the error `e`. -/
lemma limitOk_spec {e : ℚ} {l : Limit n} (h : p.limitOk e l = true) {δ : ℝ} (hδ : |δ| ≤ p.h)
    {θ : ℝ} {x : Fin n → ℝ}
    (hx : |l.m.value (cos θ) (sin θ) x - evalR δ (p.meas l.m)| ≤ e) : l.Holds θ x := by
  simp only [limitOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have he := abs_le.1 hx
  constructor
  · intro lo hlo
    rw [Option.mem_def.1 hlo] at h2
    have := below_spec h2 hδ
    rw [evalR_smulP] at this
    push_cast at this
    linarith [he.1]
  · intro hi hhi
    rw [Option.mem_def.1 hhi] at h1
    have := below_spec h1 hδ
    push_cast at this
    linarith [he.2]

end Piece

/-! ### The angle -/

/-- The angle of the crank at `t` in the half-turn number `k`: `kπ + 2 arctan t`. -/
noncomputable def angle (k : ℕ) (t : ℝ) : ℝ := k * π + 2 * arctan t

lemma angle_mono (k : ℕ) {s t : ℝ} (h : s ≤ t) : angle k s ≤ angle k t := by
  have := arctan_strictMono.monotone h
  simp only [angle]
  linarith

lemma angle_succ (k : ℕ) : angle k 1 = angle (k + 1) (-1) := by
  simp only [angle, arctan_neg, arctan_one]
  push_cast
  ring

/-- `t` from the angle. -/
noncomputable def param (k : ℕ) (θ : ℝ) : ℝ := tan ((θ - k * π) / 2)

lemma param_bounds {k : ℕ} {a b θ : ℝ} (hθ : θ ∈ Icc (angle k a) (angle k b)) :
    a ≤ param k θ ∧ param k θ ≤ b ∧ arctan (param k θ) = (θ - k * π) / 2 := by
  simp only [angle, mem_Icc] at hθ
  have h1 : arctan a ≤ (θ - k * π) / 2 := by linarith [hθ.1]
  have h2 : (θ - k * π) / 2 ≤ arctan b := by linarith [hθ.2]
  have h3 : arctan (param k θ) = (θ - k * π) / 2 :=
    arctan_tan ((neg_pi_div_two_lt_arctan a).trans_le h1) (h2.trans_lt (arctan_lt_pi_div_two b))
  refine ⟨arctan_strictMono.le_iff_le.1 (by rw [h3]; exact h1),
    arctan_strictMono.le_iff_le.1 (by rw [h3]; exact h2), h3⟩

lemma continuousOn_param {k : ℕ} {a b : ℝ} :
    ContinuousOn (param k) (Icc (angle k a) (angle k b)) := by
  intro θ hθ
  have h := (param_bounds hθ).2.2
  have hc : cos ((θ - k * π) / 2) ≠ 0 := by
    rw [← h]; exact (cos_arctan_pos _).ne'
  have h1 : ContinuousAt (fun θ : ℝ => (θ - k * π) / 2) θ := by fun_prop
  exact (ContinuousAt.comp (f := fun θ : ℝ => (θ - k * π) / 2) (g := tan)
    (continuousAt_tan.2 hc) h1).continuousWithinAt

/-- The direction of the crank from `t`. -/
lemma cos_sin_param {k : ℕ} {θ : ℝ} (h : arctan (param k θ) = (θ - k * π) / 2) :
    cos θ = (-1) ^ k * (2 * (1 / (1 + param k θ ^ 2)) - 1) ∧
      sin θ = (-1) ^ k * (2 * param k θ * (1 / (1 + param k θ ^ 2))) := by
  set t := param k θ
  have e : θ = 2 * arctan t + k * π := by rw [h]; ring
  have h1 : cos (arctan t) ^ 2 = 1 / (1 + t ^ 2) := cos_sq_arctan t
  have h2 : sin (arctan t) = t * cos (arctan t) := by
    have h3 := tan_arctan t
    rw [tan_eq_sin_div_cos, div_eq_iff (cos_arctan_pos t).ne'] at h3
    exact h3
  constructor
  · rw [e, cos_add_nat_mul_pi, cos_two_mul, h1]
  · rw [e, sin_add_nat_mul_pi, sin_two_mul, h2, ← h1]
    ring

/-! ### The motion over one piece -/

/-- **What is proved about a motion** `X` over the angles from `α` to `β`. -/
structure Moving (S : System n) (v : ℝ → Fin n → ℝ) (Ls : List (Limit n)) (α β : ℝ)
    (X : ℝ → Fin n → ℝ) : Prop where
  /-- The joints move continuously. -/
  cont : ContinuousOn X (Icc α β)
  /-- The loops close at every angle. -/
  closes : ∀ θ ∈ Icc α β, S.ClosesAt v θ (X θ)
  /-- No position is singular. -/
  regular : ∀ θ ∈ Icc α β, (S.jac θ (X θ)).det ≠ 0
  /-- Every limit holds at every angle. -/
  limits : ∀ θ ∈ Icc α β, ∀ l ∈ Ls, l.Holds θ (X θ)
  /-- Any continuous motion with closed loops and the same start is this one. -/
  unique : ∀ Z : ℝ → Fin n → ℝ, ContinuousOn Z (Icc α β) → (∀ θ ∈ Icc α β, S.ClosesAt v θ (Z θ)) →
    Z α = X α → ∀ θ ∈ Icc α β, Z θ = X θ

variable {S : System n} {v : ℝ → Fin n → ℝ} {Ls : List (Limit n)}

/-- The half-turn `k` of a piece: even when its middle is at 0°, odd when it is at 180°. -/
def Fits (p : Piece n) (k : ℕ) : Prop := p.odd = decide (k % 2 = 1)

lemma sgn_eq {p : Piece n} {k : ℕ} (hk : Fits p k) : ((p.sgn : ℚ) : ℝ) = (-1) ^ k := by
  unfold Fits at hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [(Nat.even_iff.2 h).neg_one_pow]; simp [Piece.sgn, hk, h]
  · rw [(Nat.odd_iff.2 h).neg_one_pow]; simp [Piece.sgn, hk, h]

/-- First angle of a piece in the half-turn `k`. -/
noncomputable def Piece.first (p : Piece n) (k : ℕ) : ℝ := angle k ((p.t₀ : ℝ) - p.h)

/-- Last angle of a piece in the half-turn `k`. -/
noncomputable def Piece.last (p : Piece n) (k : ℕ) : ℝ := angle k ((p.t₀ : ℝ) + p.h)

/-- `δ = t − t₀` at an angle. -/
noncomputable def Piece.off (p : Piece n) (k : ℕ) (θ : ℝ) : ℝ := param k θ - p.t₀

lemma off_spec {p : Piece n} {k : ℕ} (hk : Fits p k) {θ : ℝ}
    (hθ : θ ∈ Icc (p.first k) (p.last k)) :
    |p.off k θ| ≤ p.h ∧ p.Dir (p.off k θ) (cos θ) (sin θ) := by
  obtain ⟨h1, h2, h3⟩ := param_bounds hθ
  obtain ⟨h4, h5⟩ := cos_sin_param h3
  have e : (p.t₀ : ℝ) + p.off k θ = param k θ := by simp [Piece.off]
  refine ⟨abs_le.2 ⟨by simp only [Piece.off]; linarith, by simp only [Piece.off]; linarith⟩, ?_⟩
  rw [Piece.Dir, e, sgn_eq hk]
  exact ⟨h4, h5⟩

lemma first_le_last {p : Piece n} (hg : p.Good S) (k : ℕ) : p.first k ≤ p.last k := by
  have : (0 : ℝ) ≤ p.h := by exact_mod_cast hg.h_nonneg
  exact angle_mono k (by linarith)

lemma off_first (p : Piece n) (k : ℕ) : p.off k (p.first k) = -(p.h : ℝ) := by
  have : param k (p.first k) = (p.t₀ : ℝ) - p.h := by
    rw [param, Piece.first, angle, add_sub_cancel_left, mul_div_cancel_left₀ _ two_ne_zero,
      tan_arctan]
  rw [Piece.off, this]; ring

lemma off_last (p : Piece n) (k : ℕ) : p.off k (p.last k) = (p.h : ℝ) := by
  have : param k (p.last k) = (p.t₀ : ℝ) + p.h := by
    rw [param, Piece.last, angle, add_sub_cancel_left, mul_div_cancel_left₀ _ two_ne_zero,
      tan_arctan]
  rw [Piece.off, this]; ring

lemma closes_iff (θ : ℝ) (x : Fin n → ℝ) :
    S.ClosesAt v θ x ↔ Piece.eqs S (v θ) (cos θ) (sin θ) x = 0 := by
  constructor
  · intro h; funext k; simp [Piece.eqs, h k]
  · intro h k
    have := congrFun h k
    simpa [Piece.eqs, sub_eq_zero] using this

/-- The only position in the tube of a piece. -/
lemma piece_unique {p : Piece n} {k : ℕ} (hg : p.Good S) (hv : S.Real v) (hk : Fits p k) {θ : ℝ}
    (hθ : θ ∈ Icc (p.first k) (p.last k)) {x y : Fin n → ℝ}
    (hx : Tube.Near p.wR (p.centre (p.off k θ)) p.R x)
    (hy : Tube.Near p.wR (p.centre (p.off k θ)) p.R y) (cx : S.ClosesAt v θ x)
    (cy : S.ClosesAt v θ y) :
    x = y := by
  obtain ⟨hδ, hd⟩ := off_spec hk hθ
  obtain ⟨z, -, -, hu, -⟩ := (Piece.facts hg (hv.allows _) hδ hd).exists_unique
    (by exact_mod_cast hg.R_pos.le)
  rw [hu x hx ((closes_iff _ _).1 cx), hu y hy ((closes_iff _ _).1 cy)]

/-- **The motion over one piece.** -/
theorem piece_moving {p : Piece n} {k : ℕ} (hv : S.Real v) (h : p.ok S Ls = true)
    (hk : Fits p k) :
    ∃ X, Moving S v Ls (p.first k) (p.last k) X ∧
      ∀ θ ∈ Icc (p.first k) (p.last k),
        Tube.Near p.wR (p.centre (p.off k θ)) (p.tight S) (X θ) := by
  simp only [Piece.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨ht, hl⟩ := h
  have hg := Piece.good_of_tubeOk ht
  have hR0 : (0 : ℝ) ≤ p.R := by exact_mod_cast hg.R_pos.le
  have hlt := Piece.tight_lt hg
  have hwp : ∀ i, 0 < p.wR i := fun i => by simpa [Piece.wR] using hg.w_pos i
  have grow : ∀ {δ : ℝ} {x : Fin n → ℝ}, Tube.Near p.wR (p.centre δ) (p.tight S) x →
      Tube.Near p.wR (p.centre δ) p.R x := fun hx i =>
    (hx i).trans (mul_le_mul_of_nonneg_right hlt.le (hwp i).le)
  have ex : ∀ θ ∈ Icc (p.first k) (p.last k), ∃ x, S.ClosesAt v θ x ∧
      Tube.Near p.wR (p.centre (p.off k θ)) (p.tight S) x := by
    intro θ hθ
    obtain ⟨hδ, hd⟩ := off_spec hk hθ
    obtain ⟨x, -, h0, -, hn⟩ := (Piece.facts hg (hv.allows _) hδ hd).exists_unique hR0
    refine ⟨x, (closes_iff _ _).2 h0, ?_⟩
    rw [Piece.tight]
    push_cast
    exact hn
  choose! X hX hN using ex
  -- A continuous map stays in the wide tube near an angle where it is in the thin one.
  have offc : ContinuousOn (p.off k) (Icc (p.first k) (p.last k)) :=
    continuousOn_param.sub continuousOn_const
  have near : ∀ {Z : ℝ → Fin n → ℝ} {θ : ℝ}, θ ∈ Icc (p.first k) (p.last k) →
      ContinuousWithinAt Z (Icc (p.first k) (p.last k)) θ →
      Tube.Near p.wR (p.centre (p.off k θ)) (p.tight S) (Z θ) →
      ∀ᶠ η in nhdsWithin θ (Icc (p.first k) (p.last k)),
        Tube.Near p.wR (p.centre (p.off k η)) p.R (Z η) := by
    intro Z θ hθ hZ hn
    refine Filter.eventually_all.2 fun i => ?_
    have hc : ContinuousWithinAt (fun η => |Z η i - p.centre (p.off k η) i|)
        (Icc (p.first k) (p.last k)) θ := by
      refine ((continuousWithinAt_pi.1 hZ i).sub ?_).abs
      exact (continuous_evalR (p.x i)).continuousAt.comp_continuousWithinAt (offc θ hθ)
    have hlt' : |Z θ i - p.centre (p.off k θ) i| < p.R * p.wR i :=
      (hn i).trans_lt (mul_lt_mul_of_pos_right hlt (hwp i))
    exact (hc.eventually (gt_mem_nhds hlt')).mono fun _ h => h.le
  -- Continuity: the position at `θ` almost solves the equations at a near angle.
  have hcont : ContinuousOn X (Icc (p.first k) (p.last k)) := by
    intro θ hθ
    have hq1 : (0 : ℝ) < 1 - p.factor S := by
      have : p.factor S < 1 := hg.factor_lt
      have : ((p.factor S : ℚ) : ℝ) < 1 := by exact_mod_cast this
      linarith
    let σ : ℝ → ℝ := fun η =>
      ∑ i, |(p.YR *ᵥ Piece.eqs S (v η) (cos η) (sin η) (X θ)) i| / p.wR i
    have hσc : Continuous σ := by
      have hval : ∀ k' : Fin n, Continuous fun η => (S.m k').value (cos η) (sin η) (X θ) := by
        intro k'
        have hf : ∀ f : Form n, Continuous fun η => f.eval (cos η) (sin η) (X θ) := fun f => by
          simp only [Form.eval]; fun_prop
        cases S.m k' with
        | lin f => exact hf f
        | dot X₁ Y₁ X₂ Y₂ => exact ((hf X₁).mul (hf X₂)).add ((hf Y₁).mul (hf Y₂))
      refine continuous_finsetSum _ fun i _ => Continuous.div_const (Continuous.abs ?_) _
      simp only [Matrix.mulVec, dotProduct, Piece.eqs]
      exact continuous_finsetSum _ fun k' _ => continuous_const.mul ((hval k').sub
        ((continuous_apply k').comp hv.cont))
    have hσ0 : σ θ = 0 := by
      simp only [σ, (closes_iff _ _).1 (hX θ hθ), Matrix.mulVec_zero, Pi.zero_apply, abs_zero,
        zero_div, Finset.sum_const_zero]
    have hev := near (Z := fun _ => X θ) hθ continuousWithinAt_const (hN θ hθ)
    rw [ContinuousWithinAt, tendsto_pi_nhds]
    intro i
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Filter.Tendsto (fun η => σ η / (1 - p.factor S) * p.wR i)
        (nhdsWithin θ (Icc (p.first k) (p.last k))) (nhds 0) := by
      have := ((hσc.div_const (1 - (p.factor S : ℝ))).mul_const (p.wR i)).tendsto θ
      rw [hσ0, zero_div, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
    filter_upwards [hev, self_mem_nhdsWithin] with η hη hηI
    obtain ⟨hδ, hd⟩ := off_spec hk hηI
    rw [Real.dist_eq]
    refine (Piece.facts hg (hv.allows η) hδ hd).near_of_small (grow (hN η hηI)) hη (σ := σ η)
      (fun j => ?_) i
    rw [(closes_iff _ _).1 (hX η hηI), zero_sub, Matrix.mulVec_neg, Pi.neg_apply, abs_neg]
    have h1 : |(p.YR *ᵥ Piece.eqs S (v η) (cos η) (sin η) (X θ)) j| / p.wR j ≤ σ η :=
      Finset.single_le_sum
        (f := fun i => |(p.YR *ᵥ Piece.eqs S (v η) (cos η) (sin η) (X θ)) i| / p.wR i)
        (fun i _ => div_nonneg (abs_nonneg _) (hwp i).le) (Finset.mem_univ j)
    rwa [div_le_iff₀ (hwp j)] at h1
  refine ⟨X, ⟨hcont, hX, fun θ hθ => ?_, fun θ hθ l hl' => ?_, ?_⟩, hN⟩
  · obtain ⟨hδ, hd⟩ := off_spec hk hθ
    have ht1 : |(p.t₀ : ℝ) + p.off k θ| ≤ 1 := by
      have h1 := Rat.cast_le (K := ℝ).2 hg.lo
      have h2 := Rat.cast_le (K := ℝ).2 hg.hi
      push_cast at h1 h2
      obtain ⟨a, b⟩ := abs_le.1 hδ
      exact abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hc, hs⟩ := Piece.dir_err hδ ht1 hd
    exact (Piece.facts hg (hv.allows θ) hδ hd).regular (Piece.slope_le hg hδ hc hs (grow (hN θ hθ)))
  · obtain ⟨hδ, hd⟩ := off_spec hk hθ
    have ht1 : |(p.t₀ : ℝ) + p.off k θ| ≤ 1 := by
      have h1 := Rat.cast_le (K := ℝ).2 hg.lo
      have h2 := Rat.cast_le (K := ℝ).2 hg.hi
      push_cast at h1 h2
      obtain ⟨a, b⟩ := abs_le.1 hδ
      exact abs_le.2 ⟨by linarith, by linarith⟩
    obtain ⟨hc, hs⟩ := Piece.dir_err hδ ht1 hd
    exact Piece.limitOk_spec (hl l hl') hδ (Piece.limit_err hg (hv.allows _) hδ hd hc hs (hN θ hθ)
      ((closes_iff _ _).1 (hX θ hθ)) l.m)
  · -- Uniqueness: the angles where the two motions agree cannot stop.
    intro Z hZ hZc hZ0
    have hle := first_le_last hg k
    refine fun θ hθ => ?_
    let s : Set ℝ := {η | Z η = X η}
    have hclosed : IsClosed (s ∩ Icc (p.first k) (p.last k)) := by
      have h1 := (hZ.sub hcont).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : Fin n → ℝ)))
      convert h1 using 1
      ext η
      simp [s, sub_eq_zero, and_comm]
    refine hclosed.Icc_subset_of_forall_mem_nhdsWithin hZ0 (fun η hη => ?_) hθ
    have hηI : η ∈ Icc (p.first k) (p.last k) := ⟨hη.2.1, hη.2.2.le⟩
    have hn : Tube.Near p.wR (p.centre (p.off k η)) (p.tight S) (Z η) := by
      rw [show Z η = X η from hη.1]; exact hN η hηI
    have hev := near hηI (hZ η hηI) hn
    have hsub : nhdsWithin η (Ioi η) ≤ nhdsWithin η (Icc (p.first k) (p.last k)) := by
      have h1 : Icc (p.first k) (p.last k) ∈ nhdsWithin η (Ioi η) :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT hη.2.2)
          fun ξ hξ => ⟨hηI.1.trans hξ.1.le, hξ.2.le⟩
      exact nhdsWithin_le_of_mem h1
    have hev2 : ∀ᶠ ξ in nhdsWithin η (Icc (p.first k) (p.last k)), Z ξ = X ξ := by
      filter_upwards [hev, self_mem_nhdsWithin] with ξ hξ hξI
      exact piece_unique hg hv hk hξI hξ (grow (hN ξ hξI)) (hZc ξ hξI) (hX ξ hξI)
    exact hsub hev2

/-! ### The motion over a chain of pieces -/

/-- Two motions that agree where their ranges meet make one motion. -/
theorem Moving.join {α β γ : ℝ} (h1 : α ≤ β) (h2 : β ≤ γ) {X Y : ℝ → Fin n → ℝ}
    (hX : Moving S v Ls α β X) (hY : Moving S v Ls β γ Y) (he : X β = Y β) :
    ∃ W, Moving S v Ls α γ W ∧ (∀ θ ∈ Icc α β, W θ = X θ) ∧ ∀ θ ∈ Icc β γ, W θ = Y θ := by
  classical
  let W : ℝ → Fin n → ℝ := fun θ => if θ ≤ β then X θ else Y θ
  have w1 : ∀ θ ∈ Icc α β, W θ = X θ := fun θ h => by simp [W, h.2]
  have w2 : ∀ θ ∈ Icc β γ, W θ = Y θ := fun θ h => by
    rcases h.1.eq_or_lt with rfl | h'
    · simp [W, he]
    · simp [W, not_le.2 h']
  have split : ∀ θ ∈ Icc α γ, θ ∈ Icc α β ∨ θ ∈ Icc β γ := fun θ h => by
    rcases le_total θ β with h' | h'
    · exact Or.inl ⟨h.1, h'⟩
    · exact Or.inr ⟨h', h.2⟩
  refine ⟨W, ⟨?_, fun θ h => ?_, fun θ h => ?_, fun θ h l hl => ?_, ?_⟩, w1, w2⟩
  · rw [← Icc_union_Icc_eq_Icc h1 h2]
    exact (hX.cont.congr w1).union_of_isClosed (hY.cont.congr w2) isClosed_Icc isClosed_Icc
  · rcases split θ h with h' | h'
    · rw [w1 θ h']; exact hX.closes θ h'
    · rw [w2 θ h']; exact hY.closes θ h'
  · rcases split θ h with h' | h'
    · rw [w1 θ h']; exact hX.regular θ h'
    · rw [w2 θ h']; exact hY.regular θ h'
  · rcases split θ h with h' | h'
    · rw [w1 θ h']; exact hX.limits θ h' l hl
    · rw [w2 θ h']; exact hY.limits θ h' l hl
  · intro Z hZ hZc hZ0
    have sub1 : Icc α β ⊆ Icc α γ := Icc_subset_Icc_right h2
    have sub2 : Icc β γ ⊆ Icc α γ := Icc_subset_Icc_left h1
    have a := hX.unique Z (hZ.mono sub1) (fun θ h => hZc θ (sub1 h))
      (by rw [hZ0, w1 α ⟨le_rfl, h1⟩])
    have b := hY.unique Z (hZ.mono sub2) (fun θ h => hZc θ (sub2 h))
      (by rw [a β ⟨h1, le_rfl⟩, he])
    intro θ h
    rcases split θ h with h' | h'
    · rw [a θ h', w1 θ h']
    · rw [b θ h', w2 θ h']

/-- Where two pieces meet: the same angle, and a position in the tube of the second. -/
lemma joins_spec {p q : Piece n} {k : ℕ} (hk : Fits p k) (h : p.joins S q = true) :
    ∃ m, m = (if p.odd = q.odd then 0 else 1) ∧ Fits q (k + m) ∧ q.first (k + m) = p.last k ∧
      ∀ x, Tube.Near p.wR (p.centre p.h) (p.tight S) x →
        Tube.Near q.wR (q.centre (-(q.h : ℝ))) q.R x := by
  simp only [Piece.joins, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  obtain ⟨hm, hj⟩ := h
  refine ⟨_, rfl, ?_, ?_, fun x hx i => ?_⟩
  · unfold Fits at hk ⊢
    split_ifs with h
    · rw [← h, hk]; simp
    · rcases Nat.mod_two_eq_zero_or_one k with h' | h'
      · have : p.odd = false := by rw [hk]; simp [h']
        have hq : q.odd = true := by
          cases hq : q.odd with
          | false => exact absurd (this.trans hq.symm) h
          | true => rfl
        rw [hq]; simp; omega
      · have : p.odd = true := by rw [hk]; simp [h']
        have hq : q.odd = false := by
          cases hq : q.odd with
          | false => rfl
          | true => exact absurd (this.trans hq.symm) h
        rw [hq]; simp; omega
  · simp only [Piece.meets] at hm
    simp only [Piece.first, Piece.last]
    split_ifs at hm ⊢ with h
    · have h1 : q.t₀ - q.h = p.t₀ + p.h := of_decide_eq_true hm
      have h2 := congrArg (fun a : ℚ => (a : ℝ)) h1
      push_cast at h2
      rw [h2]; rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      have h1 := congrArg (fun a : ℚ => (a : ℝ)) hm.1
      have h2 := congrArg (fun a : ℚ => (a : ℝ)) hm.2
      push_cast at h1 h2
      rw [h1, h2, angle_succ]
  · have h1 := Rat.cast_le (K := ℝ).2 (hj i)
    simp only [Rat.abs_eq_abs] at h1
    push_cast at h1
    rw [← evalR_cast, ← evalR_cast] at h1
    push_cast at h1
    have h2 := hx i
    have e : x i - q.centre (-(q.h : ℝ)) i =
        (x i - p.centre p.h i) + (evalR p.h (p.x i) - evalR (-(q.h : ℝ)) (q.x i)) := by
      simp only [Piece.centre]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    simp only [Piece.wR] at h2 ⊢
    linarith

/-- The last angle of a chain that starts in the half-turn `k`. -/
noncomputable def chainEnd (k : ℕ) (p : Piece n) (qs : List (Piece n)) : ℝ :=
  (lastOf p qs).last (k + halves p qs)

/-- **One continuous motion over a chain of pieces**, with closed loops, no singular position and
every limit kept, from the first angle of the first piece to the last angle of the last one. -/
theorem chain_moving (hv : S.Real v) : ∀ {qs : List (Piece n)} {p : Piece n} {k : ℕ}, Fits p k →
    chainOk S Ls p qs = true → p.first k ≤ chainEnd k p qs ∧ Fits (lastOf p qs) (k + halves p qs) ∧
      ∃ X, Moving S v Ls (p.first k) (chainEnd k p qs) X ∧
        Tube.Near p.wR (p.centre (-(p.h : ℝ))) (p.tight S) (X (p.first k)) ∧
        Tube.Near (lastOf p qs).wR ((lastOf p qs).centre (lastOf p qs).h) ((lastOf p qs).tight S)
          (X (chainEnd k p qs))
  | [], p, k, hk, h => by
    simp only [chainOk] at h
    obtain ⟨X, hX, hN⟩ := piece_moving hv h hk
    simp only [Piece.ok, Bool.and_eq_true] at h
    have hle := first_le_last (Piece.good_of_tubeOk h.1) k
    refine ⟨by simpa [chainEnd, lastOf, halves] using hle, by simpa [lastOf, halves] using hk,
      X, by simpa [chainEnd, lastOf, halves] using hX, ?_, ?_⟩
    · have := hN _ ⟨le_rfl, hle⟩
      rwa [off_first] at this
    · have := hN _ ⟨hle, le_rfl⟩
      rw [off_last] at this
      simpa [chainEnd, lastOf, halves] using this
  | q :: qs, p, k, hk, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, hm, hfit, hang, hnear⟩ := joins_spec hk h2
    obtain ⟨hle', hfl, Y, hY, hYs, hYe⟩ := chain_moving hv hfit h3
    obtain ⟨X, hX, hN⟩ := piece_moving hv h1 hk
    simp only [Piece.ok, Bool.and_eq_true] at h1
    have hle := first_le_last (Piece.good_of_tubeOk h1.1) k
    have hend : chainEnd k p (q :: qs) = chainEnd (k + m) q qs := by
      simp only [chainEnd, lastOf, halves, ← hm, Nat.add_assoc]
    have hfl' : Fits (lastOf p (q :: qs)) (k + halves p (q :: qs)) := by
      simp only [lastOf, halves, ← hm]
      rwa [← Nat.add_assoc]
    rw [hang] at hle' hY hYs
    -- At the common angle, both positions lie in the tube of `q`.
    have hgq : q.Good S := by
      cases qs with
      | nil =>
        simp only [chainOk, Piece.ok, Bool.and_eq_true] at h3
        exact Piece.good_of_tubeOk h3.1
      | cons r rs =>
        simp only [chainOk, Piece.ok, Bool.and_eq_true] at h3
        exact Piece.good_of_tubeOk h3.1.1.1
    have hx0 := hN _ ⟨hle, le_rfl⟩
    rw [off_last] at hx0
    have hmem : p.last k ∈ Icc (q.first (k + m)) (q.last (k + m)) := by
      rw [← hang]; exact ⟨le_rfl, first_le_last hgq _⟩
    have hoff : q.off (k + m) (p.last k) = -(q.h : ℝ) := by rw [← hang, off_first]
    have heq : X (p.last k) = Y (p.last k) := by
      refine piece_unique hgq hv hfit hmem ?_ ?_ (hX.closes _ ⟨hle, le_rfl⟩)
        (hY.closes _ ⟨le_rfl, hle'⟩)
      · rw [hoff]; exact hnear _ hx0
      · rw [hoff]
        exact fun i => (hYs i).trans (mul_le_mul_of_nonneg_right (Piece.tight_lt hgq).le
          (by simpa [Piece.wR] using (hgq.w_pos i).le))
    obtain ⟨W, hW, w1, w2⟩ := hX.join hle hle' hY heq
    refine ⟨by rw [hend]; exact hle.trans hle', hfl', W, by rw [hend]; exact hW, ?_, ?_⟩
    · rw [w1 _ ⟨le_rfl, hle⟩]
      have := hN _ ⟨le_rfl, hle⟩
      rwa [off_first] at this
    · rw [hend, w2 _ ⟨hle', le_rfl⟩]
      exact hYe

/-! ### A full turn -/

/-- **Over a full turn, the motion comes back to its start and repeats**: when the last piece of the
chain ends one turn after the first piece starts, and its end lies in the tube of the first piece,
there is one motion of the joints for all angles, continuous and with period `2π`, with closed
loops, no singular position and every limit kept. -/
theorem exists_periodic {p : Piece n} {qs : List (Piece n)} {k : ℕ} (hv : S.Real v)
    (hk : Fits p k)
    (h : chainOk S Ls p qs = true) (hj : (lastOf p qs).joins S p = true)
    (h2 : halves p qs + (if (lastOf p qs).odd = p.odd then 0 else 1) = 2) :
    ∃ X : ℝ → Fin n → ℝ, Continuous X ∧ (∀ θ, X (θ + 2 * π) = X θ) ∧
      (∀ θ, S.ClosesAt v θ (X θ) ∧ (S.jac θ (X θ)).det ≠ 0 ∧ ∀ l ∈ Ls, l.Holds θ (X θ)) ∧
      Tube.Near p.wR (p.centre (-(p.h : ℝ))) (p.tight S) (X (p.first k)) ∧
      ∀ Z : ℝ → Fin n → ℝ, Continuous Z → (∀ θ, S.ClosesAt v θ (Z θ)) →
        Z (p.first k) = X (p.first k) → ∀ θ, p.first k ≤ θ → Z θ = X θ := by
  obtain ⟨hle, hfl, X, hX, hs, he⟩ := chain_moving hv hk h
  obtain ⟨m, hm, -, hang, hnear⟩ := joins_spec hfl hj
  rw [← hm] at h2
  -- The last angle is the first one plus `2π`.
  have hend : chainEnd k p qs = p.first k + 2 * π := by
    rw [chainEnd, ← hang, Nat.add_assoc, h2]
    simp only [Piece.first, angle]
    push_cast
    ring
  have hg : p.Good S := by
    cases qs with
    | nil =>
      simp only [chainOk, Piece.ok, Bool.and_eq_true] at h
      exact Piece.good_of_tubeOk h.1
    | cons r rs =>
      simp only [chainOk, Piece.ok, Bool.and_eq_true] at h
      exact Piece.good_of_tubeOk h.1.1.1
  set α := p.first k with hα
  rw [hend] at hle hX he
  have per : ∀ θ x, S.ClosesAt v (θ + 2 * π) x ↔ S.ClosesAt v θ x := fun θ x => by
    simp only [System.ClosesAt, cos_add_two_pi, sin_add_two_pi, hv.periodic]
  have hwrap : X α = X (α + 2 * π) := by
    have hmem : α ∈ Icc (p.first k) (p.last k) := ⟨le_rfl, first_le_last hg k⟩
    refine piece_unique hg hv hk hmem ?_ ?_ (hX.closes _ ⟨le_rfl, hle⟩)
      ((per _ _).1 (hX.closes _ ⟨hle, le_rfl⟩))
    · rw [hα, off_first]
      exact fun i => (hs i).trans (mul_le_mul_of_nonneg_right (Piece.tight_lt hg).le
        (by simpa [Piece.wR] using (hg.w_pos i).le))
    · rw [hα, off_first]; exact hnear _ he
  have hp : (0 : ℝ) < 2 * π := by positivity
  have : Fact ((0 : ℝ) < 2 * π) := ⟨hp⟩
  let W : ℝ → Fin n → ℝ := fun θ => X (toIcoMod hp α θ)
  have hin : ∀ θ, toIcoMod hp α θ ∈ Ico α (α + 2 * π) := toIcoMod_mem_Ico hp α
  have hinc : ∀ θ, toIcoMod hp α θ ∈ Icc α (α + 2 * π) := fun θ => Ico_subset_Icc_self (hin θ)
  have shift : ∀ θ, ∃ z : ℤ, θ = toIcoMod hp α θ + z * (2 * π) := fun θ =>
    ⟨toIcoDiv hp α θ, by
      have := toIcoMod_add_toIcoDiv_zsmul hp α θ
      rw [zsmul_eq_mul] at this
      exact this.symm⟩
  have hcs : ∀ θ, cos θ = cos (toIcoMod hp α θ) ∧ sin θ = sin (toIcoMod hp α θ) := fun θ => by
    obtain ⟨z, hz⟩ := shift θ
    constructor
    · conv_lhs => rw [hz]
      exact cos_add_int_mul_two_pi _ _
    · conv_lhs => rw [hz]
      exact sin_add_int_mul_two_pi _ _
  have hvs : ∀ θ, v θ = v (toIcoMod hp α θ) := fun θ => by
    obtain ⟨z, hz⟩ := shift θ
    have h' : Function.Periodic v (2 * π) := hv.periodic
    conv_lhs => rw [hz]
    exact h'.int_mul z _
  have hW : Continuous W := by
    have h1 := AddCircle.liftIco_continuous (p := 2 * π) (a := α) hwrap hX.cont
    have h3 : W = (AddCircle.liftIco (2 * π) α X) ∘ (fun θ : ℝ => (θ : AddCircle (2 * π))) := by
      funext θ
      obtain ⟨z, hz⟩ := shift θ
      have h4 : (θ : AddCircle (2 * π)) = ((toIcoMod hp α θ : ℝ) : AddCircle (2 * π)) := by
        rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
          sub_zero]
      simp only [Function.comp, W, h4]
      exact (AddCircle.liftIco_coe_apply (hin θ)).symm
    rw [h3]
    exact h1.comp (AddCircle.continuous_mk' _)
  have hW0 : W α = X α := by
    have : toIcoMod hp α α = α := (toIcoMod_eq_self hp).2 ⟨le_rfl, by linarith⟩
    simp only [W, this]
  refine ⟨W, hW, fun θ => ?_, fun θ => ⟨?_, ?_, fun l hl => ?_⟩, ?_, ?_⟩
  · simp only [W, toIcoMod_add_right]
  · have := hX.closes _ (hinc θ)
    simpa only [System.ClosesAt, W, ← (hcs θ).1, ← (hcs θ).2, ← hvs θ] using this
  · have := hX.regular _ (hinc θ)
    simpa only [System.jac, W, ← (hcs θ).1, ← (hcs θ).2] using this
  · have := hX.limits _ (hinc θ) l hl
    simpa only [Limit.Holds, W, ← (hcs θ).1, ← (hcs θ).2] using this
  · rw [hW0]; exact hs
  · -- Every full turn starts with the same position.
    intro Z hZ hZc hZ0
    rw [hW0] at hZ0
    have move : ∀ (Z' : ℝ → Fin n → ℝ) (z : ℕ), Continuous Z' → (∀ θ, S.ClosesAt v θ (Z' θ)) →
        Z' (α + z * (2 * π)) = X α → ∀ η ∈ Icc α (α + 2 * π), Z' (η + z * (2 * π)) = X η := by
      intro Z' z h1 h2 h3
      refine hX.unique (fun η => Z' (η + z * (2 * π)))
        (h1.comp (by fun_prop : Continuous fun η : ℝ => η + z * (2 * π))).continuousOn
        (fun η _ => ?_) h3
      have := h2 (η + z * (2 * π))
      have h' : Function.Periodic v (2 * π) := hv.periodic
      have hve : v (η + z * (2 * π)) = v η := h'.nat_mul z η
      simpa only [System.ClosesAt, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, hve] using this
    have key : ∀ z : ℕ, Z (α + z * (2 * π)) = X α := by
      intro z
      induction z with
      | zero => simpa using hZ0
      | succ z ih =>
        have := move Z z hZ hZc ih _ ⟨hle, le_rfl⟩
        rw [← hwrap] at this
        rw [← this]
        congr 1
        push_cast
        ring
    intro θ hθ
    have hz0 : 0 ≤ toIcoDiv hp α θ := by
      by_contra hneg
      obtain ⟨h1, h2⟩ := hin θ
      have h3 := toIcoMod_add_toIcoDiv_zsmul hp α θ
      rw [zsmul_eq_mul] at h3
      have h4 : ((toIcoDiv hp α θ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega)
      nlinarith
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le hz0
    have h3 := toIcoMod_add_toIcoDiv_zsmul hp α θ
    rw [hz, zsmul_eq_mul, Int.cast_natCast] at h3
    have := move Z z hZ hZc (key z) _ (hinc θ)
    rw [h3] at this
    exact this

end Linkage

end Englib
