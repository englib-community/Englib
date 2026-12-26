/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Equations.Krawczyk.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Formula.MeanValue
public import Englib.Core.ODE.Coord
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Systems of equations: one true solution in a box (Krawczyk test)

Many engineering programs solve `n` equations `F₀ = 0, …, Fₙ₋₁ = 0` in `n` unknowns at once: the
flows of a pipe network, the voltages of a power grid, the amounts of a chemical equilibrium. The
program gives an approximate answer `c`. This module checks, with exact fractions, that a true
solution lies in a box around `c` and that it is the only one in that box. The other inputs of the
equations (parameters) may have ranges: then the claim holds for every value in them.

The test (Krawczyk's) uses a matrix `Y`, any approximate inverse of the matrix of slopes of
`F` at `c` (the program usually has it). The step `g(x) = x − Y F(x)` keeps every point of the box
in the box, and it brings any two points closer by a factor `q < 1`. Then repeating the step from
any point settles on exactly one point of the box (the contraction theorem, `ContractingWith`), and
that point solves `F = 0`. Any solution in the box is such a point, so it is the only one.

The checker shows both facts with ranges of slopes (`Formula.slope`), valid between any two points
of the box, so nothing depends on how good `c` or `Y` are: a poor guess is refused, never accepted
wrongly.

## Main definitions

* `Krawczyk.System`: the equations, the box (unknowns first, then parameters), the guess `c` and
  the matrix `Y`.
* `Krawczyk.System.check`: the test, with exact fractions.

## Main statements

* `Krawczyk.System.existsUnique`: **if the test passes, then for every value of the parameters
  in their ranges, the equations have exactly one solution in the box**, and it lies in the
  narrower ranges `K` computed by the test.

## Implementation notes

Vectors of unknowns are functions `Fin n → ℝ` with the largest-coordinate distance. A formula reads
its inputs as `ℕ → ℝ`: `pt x p` puts the unknowns `x` at inputs `0 … n − 1` and the parameters `p`
at the others. Each unknown has its own slope range, so the matrix of slopes is an `n × n` table of
ranges `S`; the test computes `M = I − Y S` and needs each row of `|M|` to add up to less than 1.

## Summary

- Contents: systems of equations solved by a program (Krawczyk test)
- Results: **if the test passes, the equations have exactly one solution in the box, for every value
  of the parameters**
-/

@[expose] public section

namespace Englib

namespace Krawczyk

namespace System

variable {sys}

end System

end Krawczyk

end Englib

namespace Englib

namespace Krawczyk

open Formula

namespace System

variable {n : Nat} (sys : System n)

variable {sys}
variable {S : Fin n → Fin n → Interval Rat} {Fc : Fin n → Interval Rat}

end System

end Krawczyk

end Englib

namespace Englib

namespace Krawczyk

namespace System

variable {sys}

end System

end Krawczyk

end Englib

namespace Englib

namespace Krawczyk

open Formula

/-! ### Sums of ranges -/

/-- The range of a sum of `n` numbers, each in its own range. -/
def isum : (n : ℕ) → (Fin n → Interval ℚ) → Interval ℚ
  | 0, _ => Interval.const 0
  | n + 1, I => Interval.add (I 0) (isum n fun j => I j.succ)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `isumQ` (over `ℚ`, in `Defs`) is `isum`. -/
theorem isumQ_eq (n : ℕ) (a1 : (Fin n → Interval ℚ)) :
    isumQ n a1 = isum n a1 := by
  fun_induction isumQ n a1 <;>
    simp +zetaDelta only [isumQ, isum, Englib.Interval.constQ_eq, Englib.Interval.addQ_eq,
      (by ext; simp only [Englib.Interval.constQ_eq] : Englib.Interval.constQ =
        Englib.Interval.const),
      (by ext; simp only [Englib.Interval.addQ_eq] : Englib.Interval.addQ = Englib.Interval.add),
      Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

/-- **A sum of numbers in their ranges lies in the range of the sum.** -/
theorem mem_isum : ∀ (n : ℕ) (I : Fin n → Interval ℚ) (a : Fin n → ℝ),
    (∀ j, Interval.Mem (a j) (toR (I j))) → Interval.Mem (∑ j, a j) (toR (isum n I))
  | 0, _, _, _ => by simp [isum, toR_const, Interval.mem_const]
  | n + 1, I, a, h => by
    rw [Fin.sum_univ_succ, isum, toR_add]
    exact Interval.mem_add (h 0) (mem_isum n _ _ fun j => h j.succ)

/-- The largest size of a number in the range `I`. -/
def mag (I : Interval ℚ) : ℚ := max |I.lo| |I.hi|

/-- The checker's `magQ` (over `ℚ`, in `Defs`) is `mag`. -/
theorem magQ_eq (I : Interval ℚ) :
    magQ I = mag I := by simp only [magQ, mag, Rat.abs_eq_abs]

lemma abs_le_mag {x : ℝ} {I : Interval ℚ} (h : Interval.Mem x (toR I)) : |x| ≤ (mag I : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  simp only [toR] at h1 h2
  simp only [mag, Rat.cast_max, Rat.cast_abs]
  rw [abs_le]
  constructor
  · have := neg_abs_le (I.lo : ℝ)
    have := le_max_left |(I.lo : ℝ)| |(I.hi : ℝ)|
    linarith
  · have := le_abs_self (I.hi : ℝ)
    have := le_max_right |(I.lo : ℝ)| |(I.hi : ℝ)|
    linarith

lemma le_maxOf_aux {n : ℕ} (r : Fin n → ℚ) :
    ∀ (l : List (Fin n)), 0 ≤ l.foldr (fun i a => max (r i) a) 0 ∧
      ∀ i ∈ l, r i ≤ l.foldr (fun i a => max (r i) a) 0
  | [] => by simp
  | j :: l => by
    obtain ⟨h0, h⟩ := le_maxOf_aux r l
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨h0.trans (le_max_right _ _), le_max_left _ _,
      fun i hi => (h i hi).trans (le_max_right _ _)⟩

lemma maxOf_nonneg (n : ℕ) (r : Fin n → ℚ) : 0 ≤ maxOf n r := (le_maxOf_aux r _).1

lemma le_maxOf (n : ℕ) (r : Fin n → ℚ) (i : Fin n) : r i ≤ maxOf n r :=
  (le_maxOf_aux r _).2 i (List.mem_finRange i)

lemma eq_of_isSomeEq {o : Option (Interval ℚ)} {J : Interval ℚ} (h : isSomeEq o J = true) :
    o = some J := by
  cases o with
  | none => simp [isSomeEq] at h
  | some I =>
    simp only [isSomeEq, Bool.and_eq_true, decide_eq_true_eq] at h
    cases I; cases J; simp_all

/-! ### The system -/

namespace System

variable {n : ℕ} (sys : System n)

/-- The box with every unknown fixed at its guess `c` (parameters keep their ranges). -/
def cbox : Array (Interval ℚ) :=
  sys.box.mapIdx fun i I => if h : i < n then Interval.const (sys.c ⟨i, h⟩) else I

/-- The checker's `cboxQ` (over `ℚ`, in `Defs`) is `cbox`. -/
theorem cboxQ_eq :
    cboxQ sys = cbox sys := by simp only [cboxQ, cbox, Englib.Interval.constQ_eq]

/-- The table `M = I − Y S`, from a table `S` of slope ranges. -/
def M (S : Fin n → Fin n → Interval ℚ) (i j : Fin n) : Interval ℚ :=
  Interval.sub (Interval.const (if i = j then 1 else 0))
    (isum n fun k => Interval.mul (Interval.const (sys.Y i k)) (S k j))

/-- The checker's `MQ` (over `ℚ`, in `Defs`) is `M`. -/
theorem MQ_eq (S : Fin n → Fin n → Interval ℚ) (i j : Fin n) :
    MQ sys S i j = M sys S i j := by
  simp only [MQ, M, isumQ_eq, Englib.Interval.constQ_eq, Englib.Interval.subQ_eq,
      Englib.Interval.mulQ_eq]

/-- The contraction factor: the largest row sum of `|M|`, with each unknown measured in units of
the width of its range. -/
def q (S : Fin n → Fin n → Interval ℚ) : ℚ :=
  maxOf n fun i => (∑ j, mag (sys.M S i j) * sys.wd j) / sys.wd i

/-- The checker's `qQ` (over `ℚ`, in `Defs`) is `q`. -/
theorem qQ_eq (S : Fin n → Fin n → Interval ℚ) :
    qQ sys S = q sys S := by simp only [qQ, q, magQ_eq, MQ_eq, Fin.sum_ofFn]

/-- The Krawczyk range of unknown `i`: `c − Y F(c) + M (X − c)`, from the ranges `Fc` of the
rows of `Y F` at `c` (each row is bounded as one formula, `combo`, so that the parameters' effects
on different equations can cancel). -/
def K (S : Fin n → Fin n → Interval ℚ) (Fc : Fin n → Interval ℚ) (i : Fin n) : Interval ℚ :=
  Interval.add
    (Interval.sub (Interval.const (sys.c i)) (Fc i))
    (isum n fun j => Interval.mul (sys.M S i j) (Interval.sub (sys.X j) (Interval.const (sys.c j))))

/-- The checker's `KQ` (over `ℚ`, in `Defs`) is `K`. -/
theorem KQ_eq (S : Fin n → Fin n → Interval ℚ) (Fc : Fin n → Interval ℚ) (i : Fin n) :
    KQ sys S Fc i = K sys S Fc i := by
  simp only [KQ, K, isumQ_eq, MQ_eq, Englib.Interval.constQ_eq, Englib.Interval.addQ_eq,
      Englib.Interval.subQ_eq, Englib.Interval.mulQ_eq]

/-- The test, for given tables `S` (slopes) and `Fc` (values at `c`): they must be what the
formulas give, `c` must lie in the box, the contraction factor must be below 1, and every range
`K` must lie within the range of its unknown. -/
def checkWith (S : Fin n → Fin n → Interval ℚ) (Fc : Fin n → Interval ℚ) : Bool :=
  decide (n ≤ sys.box.size) &&
    (List.finRange n).all (fun i =>
      ((List.finRange n).all fun j =>
        isSomeEq (slope sys.box j (sys.F i)) (S i j) && decide ((S i j).lo ≤ (S i j).hi)) &&
      isSomeEq (encloseBest sys.cbox (combo (sys.Y i) sys.F)) (Fc i) &&
      decide ((sys.X i).lo ≤ sys.c i) && decide (sys.c i ≤ (sys.X i).hi) &&
      decide ((sys.X i).lo ≤ (sys.K S Fc i).lo) && decide ((sys.K S Fc i).hi ≤ (sys.X i).hi) &&
      decide (0 < sys.wd i)) &&
    decide (sys.q S < 1)

/-- The checker's `checkWithQ` (over `ℚ`, in `Defs`) is `checkWith`. -/
theorem checkWithQ_eq (S : Fin n → Fin n → Interval ℚ) (Fc : Fin n → Interval ℚ) :
    checkWithQ sys S Fc = checkWith sys S Fc := by
  simp only [checkWithQ, checkWith, qQ_eq, cboxQ_eq, KQ_eq, Englib.Formula.slopeQ_eq,
      Englib.Formula.encloseBestQ_eq]

/-- The test: computes the slope table and the values at `c` once, then runs `checkWith`. -/
def check : Bool :=
  let Sa := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
    (slope sys.box j (sys.F i)).getD ⟨1, 0⟩
  let Fa := Array.ofFn fun i : Fin n =>
    (encloseBest sys.cbox (combo (sys.Y i) sys.F)).getD ⟨1, 0⟩
  sys.checkWith (fun i j => (Sa.getD i #[]).getD j ⟨1, 0⟩) (fun i => Fa.getD i ⟨1, 0⟩)

/-- The checker's `checkQ` (over `ℚ`, in `Defs`) is `check`. -/
theorem checkQ_eq :
    checkQ sys = check sys := by
  simp only [checkQ, check, cboxQ_eq, checkWithQ_eq, Englib.Formula.slopeQ_eq,
      Englib.Formula.encloseBestQ_eq]

/-- The tables found by `check`. -/
lemma exists_of_check (h : sys.check = true) :
    ∃ S Fc, sys.checkWith S Fc = true := ⟨_, _, h⟩

/-- What `checkWith` says, as facts. -/
structure Facts (S : Fin n → Fin n → Interval ℚ) (Fc : Fin n → Interval ℚ) : Prop where
  size : n ≤ sys.box.size
  slopes : ∀ i j : Fin n, Formula.slope sys.box j (sys.F i) = some (S i j)
  slope_le : ∀ i j : Fin n, (S i j).lo ≤ (S i j).hi
  atc : ∀ i, encloseBest sys.cbox (combo (sys.Y i) sys.F) = some (Fc i)
  c_lo : ∀ i, (sys.X i).lo ≤ sys.c i
  c_hi : ∀ i, sys.c i ≤ (sys.X i).hi
  K_lo : ∀ i, (sys.X i).lo ≤ (sys.K S Fc i).lo
  K_hi : ∀ i, (sys.K S Fc i).hi ≤ (sys.X i).hi
  q_lt : sys.q S < 1
  wd_pos : ∀ i, 0 < sys.wd i

lemma facts {S : Fin n → Fin n → Interval ℚ} {Fc : Fin n → Interval ℚ}
    (h : sys.checkWith S Fc = true) : sys.Facts S Fc := by
  simp only [checkWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at h
  obtain ⟨⟨hs, hall⟩, hq⟩ := h
  exact ⟨hs, fun i j => eq_of_isSomeEq ((hall i).1.1.1.1.1.1 j).1,
    fun i j => ((hall i).1.1.1.1.1.1 j).2, fun i => eq_of_isSomeEq (hall i).1.1.1.1.1.2,
    fun i => (hall i).1.1.1.1.2, fun i => (hall i).1.1.1.2, fun i => (hall i).1.1.2,
    fun i => (hall i).1.2, hq, fun i => (hall i).2⟩

/-! ### Points of the box -/

/-- The inputs of the formulas: unknowns `x` at `0 … n − 1`, parameters `p` at the others. -/
def pt (x : Fin n → ℝ) (p : ℕ → ℝ) : ℕ → ℝ := fun i => if h : i < n then x ⟨i, h⟩ else p i

/-- The unknowns `x` lie in their ranges. -/
def InX (x : Fin n → ℝ) : Prop := ∀ i, Interval.Mem (x i) (toR (sys.X i))

/-- The parameters `p` lie in their ranges. -/
def InP (p : ℕ → ℝ) : Prop :=
  ∀ i (hi : i < sys.box.size), n ≤ i → Interval.Mem (p i) (toR sys.box[i])

lemma X_eq {i : ℕ} (hi : i < n) (hs : n ≤ sys.box.size) :
    sys.X ⟨i, hi⟩ = sys.box[i]'(by omega) := by
  have : i < sys.box.size := by omega
  simp [X, Array.getD, this]

lemma inBox_pt (hs : n ≤ sys.box.size) {x : Fin n → ℝ} {p : ℕ → ℝ} (hx : sys.InX x)
    (hp : sys.InP p) : InBox sys.box (pt x p) := by
  intro i hi
  by_cases h : i < n
  · simp only [pt, h, ↓reduceDIte]
    rw [← sys.X_eq h hs]
    exact hx _
  · simp only [pt, h, ↓reduceDIte]
    exact hp i hi (by omega)

lemma inBox_c {p : ℕ → ℝ} (hp : sys.InP p) :
    InBox sys.cbox (pt (fun j => (sys.c j : ℝ)) p) := by
  intro i hi
  have hi' : i < sys.box.size := by simpa [cbox] using hi
  simp only [cbox, Array.getElem_mapIdx]
  by_cases h : i < n
  · simp only [pt, h, ↓reduceDIte, toR_const]
    exact Interval.mem_const _
  · simp only [pt, h, ↓reduceDIte]
    exact hp i hi' (by omega)

/-! ### Changes along the box: one unknown at a time -/

/-- The point with the unknowns of `x` below `k` and those of `y` from `k` on. -/
def mix (x y : Fin n → ℝ) (k : ℕ) : Fin n → ℝ := fun j => if j.val < k then x j else y j

lemma inX_mix {x y : Fin n → ℝ} (hx : sys.InX x) (hy : sys.InX y) (k : ℕ) :
    sys.InX (mix x y k) := by
  intro j
  unfold mix
  split_ifs
  · exact hx j
  · exact hy j

lemma pt_mix_succ (x y : Fin n → ℝ) (p : ℕ → ℝ) (j : Fin n) :
    pt (mix x y (j.val + 1)) p = Function.update (pt (mix x y j.val) p) j.val (x j) := by
  funext l
  by_cases hl : l = j.val
  · subst hl
    simp [pt, mix]
  · rw [Function.update_of_ne hl]
    simp only [pt, mix]
    split_ifs <;> first | rfl | omega

lemma update_mix_self (x y : Fin n → ℝ) (p : ℕ → ℝ) (j : Fin n) :
    Function.update (pt (mix x y j.val) p) j.val (y j) = pt (mix x y j.val) p := by
  have e : y j = pt (mix x y j.val) p j.val := by simp [pt, mix]
  rw [e, Function.update_eq_self]

variable {sys}
variable {S : Fin n → Fin n → Interval ℚ} {Fc : Fin n → Interval ℚ}

/-- **Each equation changes by slopes in its slope ranges**: between two points of the box,
`Fᵢ(x) − Fᵢ(y) = Σⱼ σⱼ (xⱼ − yⱼ)` with each `σⱼ` in the range `S i j`. -/
theorem telescope (hfa : sys.Facts S Fc) {x y : Fin n → ℝ} (hx : sys.InX x) (hy : sys.InX y)
    {p : ℕ → ℝ} (hp : sys.InP p) (i : Fin n) :
    ∃ σ : Fin n → ℝ, (∀ j, Interval.Mem (σ j) (toR (S i j))) ∧
      eval (pt x p) (sys.F i) - eval (pt y p) (sys.F i) = ∑ j, σ j * (x j - y j) := by
  have step : ∀ j : Fin n, ∃ σ, Interval.Mem σ (toR (S i j)) ∧
      eval (pt (mix x y (j.val + 1)) p) (sys.F i) - eval (pt (mix x y j.val) p) (sys.F i) =
        σ * (x j - y j) := by
    intro j
    have hb := sys.inBox_pt hfa.size (sys.inX_mix hx hy j.val) hp
    have hb' := sys.inBox_pt hfa.size (sys.inX_mix hx hy (j.val + 1)) hp
    rw [pt_mix_succ] at hb'
    have := slope_mem (x0 := pt (mix x y j.val) p) (k := j.val) (s := y j) (t := x j)
      (by rw [update_mix_self]; exact hb) hb' (sys.F i) (hfa.slopes i j)
    rwa [← pt_mix_succ, update_mix_self] at this
  choose σ hσ using step
  refine ⟨σ, fun j => (hσ j).1, ?_⟩
  have hn : mix x y n = x := by funext j; simp [mix, j.isLt]
  have h0 : mix x y 0 = y := by funext j; simp [mix]
  have tele := Finset.sum_range_sub
    (fun k => eval (pt (mix x y k) p) (sys.F i)) n
  rw [hn, h0, ← Fin.sum_univ_eq_sum_range
    (fun k => eval (pt (mix x y (k + 1)) p) (sys.F i) - eval (pt (mix x y k) p) (sys.F i))] at tele
  rw [← tele]
  exact Finset.sum_congr rfl fun j _ => (hσ j).2

/-! ### The step `g(x) = x − Y F(x)` -/

/-- Unknown `i` after the step `g(x) = x − Y F(x)`. -/
noncomputable def G (sys : System n) (x : Fin n → ℝ) (p : ℕ → ℝ) (i : Fin n) : ℝ :=
  x i - ∑ k, (sys.Y i k : ℝ) * eval (pt x p) (sys.F k)

/-- **The step changes by `M` times the change of the unknowns**: `gᵢ(x) − gᵢ(y) =
Σⱼ μⱼ (xⱼ − yⱼ)` with each `μⱼ` in the range `M i j`. -/
theorem G_sub (hfa : sys.Facts S Fc) {x y : Fin n → ℝ} (hx : sys.InX x) (hy : sys.InX y)
    {p : ℕ → ℝ} (hp : sys.InP p) (i : Fin n) :
    ∃ μ : Fin n → ℝ, (∀ j, Interval.Mem (μ j) (toR (sys.M S i j))) ∧
      sys.G x p i - sys.G y p i = ∑ j, μ j * (x j - y j) := by
  choose σ hσ using fun k => telescope hfa hx hy hp k
  refine ⟨fun j => (((if i = j then 1 else 0 : ℚ)) : ℝ) - ∑ k, (sys.Y i k : ℝ) * σ k j,
    fun j => ?_, ?_⟩
  · rw [M, toR_sub, toR_const]
    refine Interval.mem_sub (Interval.mem_const _) (mem_isum n _ _ fun k => ?_)
    rw [toR_mul, toR_const]
    exact Interval.mem_mul (Interval.mem_const _) ((hσ k).1 j)
  · have e1 : ∀ k, eval (pt x p) (sys.F k) - eval (pt y p) (sys.F k) =
        ∑ j, σ k j * (x j - y j) := fun k => (hσ k).2
    calc sys.G x p i - sys.G y p i
        = (x i - y i) - ∑ k, (sys.Y i k : ℝ) *
            (eval (pt x p) (sys.F k) - eval (pt y p) (sys.F k)) := by
          simp only [G, mul_sub, Finset.sum_sub_distrib]; ring
      _ = (x i - y i) - ∑ j, ∑ k, (sys.Y i k : ℝ) * σ k j * (x j - y j) := by
          simp_rw [e1, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]
      _ = ∑ j, ((((if i = j then 1 else 0 : ℚ)) : ℝ) - ∑ k, (sys.Y i k : ℝ) * σ k j) *
            (x j - y j) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1
          simp [apply_ite (fun q : ℚ => (q : ℝ)), ite_mul]

/-- Row `i` of `|M|`, weighted by the widths, is at most `q` times the width of unknown `i`. -/
lemma row_le (hfa : sys.Facts S Fc) (i : Fin n) :
    (∑ j, (mag (sys.M S i j) : ℝ) * sys.wd j) ≤ (sys.q S : ℝ) * sys.wd i := by
  have := le_maxOf n (fun i => (∑ j, mag (sys.M S i j) * sys.wd j) / sys.wd i) i
  have h2 : (∑ j, mag (sys.M S i j) * sys.wd j) ≤ sys.q S * sys.wd i :=
    (div_le_iff₀ (hfa.wd_pos i)).1 this
  exact_mod_cast h2

/-- The size of `Σⱼ μⱼ dⱼ`, with `μⱼ` in row `i` of `M` and each `|dⱼ|` at most `r` times the
width of unknown `j`, is at most `q r` times the width of unknown `i`. -/
lemma abs_sum_le (hfa : sys.Facts S Fc) {i : Fin n} {μ d : Fin n → ℝ}
    (hμ : ∀ j, Interval.Mem (μ j) (toR (sys.M S i j))) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ j, |d j| ≤ (sys.wd j : ℝ) * r) :
    |∑ j, μ j * d j| ≤ (sys.q S : ℝ) * sys.wd i * r := by
  calc |∑ j, μ j * d j| ≤ ∑ j, |μ j * d j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (mag (sys.M S i j) : ℝ) * ((sys.wd j : ℝ) * r) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (abs_le_mag (hμ j)) (hd j) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_le_mag (hμ j)))
    _ = (∑ j, (mag (sys.M S i j) : ℝ) * sys.wd j) * r := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (sys.q S : ℝ) * sys.wd i * r := mul_le_mul_of_nonneg_right (row_le hfa i) hr

/-! ### The step keeps the box and brings points closer -/

/-- The guess `c` as real numbers. -/
def cR (sys : System n) : Fin n → ℝ := fun j => (sys.c j : ℝ)

lemma inX_c (hfa : sys.Facts S Fc) : sys.InX sys.cR := fun i =>
  ⟨by simp only [toR, cR]; exact_mod_cast hfa.c_lo i,
    by simp only [toR, cR]; exact_mod_cast hfa.c_hi i⟩

/-- **After the step, every unknown lies in its Krawczyk range `K`.** -/
theorem G_mem_K (hfa : sys.Facts S Fc) {x : Fin n → ℝ} (hx : sys.InX x) {p : ℕ → ℝ}
    (hp : sys.InP p) (i : Fin n) : Interval.Mem (sys.G x p i) (toR (sys.K S Fc i)) := by
  obtain ⟨μ, hμ, e⟩ := G_sub hfa hx (sys.inX_c hfa) hp i
  have hG : sys.G x p i = sys.G sys.cR p i + ∑ j, μ j * (x j - sys.cR j) := by linarith
  rw [hG, K, toR_add]
  refine Interval.mem_add ?_ (mem_isum n _ _ fun j => ?_)
  · rw [toR_sub, toR_const]
    have hG : sys.G sys.cR p i = (sys.c i : ℝ) - eval (pt sys.cR p) (combo (sys.Y i) sys.F) := by
      rw [eval_combo]; rfl
    rw [hG]
    exact Interval.mem_sub (Interval.mem_const _) (mem_encloseBest (hfa.atc i) (sys.inBox_c hp))
  · rw [toR_mul, toR_sub, toR_const]
    have hcj : Interval.Mem (sys.cR j) (Interval.const ((sys.c j : ℚ) : ℝ)) :=
      Interval.mem_const _
    exact Interval.mem_mul (hμ j) (Interval.mem_sub (hx j) hcj)

lemma inX_G (hfa : sys.Facts S Fc) {x : Fin n → ℝ} (hx : sys.InX x) {p : ℕ → ℝ}
    (hp : sys.InP p) : sys.InX (fun i => sys.G x p i) := by
  intro i
  obtain ⟨h1, h2⟩ := G_mem_K hfa hx hp i
  have a : ((sys.X i).lo : ℝ) ≤ (sys.K S Fc i).lo := by exact_mod_cast hfa.K_lo i
  have b : ((sys.K S Fc i).hi : ℝ) ≤ (sys.X i).hi := by exact_mod_cast hfa.K_hi i
  simp only [toR] at h1 h2 ⊢
  exact ⟨a.trans h1, h2.trans b⟩

/-- Unknowns given in units of the widths of their ranges, back in their own units. -/
noncomputable def scale (sys : System n) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (sys.wd j : ℝ) * u j

/-- Unknowns in units of the widths of their ranges. -/
noncomputable def unscale (sys : System n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j => x j / sys.wd j

lemma wdR_pos (hfa : sys.Facts S Fc) (j : Fin n) : (0 : ℝ) < sys.wd j := by
  exact_mod_cast hfa.wd_pos j

lemma scale_unscale (hfa : sys.Facts S Fc) (x : Fin n → ℝ) : sys.scale (sys.unscale x) = x := by
  funext j
  simp only [scale, unscale]
  field_simp [(wdR_pos hfa j).ne']

lemma unscale_scale (hfa : sys.Facts S Fc) (u : Fin n → ℝ) : sys.unscale (sys.scale u) = u := by
  funext j
  simp only [scale, unscale]
  field_simp [(wdR_pos hfa j).ne']

/-- **In units of the widths, the step brings any two points of the box closer by the factor
`q`.** -/
lemma dist_step_le (hfa : sys.Facts S Fc) {u v : Fin n → ℝ} (hu : sys.InX (sys.scale u))
    (hv : sys.InX (sys.scale v)) {p : ℕ → ℝ} (hp : sys.InP p) :
    dist (sys.unscale fun i => sys.G (sys.scale u) p i)
      (sys.unscale fun i => sys.G (sys.scale v) p i) ≤ (sys.q S : ℝ) * dist u v := by
  have hq : (0 : ℝ) ≤ sys.q S := by exact_mod_cast maxOf_nonneg n _
  refine (dist_pi_le_iff (mul_nonneg hq dist_nonneg)).2 fun i => ?_
  obtain ⟨μ, hμ, e⟩ := G_sub hfa hu hv hp i
  have hw := wdR_pos hfa i
  rw [Real.dist_eq]
  simp only [unscale]
  rw [← sub_div, e, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have := abs_sum_le hfa (d := fun j => sys.scale u j - sys.scale v j) hμ dist_nonneg fun j => by
    change |(sys.wd j : ℝ) * u j - sys.wd j * v j| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (wdR_pos hfa j)]
    exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact dist_le_pi_dist u v j)
      (wdR_pos hfa j).le
  calc |∑ j, μ j * (sys.scale u j - sys.scale v j)|
      ≤ (sys.q S : ℝ) * sys.wd i * dist u v := this
    _ = (sys.q S : ℝ) * dist u v * sys.wd i := by ring

/-! ### `Y` has an inverse -/

/-- **`Y` is not singular**: `Y w = 0` only for `w = 0`. Because `I − Y S₀` (with `S₀` the low
ends of the slope ranges) shrinks every vector, `Y S₀` has an inverse, and so has `Y`. -/
theorem Y_injective (hfa : sys.Facts S Fc) {w : Fin n → ℝ}
    (hw : ∀ i, ∑ k, (sys.Y i k : ℝ) * w k = 0) : w = 0 := by
  let Yr : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => (sys.Y i k : ℝ)
  let σ0 : Fin n → Fin n → ℝ := fun k j => ((S k j).lo : ℝ)
  have hq1 : (sys.q S : ℝ) < 1 := by exact_mod_cast hfa.q_lt
  -- `Y S₀` sends only 0 to 0.
  have kernel : ∀ v : Fin n → ℝ, (Yr * Matrix.of σ0).mulVec v = 0 → v = 0 := by
    intro v hv
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; funext j; exact j.elim0
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
      (fun j => |v j| / sys.wd j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have row : ∀ i, v i = ∑ j, ((((if i = j then 1 else 0 : ℚ)) : ℝ) -
        ∑ k, (sys.Y i k : ℝ) * σ0 k j) * v j := by
      intro i
      have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.zero_apply, Yr,
        Matrix.of_apply] at hi
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      simp only [apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one, Rat.cast_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ x, ∑ k, (sys.Y i k : ℝ) * σ0 k x * v x = 0 := by
        rw [← hi]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      rw [h2]; ring
    have mem : ∀ i j, Interval.Mem ((((if i = j then 1 else 0 : ℚ)) : ℝ) -
        ∑ k, (sys.Y i k : ℝ) * σ0 k j) (toR (sys.M S i j)) := by
      intro i j
      rw [M, toR_sub, toR_const]
      refine Interval.mem_sub (Interval.mem_const _) (mem_isum n _ _ fun k => ?_)
      rw [toR_mul, toR_const]
      exact Interval.mem_mul (Interval.mem_const _)
        ⟨le_rfl, show ((S k j).lo : ℝ) ≤ (S k j).hi by exact_mod_cast hfa.slope_le k j⟩
    -- `t`: the largest size of an unknown, in units of its width.
    set t := |v m| / sys.wd m with ht
    have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) (wdR_pos hfa m).le
    have hd : ∀ j, |v j| ≤ (sys.wd j : ℝ) * t := fun j => by
      have := hm j (Finset.mem_univ _)
      rw [div_le_iff₀ (wdR_pos hfa j)] at this
      linarith
    have hvm : |v m| ≤ (sys.q S : ℝ) * sys.wd m * t := by
      conv_lhs => rw [row m]
      exact abs_sum_le hfa (mem m) ht0 hd
    have e : |v m| = (sys.wd m : ℝ) * t := by
      rw [ht]; field_simp [(wdR_pos hfa m).ne']
    have hpos : 0 < (sys.wd m : ℝ) * (1 - sys.q S) := mul_pos (wdR_pos hfa m) (by linarith)
    have h0 : t ≤ 0 := by
      by_contra h
      have := mul_pos hpos (not_le.1 h)
      nlinarith
    funext j
    have := (hd j).trans (mul_le_mul_of_nonneg_left h0 (wdR_pos hfa j).le)
    rw [mul_zero] at this
    exact abs_nonpos_iff.1 this
  have inj : Function.Injective (Yr * Matrix.of σ0).mulVec := by
    intro a b hab
    have := kernel (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self])
    exact sub_eq_zero.1 this
  have hu : IsUnit (Yr * Matrix.of σ0).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 inj)
  rw [Matrix.det_mul] at hu
  have hY : Yr.det ≠ 0 := (isUnit_of_mul_isUnit_left hu).ne_zero
  refine Matrix.eq_zero_of_mulVec_eq_zero hY ?_
  funext i
  simpa [Matrix.mulVec, dotProduct, Yr, Matrix.of_apply] using hw i

/-! ### Exactly one solution -/

/-- The box of the unknowns, in units of the widths, as a set. -/
def boxSet (sys : System n) : Set (Fin n → ℝ) := {u | sys.InX (sys.scale u)}

lemma isClosed_boxSet : IsClosed sys.boxSet := by
  have : sys.boxSet = ⋂ i, ({u : Fin n → ℝ | ((sys.X i).lo : ℝ) ≤ sys.wd i * u i} ∩
      {u | (sys.wd i : ℝ) * u i ≤ (sys.X i).hi}) := by
    ext u
    simp [boxSet, InX, Interval.Mem, toR, scale]
  rw [this]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const ((continuous_apply i).const_mul _)).inter
      (isClosed_le ((continuous_apply i).const_mul _) continuous_const)

/-- **If the test passes, then for every value of the parameters in their ranges, the equations
have exactly one solution in the box.** -/
theorem existsUnique (hfa : sys.Facts S Fc) {p : ℕ → ℝ} (hp : sys.InP p) :
    ∃! x : Fin n → ℝ, sys.InX x ∧ ∀ i, eval (pt x p) (sys.F i) = 0 := by
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x i => sys.G x p i
  -- The step in units of the widths.
  let H : (Fin n → ℝ) → (Fin n → ℝ) := fun u => sys.unscale (g (sys.scale u))
  have hq1 : (sys.q S : ℝ) < 1 := by exact_mod_cast hfa.q_lt
  have hq0 : (0 : ℝ) ≤ sys.q S := by exact_mod_cast maxOf_nonneg n _
  have maps : Set.MapsTo H sys.boxSet sys.boxSet := fun u hu => by
    change sys.InX (sys.scale (sys.unscale (g (sys.scale u))))
    rw [scale_unscale hfa]
    exact inX_G hfa hu hp
  let Kq : NNReal := ⟨(sys.q S : ℝ), hq0⟩
  have hc : ContractingWith Kq (maps.restrict H sys.boxSet sys.boxSet) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; exact hq1, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact dist_step_le hfa a.property b.property hp
  have hc0 : sys.unscale sys.cR ∈ sys.boxSet := by
    change sys.InX (sys.scale (sys.unscale sys.cR))
    rw [scale_unscale hfa]
    exact sys.inX_c hfa
  obtain ⟨u, hu, hfix, -⟩ := hc.exists_fixedPoint' isClosed_boxSet.isComplete maps hc0
    (edist_ne_top _ _)
  -- A point is a solution exactly when the step does not move it (`Y` has an inverse).
  have sol_iff : ∀ x, (g x = x ↔ ∀ i, eval (pt x p) (sys.F i) = 0) := by
    intro x
    constructor
    · intro h
      have := Y_injective hfa (w := fun k => eval (pt x p) (sys.F k)) fun i => by
        have := congrFun h i
        simp only [g, G] at this
        linarith
      exact fun i => congrFun this i
    · intro h
      funext i
      simp [g, G, h]
  have fix_iff : ∀ v, H v = v ↔ g (sys.scale v) = sys.scale v := by
    intro v
    constructor
    · intro h
      have := congrArg sys.scale h
      rwa [scale_unscale hfa] at this
    · intro h
      change sys.unscale (g (sys.scale v)) = v
      rw [h, unscale_scale hfa]
  refine ⟨sys.scale u, ⟨hu, (sol_iff _).1 ((fix_iff u).1 hfix)⟩, fun z ⟨hz, hzF⟩ => ?_⟩
  have hz' : sys.unscale z ∈ sys.boxSet := by
    change sys.InX (sys.scale (sys.unscale z))
    rwa [scale_unscale hfa]
  have hHz : H (sys.unscale z) = sys.unscale z := by
    rw [fix_iff, scale_unscale hfa]
    exact (sol_iff z).2 hzF
  have hd := dist_step_le hfa hz' hu hp
  change dist (H (sys.unscale z)) (H u) ≤ _ at hd
  rw [hHz, show H u = u from hfix] at hd
  have : dist (sys.unscale z) u = 0 := by
    have := dist_nonneg (x := sys.unscale z) (y := u)
    nlinarith
  rw [← dist_eq_zero.1 this, scale_unscale hfa]

/-- **The solution lies in the narrower ranges `K`** computed by the test. -/
theorem mem_K (hfa : sys.Facts S Fc) {p : ℕ → ℝ} (hp : sys.InP p) {x : Fin n → ℝ}
    (hx : sys.InX x) (hF : ∀ i, eval (pt x p) (sys.F i) = 0) (i : Fin n) :
    Interval.Mem (x i) (toR (sys.K S Fc i)) := by
  have := G_mem_K hfa hx hp i
  simpa [G, hF] using this

/-- **If `check` passes, then for every value of the parameters in their ranges, the equations
have exactly one solution in the box.** -/
theorem existsUnique_of_check (h : sys.check = true) {p : ℕ → ℝ} (hp : sys.InP p) :
    ∃! x : Fin n → ℝ, sys.InX x ∧ ∀ i, eval (pt x p) (sys.F i) = 0 := by
  obtain ⟨S, Fc, hw⟩ := sys.exists_of_check h
  exact existsUnique (sys.facts hw) hp

end System

end Krawczyk

end Englib
