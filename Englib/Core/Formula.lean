/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Defs
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Elementary.Exp
public import Englib.Core.Elementary.Trig
public import Englib.Core.Table
public import Englib.Core.Table.TwoInputs
public import Englib.Core.Table.Curve
public import Englib.Core.Table.CurveTwoInputs
public import Englib.Core.Interval
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Floor

/-!
# Formulas with uncertain inputs

A small language of formulas: inputs, fractions, `π`, `+`, `−`, `×`, `÷`, whole powers, square
roots, `exp`, `log`, `sin`, `cos`, `arctan` and `arcsin` (angles in radians), and tables read
by linear interpolation.
Each formula has an exact real value (`Formula.eval`). It also has a range
(`Formula.enclose`), computed from a range for each input. The value lies in that range for
every choice of real inputs in their ranges.

This turns any design formula into a robust check: if the enclosure lies within the limits, the
formula lies within the limits for every input value in the ranges (a strength between its low
and high value, a load between its bounds, a dimension within its tolerance).

## Main definitions

* `Formula`: the syntax.
* `Formula.eval x f`: exact real value for the inputs `x`.
* `Formula.enclose box f`: an interval, or `none` when a divisor interval contains 0, a square
  root has a negative argument, a logarithm a non-positive one, or an input is missing.
* `Formula.toR I`: the same interval seen in `ℝ`.
* `Formula.checkSplit f low high d box`: checks the limits on the whole box, and if that fails,
  cuts in two the range whose cut narrows the result most, and checks both halves, up to `d`
  times deep.

## Main statements

* `Formula.mem_enclose`: **every value lies in the enclosure**.
* `Formula.le_of_enclose`, `Formula.ge_of_enclose`: so the bounds of the enclosure bound every
  value.
* `Formula.holds_of_checkSplit`: **if every piece of a split passes, every value is within the
  limits**.

## Implementation notes

The ends are fractions, so the enclosure is computed exactly. For a square root, the ends are
fractions within `10⁻⁹` of the true roots, checked by squaring them. The enclosure can be wider
than the true range when an input appears several times (the dependency problem). A check that
fails can then be split into smaller ranges, each with its own certificate. For `sin` and `cos`,
the value at the centre of the range is computed to about `10⁻¹⁹` (`Englib.Core.Elementary.Trig`)
and the half width of the range is added: the range is tight for narrow angles only.

## Tags

interval arithmetic, robust design, tolerance, uncertainty, formula

## Summary

- Contents: formulas with uncertain inputs (`+ − × ÷`, powers, `√`, `exp`, `log`)
- Results: **every value lies in the interval the checker computes**
-/

@[expose] public section

namespace Englib

namespace Formula

/-- Exact real value of a formula for the inputs `x`. -/
noncomputable def eval (x : ℕ → ℝ) : Formula → ℝ
  | var i => x i
  | const q => q
  | add a b => eval x a + eval x b
  | sub a b => eval x a - eval x b
  | mul a b => eval x a * eval x b
  | div a b => eval x a / eval x b
  | neg a => -eval x a
  | pow a n => eval x a ^ n
  | sqrt a => Real.sqrt (eval x a)
  | exp a => Real.exp (eval x a)
  | log a => Real.log (eval x a)
  | pi => Real.pi
  | sin a => Real.sin (eval x a)
  | cos a => Real.cos (eval x a)
  | table a pts => Table.interp pts (eval x a)
  | table2 a b rows => Table2.interp rows (eval x a) (eval x b)
  | curve a pts => Curve.interp pts (eval x a)
  | curve2 a b rows => Curve2.interp rows (eval x a) (eval x b)
  | atan a => Real.arctan (eval x a)
  | asin a => Real.arcsin (eval x a)
  | minOf a b => min (eval x a) (eval x b)
  | maxOf a b => max (eval x a) (eval x b)
  | absOf a => |eval x a|

/-- A rational interval seen in `ℝ`. -/
def toR (I : Interval ℚ) : Interval ℝ := ⟨I.lo, I.hi⟩

/-- Interval of a power, by repeated products. -/
def powMul (I : Interval ℚ) : ℕ → Interval ℚ
  | 0 => Interval.const 1
  | n + 1 => Interval.mul (powMul I n) I

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `powMulQ` (over `ℚ`, in `Defs`) is `powMul`. -/
theorem powMulQ_eq (I : Interval ℚ) (a0 : ℕ) :
    powMulQ I a0 = powMul I a0 := by
  fun_induction powMulQ I a0 <;>
    simp +zetaDelta only [powMulQ, powMul, Englib.Interval.constQ_eq, Englib.Interval.mulQ_eq,
      (by ext; simp only [Englib.Interval.constQ_eq] : Englib.Interval.constQ =
        Englib.Interval.const),
      (by ext; simp only [Englib.Interval.mulQ_eq] : Englib.Interval.mulQ = Englib.Interval.mul),
      Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

/-- Interval of a power. An even power of a range that holds both signs is never below 0: it goes
from 0 to the larger power of the two ends (repeated products would give a range that dips below
0). Otherwise by repeated products. -/
def powI (I : Interval ℚ) (n : ℕ) : Interval ℚ :=
  if n % 2 = 0 ∧ I.lo < 0 ∧ 0 < I.hi then ⟨0, max (I.lo ^ n) (I.hi ^ n)⟩ else powMul I n

/-- The checker's `powIQ` (over `ℚ`, in `Defs`) is `powI`. -/
theorem powIQ_eq (I : Interval ℚ) (n : ℕ) :
    powIQ I n = powI I n := by simp only [powIQ, powI, powMulQ_eq]

/-- Interval of a quotient: needs a divisor interval that lies on one side of 0. -/
def divI (I J : Interval ℚ) : Option (Interval ℚ) :=
  if 0 < J.lo then some (Interval.div I J)
  else if J.hi < 0 then some (Interval.neg (Interval.div I (Interval.neg J)))
  else none

/-- The checker's `divIQ` (over `ℚ`, in `Defs`) is `divI`. -/
theorem divIQ_eq (I J : Interval ℚ) :
    divIQ I J = divI I J :=
  by simp only [divIQ, divI, Englib.Interval.negQ_eq, Englib.Interval.divQ_eq]

/-- Interval of an exponential (`exp` grows, so the ends give the bounds). -/
def expI (I : Interval ℚ) : Interval ℚ := ⟨ExpBounds.expLo I.lo, ExpBounds.expHi I.hi⟩

/-- The checker's `expIQ` (over `ℚ`, in `Defs`) is `expI`. -/
theorem expIQ_eq (I : Interval ℚ) :
    expIQ I = expI I :=
  by simp only [expIQ, expI, Englib.ExpBounds.expLoQ_eq, Englib.ExpBounds.expHiQ_eq]

/-- Interval of a logarithm, for a positive interval. The ends are guessed in floating point and
checked with `ExpBounds`. -/
def logI (I : Interval ℚ) : Option (Interval ℚ) :=
  if 0 < I.lo ∧ ExpBounds.expHi (logGuess I.lo (-1e-9)) ≤ I.lo ∧
      I.hi ≤ ExpBounds.expLo (logGuess I.hi 1e-9 + 1 / 10 ^ 12) then
    some ⟨logGuess I.lo (-1e-9), logGuess I.hi 1e-9 + 1 / 10 ^ 12⟩
  else none

/-- The checker's `logIQ` (over `ℚ`, in `Defs`) is `logI`. -/
theorem logIQ_eq (I : Interval ℚ) :
    logIQ I = logI I :=
  by simp only [logIQ, logI, Englib.ExpBounds.expLoQ_eq, Englib.ExpBounds.expHiQ_eq]

/-- Interval of `sin (c + h)` for `|h| ≤ r`, by `sin c cos h + cos c sin h`. It is tight near
the top and bottom of the sine wave, where the bound by the change of angle is loose. -/
def sinAt (c r : ℚ) : Interval ℚ :=
  Interval.add (Interval.mul (ball (TrigBounds.sinApprox c)) (hcos r))
    (Interval.mul (ball (TrigBounds.cosApprox c)) (hsin r))

/-- The checker's `sinAtQ` (over `ℚ`, in `Defs`) is `sinAt`. -/
theorem sinAtQ_eq (c r : ℚ) :
    sinAtQ c r = sinAt c r := by
  simp only [sinAtQ, sinAt, Englib.Interval.addQ_eq, Englib.Interval.mulQ_eq,
      Englib.TrigBounds.sinApproxQ_eq, Englib.TrigBounds.cosApproxQ_eq]

/-- Interval of `cos (c + h)` for `|h| ≤ r`, by `cos c cos h − sin c sin h`. -/
def cosAt (c r : ℚ) : Interval ℚ :=
  Interval.sub (Interval.mul (ball (TrigBounds.cosApprox c)) (hcos r))
    (Interval.mul (ball (TrigBounds.sinApprox c)) (hsin r))

/-- The checker's `cosAtQ` (over `ℚ`, in `Defs`) is `cosAt`. -/
theorem cosAtQ_eq (c r : ℚ) :
    cosAtQ c r = cosAt c r := by
  simp only [cosAtQ, cosAt, Englib.Interval.subQ_eq, Englib.Interval.mulQ_eq,
      Englib.TrigBounds.sinApproxQ_eq, Englib.TrigBounds.cosApproxQ_eq]

/-- Interval of `sin` on `I`: the overlap of `trigI` and `sinAt`, with the sine and cosine of the
centre computed once (`TrigBounds.sinCos`); equal to that overlap by definition (`sinI_eq`). -/
def sinI (I : Interval ℚ) : Interval ℚ :=
  let p := TrigBounds.sinCos (center I)
  let r := radius I
  meet (trigAt p.1 r)
    (Interval.add (Interval.mul (ball p.1) (hcos r)) (Interval.mul (ball p.2) (hsin r)))

/-- The checker's `sinIQ` (over `ℚ`, in `Defs`) is `sinI`. -/
theorem sinIQ_eq (I : Interval ℚ) :
    sinIQ I = sinI I := by
  simp only [sinIQ, sinI, Englib.Interval.addQ_eq, Englib.Interval.mulQ_eq,
      Englib.TrigBounds.sinCosQ_eq]

/-- Interval of `cos` on `I`: the overlap of `trigI` and `cosAt`, with the sine and cosine of the
centre computed once; equal to that overlap by definition (`cosI_eq`). -/
def cosI (I : Interval ℚ) : Interval ℚ :=
  let p := TrigBounds.sinCos (center I)
  let r := radius I
  meet (trigAt p.2 r)
    (Interval.sub (Interval.mul (ball p.2) (hcos r)) (Interval.mul (ball p.1) (hsin r)))

/-- The checker's `cosIQ` (over `ℚ`, in `Defs`) is `cosI`. -/
theorem cosIQ_eq (I : Interval ℚ) :
    cosIQ I = cosI I := by
  simp only [cosIQ, cosI, Englib.Interval.subQ_eq, Englib.Interval.mulQ_eq,
      Englib.TrigBounds.sinCosQ_eq]

lemma sinI_eq (I : Interval ℚ) :
    sinI I = meet (trigI TrigBounds.sinApprox I) (sinAt (center I) (radius I)) := rfl

lemma cosI_eq (I : Interval ℚ) :
    cosI I = meet (trigI TrigBounds.cosApprox I) (cosAt (center I) (radius I)) := rfl

/-- Interval of `arctan` (it grows, so the ends give the bounds). -/
def atanI (I : Interval ℚ) : Interval ℚ := ⟨TrigBounds.atanLo I.lo, TrigBounds.atanHi I.hi⟩

/-- The checker's `atanIQ` (over `ℚ`, in `Defs`) is `atanI`. -/
theorem atanIQ_eq (I : Interval ℚ) :
    atanIQ I = atanI I :=
  by simp only [atanIQ, atanI, Englib.TrigBounds.atanLoQ_eq, Englib.TrigBounds.atanHiQ_eq]

/-- Interval of `arcsin`, for a range within `[−1, 1]` (it grows, so the ends give the
bounds). -/
def asinI (I : Interval ℚ) : Option (Interval ℚ) :=
  if -1 ≤ I.lo ∧ I.hi ≤ 1 then some ⟨TrigBounds.asinLo I.lo, TrigBounds.asinHi I.hi⟩ else none

/-- The checker's `asinIQ` (over `ℚ`, in `Defs`) is `asinI`. -/
theorem asinIQ_eq (I : Interval ℚ) :
    asinIQ I = asinI I :=
  by simp only [asinIQ, asinI, Englib.TrigBounds.asinLoQ_eq, Englib.TrigBounds.asinHiQ_eq]

/-- Interval of a table read on `I`: needs sorted points that cover `I` (no reading outside the
table). -/
def tableI (pts : List (ℚ × ℚ)) (I : Interval ℚ) : Option (Interval ℚ) :=
  if Table.Sorted pts ∧ Table.covers pts I.lo I.hi = true then
    some ⟨Table.rangeLo pts I.lo I.hi, Table.rangeHi pts I.lo I.hi⟩
  else none

/-- The checker's `tableIQ` (over `ℚ`, in `Defs`) is `tableI`. -/
theorem tableIQ_eq (pts : List (ℚ × ℚ)) (I : Interval ℚ) :
    tableIQ pts I = tableI pts I := by
  simp only [tableIQ, tableI, Englib.Table.SortedQ_eq, Englib.Table.rangeLoQ_eq,
      Englib.Table.rangeHiQ_eq]

/-- Interval of a table of two inputs read on `I × J`: needs sorted rows that cover `I × J` (no
reading outside the table). -/
def table2I (rows : List (ℚ × List (ℚ × ℚ))) (I J : Interval ℚ) : Option (Interval ℚ) :=
  if Table2.Sorted rows ∧ Table2.covers rows I.lo I.hi J.lo J.hi = true then
    some ⟨Table2.rangeLo rows I.lo I.hi J.lo J.hi, Table2.rangeHi rows I.lo I.hi J.lo J.hi⟩
  else none

/-- The checker's `table2IQ` (over `ℚ`, in `Defs`) is `table2I`. -/
theorem table2IQ_eq (rows : List (ℚ × List (ℚ × ℚ))) (I J : Interval ℚ) :
    table2IQ rows I J = table2I rows I J := by
  simp only [table2IQ, table2I, Englib.Table2.SortedQ_eq, Englib.Table2.rangeLoQ_eq,
      Englib.Table2.rangeHiQ_eq]

/-- Interval of a curve table read on `I`: needs a sorted table that covers `I` (no reading
outside the table). -/
def curveI (pts : List (ℚ × ℚ × ℚ)) (I : Interval ℚ) : Option (Interval ℚ) :=
  if Curve.Sorted pts ∧ Curve.covers pts I.lo I.hi = true then
    some ⟨Curve.rangeLo pts I.lo I.hi, Curve.rangeHi pts I.lo I.hi⟩
  else none

/-- The checker's `curveIQ` (over `ℚ`, in `Defs`) is `curveI`. -/
theorem curveIQ_eq (pts : List (ℚ × ℚ × ℚ)) (I : Interval ℚ) :
    curveIQ pts I = curveI pts I := by
  simp only [curveIQ, curveI, Englib.Curve.SortedQ_eq, Englib.Curve.rangeLoQ_eq,
      Englib.Curve.rangeHiQ_eq]

/-- Interval of a two-input curve table read on `I × J`: needs sorted rows that cover `I × J`
(no reading outside the table). -/
def curve2I (rows : Curve2.Rows) (I J : Interval ℚ) : Option (Interval ℚ) :=
  if Curve2.Sorted rows ∧ Curve2.covers rows I.lo I.hi J.lo J.hi = true then
    some ⟨Curve2.vLo rows I.lo I.hi J.lo J.hi, Curve2.vHi rows I.lo I.hi J.lo J.hi⟩
  else none

/-- The checker's `curve2IQ` (over `ℚ`, in `Defs`) is `curve2I`. -/
theorem curve2IQ_eq (rows : Curve2.Rows) (I J : Interval ℚ) :
    curve2IQ rows I J = curve2I rows I J := by
  simp only [curve2IQ, curve2I, Englib.Curve2.SortedQ_eq, Englib.Curve2.vLoQ_eq,
      Englib.Curve2.vHiQ_eq]

/-- Interval enclosure of a formula, from one interval per input. -/
def enclose (box : Array (Interval ℚ)) : Formula → Option (Interval ℚ)
  | var i => box[i]?
  | const q => some (Interval.const q)
  | add a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.add I J)
    | _, _ => none
  | sub a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.sub I J)
    | _, _ => none
  | mul a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (Interval.mul I J)
    | _, _ => none
  | div a b =>
    match enclose box a, enclose box b with
    | some I, some J => divI I J
    | _, _ => none
  | neg a =>
    match enclose box a with
    | some I => some (Interval.neg I)
    | none => none
  | pow a n =>
    match enclose box a with
    | some I => some (powI I n)
    | none => none
  | sqrt a =>
    match enclose box a with
    | some I => sqrtI I
    | none => none
  | exp a =>
    match enclose box a with
    | some I => some (expI I)
    | none => none
  | log a =>
    match enclose box a with
    | some I => logI I
    | none => none
  | pi => some ⟨TrigBounds.piLo, TrigBounds.piHi⟩
  | sin a =>
    match enclose box a with
    | some I => some (sinI I)
    | none => none
  | cos a =>
    match enclose box a with
    | some I => some (cosI I)
    | none => none
  | table a pts =>
    match enclose box a with
    | some I => tableI pts I
    | none => none
  | table2 a b rows =>
    match enclose box a, enclose box b with
    | some I, some J => table2I rows I J
    | _, _ => none
  | curve a pts =>
    match enclose box a with
    | some I => curveI pts I
    | none => none
  | curve2 a b rows =>
    match enclose box a, enclose box b with
    | some I, some J => curve2I rows I J
    | _, _ => none
  | atan a =>
    match enclose box a with
    | some I => some (atanI I)
    | none => none
  | asin a =>
    match enclose box a with
    | some I => asinI I
    | none => none
  | minOf a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (minI I J)
    | _, _ => none
  | maxOf a b =>
    match enclose box a, enclose box b with
    | some I, some J => some (maxI I J)
    | _, _ => none
  | absOf a =>
    match enclose box a with
    | some I => some (absI I)
    | none => none

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `encloseQ` (over `ℚ`, in `Defs`) is `enclose`. -/
theorem encloseQ_eq (box : Array (Interval ℚ)) (a0 : Formula) :
    encloseQ box a0 = enclose box a0 := by
  fun_induction encloseQ box a0 <;>
    simp +zetaDelta only [encloseQ, enclose, divIQ_eq, expIQ_eq, logIQ_eq, sinIQ_eq, cosIQ_eq,
      atanIQ_eq, asinIQ_eq, tableIQ_eq, table2IQ_eq, curveIQ_eq, curve2IQ_eq, powIQ_eq,
      Englib.Interval.constQ_eq, Englib.Interval.addQ_eq, Englib.Interval.negQ_eq,
      Englib.Interval.subQ_eq, Englib.Interval.mulQ_eq,
      (by ext; simp only [divIQ_eq] : divIQ = divI), (by ext; simp only [expIQ_eq] : expIQ = expI),
      (by ext; simp only [logIQ_eq] : logIQ = logI), (by ext; simp only [sinIQ_eq] : sinIQ = sinI),
      (by ext; simp only [cosIQ_eq] : cosIQ = cosI),
      (by ext; simp only [atanIQ_eq] : atanIQ = atanI),
      (by ext; simp only [asinIQ_eq] : asinIQ = asinI),
      (by ext; simp only [tableIQ_eq] : tableIQ = tableI),
      (by ext; simp only [table2IQ_eq] : table2IQ = table2I),
      (by ext; simp only [curveIQ_eq] : curveIQ = curveI),
      (by ext; simp only [curve2IQ_eq] : curve2IQ = curve2I),
      (by ext; simp only [powIQ_eq] : powIQ = powI),
      (by ext; simp only [Englib.Interval.constQ_eq] : Englib.Interval.constQ =
        Englib.Interval.const),
      (by ext; simp only [Englib.Interval.addQ_eq] : Englib.Interval.addQ = Englib.Interval.add),
      (by ext; simp only [Englib.Interval.negQ_eq] : Englib.Interval.negQ = Englib.Interval.neg),
      (by ext; simp only [Englib.Interval.subQ_eq] : Englib.Interval.subQ = Englib.Interval.sub),
      (by ext; simp only [Englib.Interval.mulQ_eq] : Englib.Interval.mulQ = Englib.Interval.mul),
      Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

/-- The inputs `x` lie in the box. -/
def InBox (box : Array (Interval ℚ)) (x : ℕ → ℝ) : Prop :=
  ∀ i (h : i < box.size), Interval.Mem (x i) (toR box[i])

lemma toR_add (I J : Interval ℚ) : toR (Interval.add I J) = Interval.add (toR I) (toR J) := by
  simp [toR, Interval.add]

lemma toR_sub (I J : Interval ℚ) : toR (Interval.sub I J) = Interval.sub (toR I) (toR J) := by
  simp [toR, Interval.sub]

lemma toR_neg (I : Interval ℚ) : toR (Interval.neg I) = Interval.neg (toR I) := by
  simp [toR, Interval.neg]

lemma toR_mul (I J : Interval ℚ) : toR (Interval.mul I J) = Interval.mul (toR I) (toR J) := by
  simp [toR, Interval.mul]

lemma toR_div (I J : Interval ℚ) : toR (Interval.div I J) = Interval.div (toR I) (toR J) := by
  simp [toR, Interval.div, Interval.mul, Interval.inv]

lemma toR_const (q : ℚ) : toR (Interval.const q) = Interval.const (q : ℝ) := by
  simp [toR, Interval.const]

lemma mem_powMul {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) (n : ℕ) :
    Interval.Mem (y ^ n) (toR (powMul I n)) := by
  induction n with
  | zero =>
    rw [pow_zero, powMul, toR_const, Rat.cast_one]
    exact Interval.mem_const 1
  | succ n ih => rw [pow_succ, powMul, toR_mul]; exact Interval.mem_mul ih hy

/-- Powers stay in the power interval. -/
lemma mem_powI {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) (n : ℕ) :
    Interval.Mem (y ^ n) (toR (powI I n)) := by
  unfold powI
  split_ifs with hc
  · obtain ⟨he, -, -⟩ := hc
    have hev : Even n := Nat.even_iff.2 he
    have h1 : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
    have h2 : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
    have hy0 : 0 ≤ y ^ n := hev.pow_nonneg y
    have hab : y ^ n = |y| ^ n := (hev.pow_abs y).symm
    -- `|y|` is at most `|lo|` or at most `|hi|`.
    have hb : |y| ^ n ≤ max (((I.lo : ℚ) : ℝ) ^ n) (((I.hi : ℚ) : ℝ) ^ n) := by
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0]
        exact (pow_le_pow_left₀ h0 h2 n).trans (le_max_right _ _)
      · rw [abs_of_nonpos h0]
        have : (-y) ^ n ≤ (-((I.lo : ℚ) : ℝ)) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
        rw [hev.neg_pow, hev.neg_pow] at this
        rw [hev.neg_pow]
        exact this.trans (le_max_left _ _)
    constructor
    · change ((0 : ℚ) : ℝ) ≤ _
      simpa using hy0
    · change _ ≤ ((max (I.lo ^ n) (I.hi ^ n) : ℚ) : ℝ)
      push_cast
      rw [hab]
      exact hb
  · exact mem_powMul hy n

/-- Quotients stay in the quotient interval. -/
lemma mem_divI {x y : ℝ} {I J K : Interval ℚ} (hx : Interval.Mem x (toR I))
    (hy : Interval.Mem y (toR J)) (h : divI I J = some K) : Interval.Mem (x / y) (toR K) := by
  unfold divI at h
  split_ifs at h with h1 h2
  · cases h
    rw [toR_div]
    exact Interval.mem_div (by change (0 : ℝ) < (J.lo : ℝ); exact_mod_cast h1) hx hy
  · cases h
    rw [toR_neg, toR_div, toR_neg]
    have hn : Interval.Mem (-y) (Interval.neg (toR J)) := Interval.mem_neg hy
    have hpos : (0 : ℝ) < (Interval.neg (toR J)).lo := by
      change (0 : ℝ) < -(J.hi : ℝ)
      have : (J.hi : ℝ) < 0 := by exact_mod_cast h2
      linarith
    have := Interval.mem_neg (Interval.mem_div hpos hx hn)
    rwa [div_neg, neg_neg] at this

/-- Square roots stay in the square root interval. -/
lemma mem_sqrtI {y : ℝ} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : sqrtI I = some K) : Interval.Mem (Real.sqrt y) (toR K) := by
  unfold sqrtI at h
  split_ifs at h with hc
  cases h
  obtain ⟨h0, hl0, hl, hh0, hh⟩ := hc
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hhi : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
  have hy0 : (0 : ℝ) ≤ y := le_trans (by exact_mod_cast h0) hlo
  constructor
  · change ((sqrtLo I.lo : ℚ) : ℝ) ≤ Real.sqrt y
    rw [Real.le_sqrt (by exact_mod_cast hl0) hy0]
    exact le_trans (by exact_mod_cast hl) hlo
  · change Real.sqrt y ≤ ((sqrtHi I.hi : ℚ) : ℝ)
    rw [Real.sqrt_le_left (by exact_mod_cast hh0)]
    exact le_trans hhi (by exact_mod_cast hh)

/-- Exponentials stay in the exponential interval. -/
lemma mem_expI {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem (Real.exp y) (toR (expI I)) :=
  ⟨(ExpBounds.expLo_le I.lo).trans (Real.exp_le_exp.2 hy.1),
    (Real.exp_le_exp.2 hy.2).trans (ExpBounds.le_expHi I.hi)⟩

/-- Logarithms stay in the logarithm interval. -/
lemma mem_logI {y : ℝ} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : logI I = some K) : Interval.Mem (Real.log y) (toR K) := by
  unfold logI at h
  split_ifs at h with hc
  cases h
  obtain ⟨h0, hl, hh⟩ := hc
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hpos : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast h0
  have hle : ((I.lo : ℚ) : ℝ) ≤ ((I.hi : ℚ) : ℝ) := hlo.trans hy.2
  have hhi0 : 0 < I.hi := h0.trans_le (by exact_mod_cast hle)
  constructor
  · exact (ExpBounds.le_log h0 hl).trans (Real.log_le_log hpos hlo)
  · exact (Real.log_le_log (hpos.trans_le hlo) hy.2).trans (ExpBounds.log_le hhi0 hh)

/-- Sines and cosines stay in their interval: `g` is `sin` or `cos`, which change by at most the
change of the angle and stay in `[−1, 1]`. -/
lemma mem_trigI {g : ℝ → ℝ} (hL : ∀ a b, |g a - g b| ≤ |a - b|) (h1 : ∀ a, |g a| ≤ 1)
    {approx : ℚ → ℚ × ℚ} (hA : ∀ c : ℚ, |g c - (approx c).1| ≤ (approx c).2)
    {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem (g y) (toR (trigI approx I)) := by
  set c := center I
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hhi : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
  have hr : |y - c| ≤ ((max (I.hi - c) (c - I.lo) : ℚ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor
    · have := le_max_right ((I.hi : ℝ) - c) ((c : ℝ) - I.lo)
      linarith
    · have := le_max_left ((I.hi : ℝ) - c) ((c : ℝ) - I.lo)
      linarith
  have hd : |g y - (approx c).1| ≤ (((approx c).2 + max (I.hi - c) (c - I.lo) : ℚ) : ℝ) := by
    calc |g y - (approx c).1| ≤ |g y - g c| + |g c - (approx c).1| := abs_sub_le _ _ _
      _ ≤ |y - c| + (approx c).2 := add_le_add (hL _ _) (hA c)
      _ ≤ _ := by push_cast at hr ⊢; linarith
  have hg := abs_le.1 (h1 y)
  have hd' := abs_le.1 hd
  constructor
  · change (((max (-1) ((approx c).1 - ((approx c).2 + max (I.hi - c) (c - I.lo)))) : ℚ) : ℝ)
      ≤ g y
    push_cast at hd' ⊢
    exact max_le (by linarith) (by linarith)
  · change g y ≤ (((min 1 ((approx c).1 + ((approx c).2 + max (I.hi - c) (c - I.lo)))) : ℚ) : ℝ)
    push_cast at hd' ⊢
    exact le_min (by linarith) (by linarith)

/-- A point of an interval is within `radius` of its centre. -/
lemma abs_sub_center {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    |y - center I| ≤ (radius I : ℝ) := by
  have hlo : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have hhi : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
  simp only [radius]
  push_cast
  rw [abs_le]
  constructor
  · have := le_max_right ((I.hi : ℝ) - center I) ((center I : ℝ) - I.lo)
    linarith
  · have := le_max_left ((I.hi : ℝ) - center I) ((center I : ℝ) - I.lo)
    linarith

/-- A value in both intervals is in their overlap. -/
lemma mem_meet {y : ℝ} {I J : Interval ℚ} (h1 : Interval.Mem y (toR I))
    (h2 : Interval.Mem y (toR J)) : Interval.Mem y (toR (meet I J)) := by
  have a1 : ((I.lo : ℚ) : ℝ) ≤ y := h1.1
  have a2 : y ≤ ((I.hi : ℚ) : ℝ) := h1.2
  have b1 : ((J.lo : ℚ) : ℝ) ≤ y := h2.1
  have b2 : y ≤ ((J.hi : ℚ) : ℝ) := h2.2
  constructor
  · change ((max I.lo J.lo : ℚ) : ℝ) ≤ y
    push_cast
    exact max_le a1 b1
  · change y ≤ ((min I.hi J.hi : ℚ) : ℝ)
    push_cast
    exact le_min a2 b2

/-- A value within its error of `p.1` is in `ball p`. -/
lemma mem_ball {v : ℝ} {p : ℚ × ℚ} (h : |v - p.1| ≤ p.2) : Interval.Mem v (toR (ball p)) := by
  have := abs_le.1 h
  constructor
  · change ((p.1 - p.2 : ℚ) : ℝ) ≤ v
    push_cast
    linarith
  · change v ≤ ((p.1 + p.2 : ℚ) : ℝ)
    push_cast
    linarith

/-- `cos h` lies in `hcos r` when `|h| ≤ r`. -/
lemma mem_hcos {h : ℝ} {r : ℚ} (hr : |h| ≤ r) : Interval.Mem (Real.cos h) (toR (hcos r)) := by
  have h2 : h ^ 2 ≤ (r : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg h) hr 2
  constructor
  · change ((1 - r ^ 2 / 2 : ℚ) : ℝ) ≤ Real.cos h
    push_cast
    linarith [Real.one_sub_sq_div_two_le_cos (x := h)]
  · change Real.cos h ≤ ((1 : ℚ) : ℝ)
    push_cast
    exact Real.cos_le_one h

/-- `sin h` lies in `hsin r` when `|h| ≤ r`. -/
lemma mem_hsin {h : ℝ} {r : ℚ} (hr : |h| ≤ r) : Interval.Mem (Real.sin h) (toR (hsin r)) := by
  have := abs_le.1 ((Real.abs_sin_le_abs (x := h)).trans hr)
  constructor
  · change ((-r : ℚ) : ℝ) ≤ Real.sin h
    push_cast
    linarith
  · exact this.2

/-- **`sin y` lies in `sinAt c r` when `|y − c| ≤ r`.** -/
lemma mem_sinAt {y : ℝ} {c r : ℚ} (hr : |y - c| ≤ r) :
    Interval.Mem (Real.sin y) (toR (sinAt c r)) := by
  have e : Real.sin y = Real.sin c * Real.cos (y - c) + Real.cos c * Real.sin (y - c) := by
    rw [← Real.sin_add]; ring_nf
  rw [e, sinAt, toR_add, toR_mul, toR_mul]
  exact Interval.mem_add
    (Interval.mem_mul (mem_ball (TrigBounds.abs_sin_sub_le c)) (mem_hcos hr))
    (Interval.mem_mul (mem_ball (TrigBounds.abs_cos_sub_le c)) (mem_hsin hr))

/-- **`cos y` lies in `cosAt c r` when `|y − c| ≤ r`.** -/
lemma mem_cosAt {y : ℝ} {c r : ℚ} (hr : |y - c| ≤ r) :
    Interval.Mem (Real.cos y) (toR (cosAt c r)) := by
  have e : Real.cos y = Real.cos c * Real.cos (y - c) - Real.sin c * Real.sin (y - c) := by
    rw [← Real.cos_add]; ring_nf
  rw [e, cosAt, toR_sub, toR_mul, toR_mul]
  exact Interval.mem_sub
    (Interval.mem_mul (mem_ball (TrigBounds.abs_cos_sub_le c)) (mem_hcos hr))
    (Interval.mem_mul (mem_ball (TrigBounds.abs_sin_sub_le c)) (mem_hsin hr))

/-- Arctangents stay in the arctangent interval. -/
lemma mem_atanI {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem (Real.arctan y) (toR (atanI I)) :=
  ⟨(TrigBounds.atanLo_le I.lo).trans (Real.arctan_strictMono.monotone hy.1),
    (Real.arctan_strictMono.monotone hy.2).trans (TrigBounds.le_atanHi I.hi)⟩

/-- Arcsines stay in the arcsine interval. -/
lemma mem_asinI {y : ℝ} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : asinI I = some K) : Interval.Mem (Real.arcsin y) (toR K) := by
  unfold asinI at h
  split_ifs at h
  cases h
  exact ⟨(TrigBounds.asinLo_le I.lo).trans (Real.arcsin_le_arcsin hy.1),
    (Real.arcsin_le_arcsin hy.2).trans (TrigBounds.le_asinHi I.hi)⟩

/-- An arcsine range lies within `[−1, 1]`. -/
lemma asinI_range {I K : Interval ℚ} (h : asinI I = some K) : -1 ≤ I.lo ∧ I.hi ≤ 1 := by
  unfold asinI at h
  split_ifs at h with hc
  exact hc

/-- The points of a table that passes `tableI` are sorted. -/
lemma sorted_of_tableI {pts : List (ℚ × ℚ)} {I K : Interval ℚ} (h : tableI pts I = some K) :
    Table.Sorted pts := by
  unfold tableI at h
  split_ifs at h with hc
  exact hc.1

/-- The rows of a table that passes `table2I` are sorted. -/
lemma sorted_of_table2I {rows : List (ℚ × List (ℚ × ℚ))} {I J K : Interval ℚ}
    (h : table2I rows I J = some K) : Table2.Sorted rows := by
  unfold table2I at h
  split_ifs at h with hc
  exact hc.1

/-- A curve table that passes `curveI` is sorted. -/
lemma sorted_of_curveI {pts : List (ℚ × ℚ × ℚ)} {I K : Interval ℚ} (h : curveI pts I = some K) :
    Curve.Sorted pts := by
  unfold curveI at h
  split_ifs at h with hc
  exact hc.1

/-- A two-input curve table that passes `curve2I` is sorted. -/
lemma sorted_of_curve2I {rows : Curve2.Rows} {I J K : Interval ℚ}
    (h : curve2I rows I J = some K) : Curve2.Sorted rows := by
  unfold curve2I at h
  split_ifs at h with hc
  exact hc.1

/-- Values of a two-input curve table stay in its interval. -/
lemma mem_curve2I {u v : ℝ} {rows : Curve2.Rows} {I J K : Interval ℚ}
    (hu : Interval.Mem u (toR I)) (hv : Interval.Mem v (toR J)) (h : curve2I rows I J = some K) :
    Interval.Mem (Curve2.interp rows u v) (toR K) := by
  unfold curve2I at h
  split_ifs at h with hc
  cases h
  obtain ⟨h2, hup⟩ := Curve2.covers_spec hc.2
  exact Curve2.mem_range hc.1 h2 hup hu.1 hu.2 hv.1 hv.2

/-- Values of a table of two inputs stay in the table interval. -/
lemma mem_table2I {u v : ℝ} {rows : List (ℚ × List (ℚ × ℚ))} {I J K : Interval ℚ}
    (hu : Interval.Mem u (toR I)) (hv : Interval.Mem v (toR J)) (h : table2I rows I J = some K) :
    Interval.Mem (Table2.interp rows u v) (toR K) := by
  unfold table2I at h
  split_ifs at h with hc
  cases h
  have hf : ∀ r ∈ rows.head?, ((r.1 : ℚ) : ℝ) ≤ (J.lo : ℝ) := fun r hr => by
    exact_mod_cast Table2.first_le hc.2 r hr
  have hm := Table2.mem_range (F := ℝ) rows hc.1 hu.1 hu.2 hf hv.1 hv.2
  constructor
  · change ((Table2.rangeLo rows I.lo I.hi J.lo J.hi : ℚ) : ℝ) ≤ _
    rw [Table2.cast_rangeLo]
    exact hm.1
  · change _ ≤ ((Table2.rangeHi rows I.lo I.hi J.lo J.hi : ℚ) : ℝ)
    rw [Table2.cast_rangeHi]
    exact hm.2

/-- Table values stay in the table interval. -/
lemma mem_tableI {y : ℝ} {pts : List (ℚ × ℚ)} {I K : Interval ℚ} (hy : Interval.Mem y (toR I))
    (h : tableI pts I = some K) : Interval.Mem (Table.interp pts y) (toR K) := by
  unfold tableI at h
  split_ifs at h with hc
  cases h
  constructor
  · change ((Table.rangeLo pts I.lo I.hi : ℚ) : ℝ) ≤ _
    rw [Table.cast_rangeLo]
    exact Table.rangeLo_le hc.1 hy.1 hy.2
  · change _ ≤ ((Table.rangeHi pts I.lo I.hi : ℚ) : ℝ)
    rw [Table.cast_rangeHi]
    exact Table.le_rangeHi hc.1 hy.1 hy.2

lemma mem_curveI {y : ℝ} {pts : List (ℚ × ℚ × ℚ)} {I K : Interval ℚ}
    (hy : Interval.Mem y (toR I)) (h : curveI pts I = some K) :
    Interval.Mem (Curve.interp pts y) (toR K) := by
  unfold curveI at h
  split_ifs at h with hc
  cases h
  have hr := Curve.mem_range pts hc.1 hy.1 hy.2
  constructor
  · change ((Curve.rangeLo pts I.lo I.hi : ℚ) : ℝ) ≤ _
    rw [Curve.cast_rangeLo]
    exact hr.1
  · change _ ≤ ((Curve.rangeHi pts I.lo I.hi : ℚ) : ℝ)
    rw [Curve.cast_rangeHi]
    exact hr.2

/-- The smaller of two values stays in `minI`. -/
lemma mem_minI {u v : ℝ} {I J : Interval ℚ} (hu : Interval.Mem u (toR I))
    (hv : Interval.Mem v (toR J)) : Interval.Mem (min u v) (toR (minI I J)) := by
  constructor <;> simp only [toR, minI, Rat.cast_min]
  exacts [min_le_min hu.1 hv.1, min_le_min hu.2 hv.2]

/-- The greater of two values stays in `maxI`. -/
lemma mem_maxI {u v : ℝ} {I J : Interval ℚ} (hu : Interval.Mem u (toR I))
    (hv : Interval.Mem v (toR J)) : Interval.Mem (max u v) (toR (maxI I J)) := by
  constructor <;> simp only [toR, maxI, Rat.cast_max]
  exacts [max_le_max hu.1 hv.1, max_le_max hu.2 hv.2]

/-- `|y|` stays in `absI`. -/
lemma mem_absI {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem |y| (toR (absI I)) := by
  have h1 : ((I.lo : ℚ) : ℝ) ≤ y := hy.1
  have h2 : y ≤ ((I.hi : ℚ) : ℝ) := hy.2
  constructor <;> simp only [toR, absI, Rat.cast_max, Rat.cast_neg, Rat.cast_zero]
  · exact max_le (abs_nonneg y) (max_le (h1.trans (le_abs_self y))
      ((neg_le_neg h2).trans (neg_le_abs y)))
  · exact abs_le.2 ⟨by linarith [le_max_left (-((I.lo : ℚ) : ℝ)) ((I.hi : ℚ) : ℝ)],
      h2.trans (le_max_right _ _)⟩

/-- **Every value lies in the enclosure.** -/
theorem mem_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box f = some I → Interval.Mem (eval x f) (toR I)
  | var i, I, h => by
    simp only [enclose] at h
    rcases Array.getElem?_eq_some_iff.mp h with ⟨hi, rfl⟩
    exact hx i hi
  | const q, I, h => by
    simp only [enclose, Option.some.injEq] at h
    subst h
    rw [toR_const]
    exact Interval.mem_const _
  | add a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_add]
    exact Interval.mem_add (mem_enclose hx a ha) (mem_enclose hx b hb)
  | sub a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_sub]
    exact Interval.mem_sub (mem_enclose hx a ha) (mem_enclose hx b hb)
  | mul a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_mul]
    exact Interval.mem_mul (mem_enclose hx a ha) (mem_enclose hx b hb)
  | div a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact mem_divI (mem_enclose hx a ha) (mem_enclose hx b hb) h
  | neg a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [toR_neg]
    exact Interval.mem_neg (mem_enclose hx a ha)
  | pow a n, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_powI (mem_enclose hx a ha) n
  | sqrt a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_sqrtI (mem_enclose hx a ha) h
  | exp a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_expI (mem_enclose hx a ha)
  | log a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_logI (mem_enclose hx a ha) h
  | pi, I, h => by
    simp only [enclose, Option.some.injEq] at h
    subst h
    exact ⟨TrigBounds.piLo_lt.le, TrigBounds.lt_piHi.le⟩
  | sin a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    have hm := mem_enclose hx a ha
    rw [sinI_eq]
    exact mem_meet (mem_trigI Real.abs_sin_sub_sin_le Real.abs_sin_le_one
      TrigBounds.abs_sin_sub_le hm) (mem_sinAt (abs_sub_center hm))
  | cos a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    have hm := mem_enclose hx a ha
    rw [cosI_eq]
    exact mem_meet (mem_trigI Real.abs_cos_sub_cos_le Real.abs_cos_le_one
      TrigBounds.abs_cos_sub_le hm) (mem_cosAt (abs_sub_center hm))
  | table a pts, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_tableI (mem_enclose hx a ha) h
  | table2 a b rows, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact mem_table2I (mem_enclose hx a ha) (mem_enclose hx b hb) h
  | curve a pts, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_curveI (mem_enclose hx a ha) h
  | curve2 a b rows, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact mem_curve2I (mem_enclose hx a ha) (mem_enclose hx b hb) h
  | atan a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_atanI (mem_enclose hx a ha)
  | asin a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact mem_asinI (mem_enclose hx a ha) h
  | minOf a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_minI (mem_enclose hx a ha) (mem_enclose hx b hb)
  | maxOf a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_maxI (mem_enclose hx a ha) (mem_enclose hx b hb)
  | absOf a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    exact mem_absI (mem_enclose hx a ha)

/-- **The upper end of the enclosure bounds every value.** -/
theorem le_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : I.hi ≤ c) : eval x f ≤ c :=
  (mem_enclose hx f h).2.trans (by simp only [toR]; exact_mod_cast hc)

/-- The lower end of the enclosure bounds every value from below. -/
theorem ge_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {f : Formula}
    {I : Interval ℚ} (h : enclose box f = some I) {c : ℚ} (hc : c ≤ I.lo) : (c : ℝ) ≤ eval x f :=
  (by exact_mod_cast hc : (c : ℝ) ≤ I.lo).trans (mem_enclose hx f h).1

/-- The value `v` is within the limits (`none` means no limit). -/
def Holds (low high : Option ℚ) (v : ℝ) : Prop := (∀ l ∈ low, (l : ℝ) ≤ v) ∧ ∀ u ∈ high, v ≤ u

/-- The range of `f` on the box is within the limits. -/
def encloseOk (f : Formula) (low high : Option ℚ) (box : Array (Interval ℚ)) : Bool :=
  match enclose box f with
  | some I => decide (Within low high I)
  | none => false

/-- The checker's `encloseOkQ` (over `ℚ`, in `Defs`) is `encloseOk`. -/
theorem encloseOkQ_eq (f : Formula) (low high : Option ℚ) (box : Array (Interval ℚ)) :
    encloseOkQ f low high box = encloseOk f low high box :=
  by simp only [encloseOkQ, encloseOk, encloseQ_eq]; rfl

/-- Width of the range of `f` on a box (`none` when there is no range). -/
def widthOn (f : Formula) (box : Array (Interval ℚ)) : Option ℚ :=
  (enclose box f).map fun I => I.hi - I.lo

/-- The checker's `widthOnQ` (over `ℚ`, in `Defs`) is `widthOn`. -/
theorem widthOnQ_eq (f : Formula) (box : Array (Interval ℚ)) :
    widthOnQ f box = widthOn f box := by simp only [widthOnQ, widthOn, encloseQ_eq]

/-- Score of cutting input `i` in two: the larger width of the formula range on the two halves
(`none` when the input range is a single value or a half has no range). -/
def splitScore (f : Formula) (box : Array (Interval ℚ)) (i : ℕ) : Option ℚ :=
  match box[i]? with
  | some I =>
    if I.lo < I.hi then
      match widthOn f (box.set! i (halves I).1), widthOn f (box.set! i (halves I).2) with
      | some a, some b => some (max a b)
      | _, _ => none
    else none
  | none => none

/-- The checker's `splitScoreQ` (over `ℚ`, in `Defs`) is `splitScore`. -/
theorem splitScoreQ_eq (f : Formula) (box : Array (Interval ℚ)) (i : ℕ) :
    splitScoreQ f box i = splitScore f box i :=
  by simp only [splitScoreQ, splitScore, widthOnQ_eq]; rfl

/-- The input whose cut narrows the range of `f` most, with its score (`none` when no cut gives
a range). -/
def bestCut (f : Formula) (box : Array (Interval ℚ)) : Option (ℕ × ℚ) :=
  (List.range box.size).foldl (fun (best : Option (ℕ × ℚ)) i =>
    match splitScore f box i, best with
    | some s, some (_, b) => if s < b then some (i, s) else best
    | some s, none => some (i, s)
    | none, _ => best) none

/-- The checker's `bestCutQ` (over `ℚ`, in `Defs`) is `bestCut`. -/
theorem bestCutQ_eq (f : Formula) (box : Array (Interval ℚ)) :
    bestCutQ f box = bestCut f box :=
  by simp only [bestCutQ, bestCut, splitScoreQ_eq]; rfl

/-- For a formula without a range on the box: the part to narrow first. It is the argument (the
divisor, for a quotient) of the innermost operation that is not defined on its whole range, such
as `a` in `√a` when the range of `a` goes below 0. Only the choice of cuts depends on it. -/
def blocker (box : Array (Interval ℚ)) : Formula → Formula
  | add a b | sub a b | mul a b | div a b | minOf a b | maxOf a b =>
    if (enclose box a).isNone then blocker box a else
    if (enclose box b).isNone then blocker box b else b
  | table2 a b _ | curve2 a b _ =>
    if (enclose box a).isNone then blocker box a else
    if (enclose box b).isNone then blocker box b else add a b
  | neg a | pow a _ | sqrt a | exp a | log a | sin a | cos a | table a _ | curve a _ | atan a
  | asin a | absOf a => if (enclose box a).isNone then blocker box a else a
  | var i => var i
  | const q => const q
  | pi => pi

/-- The checker's `blockerQ` (over `ℚ`, in `Defs`) is `blocker`. -/
theorem blockerQ_eq (box : Array (Interval ℚ)) (f : Formula) :
    blockerQ box f = blocker box f := by
  induction f <;> simp only [blockerQ, blocker, encloseQ_eq, *]

/-- The input to cut: the one whose cut narrows the formula range most. When no cut gives a
range, the one whose cut narrows most the part that has to be narrowed first (`blocker`); the
widest range if there is none either. Any choice is sound; this one keeps the number of pieces
small. -/
def splitIndex (f : Formula) (box : Array (Interval ℚ)) : ℕ :=
  match bestCut f box with
  | some (i, _) => i
  | none =>
    match bestCut (blocker box f) box with
    | some (i, _) => i
    | none => widest box

/-- The checker's `splitIndexQ` (over `ℚ`, in `Defs`) is `splitIndex`. -/
theorem splitIndexQ_eq (f : Formula) (box : Array (Interval ℚ)) :
    splitIndexQ f box = splitIndex f box :=
  by simp only [splitIndexQ, splitIndex, bestCutQ_eq, blockerQ_eq]; rfl

/-- Check the limits on the box; if that fails, split the best range and check both halves,
up to `d` levels deep (at most `2ᵈ` pieces). -/
def checkSplit (f : Formula) (low high : Option ℚ) : ℕ → Array (Interval ℚ) → Bool
  | 0, box => encloseOk f low high box
  | d + 1, box =>
    encloseOk f low high box ||
      (if h : splitIndex f box < box.size then
        checkSplit f low high d (box.set (splitIndex f box) (halves box[splitIndex f box]).1 h) &&
          checkSplit f low high d (box.set (splitIndex f box) (halves box[splitIndex f box]).2 h)
      else false)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `checkSplitQ` (over `ℚ`, in `Defs`) is `checkSplit`. -/
theorem checkSplitQ_eq (f : Formula) (low high : Option ℚ) (a0 : ℕ) (a1 : Array (Interval ℚ)) :
    checkSplitQ f low high a0 a1 = checkSplit f low high a0 a1 := by
  fun_induction checkSplitQ f low high a0 a1 <;>
    simp_all [checkSplitQ, checkSplit, encloseOkQ_eq, splitIndexQ_eq,
      (by ext; simp only [encloseOkQ_eq] : encloseOkQ = encloseOk),
      (by ext; simp only [splitIndexQ_eq] : splitIndexQ = splitIndex), Rat.cast_id]

/-- A box check that passes bounds every value in the box. -/
theorem holds_of_encloseOk {f : Formula} {low high : Option ℚ} {box : Array (Interval ℚ)}
    (h : encloseOk f low high box = true) {x : ℕ → ℝ} (hx : InBox box x) :
    Holds low high (eval x f) := by
  unfold encloseOk at h
  split at h
  · rename_i I hI
    have hw := of_decide_eq_true h
    exact ⟨fun l hl => ge_of_enclose hx hI (hw.1 l hl), fun u hu => le_of_enclose hx hI (hw.2 u hu)⟩
  · exact absurd h (by simp)

/-- Changing one range to a range that still holds `x i` keeps `x` in the box. -/
lemma inBox_set {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) {i : ℕ}
    (hi : i < box.size) {J : Interval ℚ} (hJ : Interval.Mem (x i) (toR J)) :
    InBox (box.set i J hi) x := by
  intro j hj
  rw [Array.getElem_set]
  split_ifs with hij
  · subst hij
    exact hJ
  · exact hx j (by simpa using hj)

/-- Each value of a range lies in one of its halves. -/
lemma mem_halves {y : ℝ} {I : Interval ℚ} (hy : Interval.Mem y (toR I)) :
    Interval.Mem y (toR (halves I).1) ∨ Interval.Mem y (toR (halves I).2) := by
  rcases le_total y (((I.lo + I.hi) / 2 : ℚ) : ℝ) with h | h
  · exact Or.inl ⟨hy.1, h⟩
  · exact Or.inr ⟨h, hy.2⟩

/-- **If every piece of a split passes, every value in the box is within the limits.** -/
theorem holds_of_checkSplit {f : Formula} {low high : Option ℚ} :
    ∀ (d : ℕ) {box : Array (Interval ℚ)}, checkSplit f low high d box = true →
      ∀ {x : ℕ → ℝ}, InBox box x → Holds low high (eval x f)
  | 0, box, h, x, hx => holds_of_encloseOk h hx
  | d + 1, box, h, x, hx => by
    simp only [checkSplit, Bool.or_eq_true] at h
    rcases h with h | h
    · exact holds_of_encloseOk h hx
    · split_ifs at h with hw
      · simp only [Bool.and_eq_true] at h
        rcases mem_halves (hx _ hw) with hm | hm
        · exact holds_of_checkSplit d h.1 (inBox_set hx hw hm)
        · exact holds_of_checkSplit d h.2 (inBox_set hx hw hm)

end Formula

end Englib
