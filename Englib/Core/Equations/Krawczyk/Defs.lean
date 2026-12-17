/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.MeanValue.Defs
public import Englib.Core.ODE.Coord.Defs

/-!
# Systems of equations: one true solution in a box (Krawczyk test): definitions

The definitions of `Englib.Core.Equations.Krawczyk` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Krawczyk

/-- The largest of `n` numbers, and 0. -/
def maxOf (n : Nat) (r : Fin n → Rat) : Rat := (List.finRange n).foldr (fun i a => max (r i) a) 0

namespace System

variable {sys}

end System

end Krawczyk

end Englib

namespace Englib

namespace Krawczyk

open Formula

/-- `o` is `some J` (a test with exact fractions). -/
def isSomeEq : Option (Interval Rat) → Interval Rat → Bool
  | some I, J => decide (I.lo = J.lo) && decide (I.hi = J.hi)
  | none, _ => false

/-- A system of `n` equations `F i = 0` in the unknowns `0 … n − 1`. `box` gives the ranges of
the unknowns (its first `n` entries) and of the parameters (the others). `c` is the program's
approximate solution, and `Y` an approximate inverse of the slope matrix at `c` (any matrix may be
given: a poor one makes the test fail, never pass wrongly). -/
structure System (n : Nat) where
  /-- The equations: `F i = 0`. -/
  F : Fin n → Formula
  /-- Ranges of the unknowns, then of the parameters. -/
  box : Array (Interval Rat)
  /-- The approximate solution. -/
  c : Fin n → Rat
  /-- An approximate inverse of the slope matrix at `c`. -/
  Y : Fin n → Fin n → Rat

namespace System

variable {n : Nat} (sys : System n)

/-- The range of unknown `i`. -/
def X (i : Fin n) : Interval Rat := sys.box.getD i ⟨0, 0⟩

/-- The width of the range of unknown `i`. Each unknown is measured in units of this width, so
the test does not depend on the units of the unknowns (metres, cubic metres per second, ...). -/
def wd (i : Fin n) : Rat := (sys.X i).hi - (sys.X i).lo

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

/-- The range of a sum of `n` numbers, each in its own range.
Over `Rat`, the model's `isum` (`isumQ_eq`). -/
def isumQ : (n : Nat) → (Fin n → Interval Rat) → Interval Rat
  | 0, _ => Interval.constQ 0
  | n + 1, I => Interval.addQ (I 0) (isumQ n fun j => I j.succ)

/-- The largest size of a number in the range `I`. Over `Rat`, the model's `mag` (`magQ_eq`). -/
def magQ (I : Interval Rat) : Rat := max (I.lo).abs (I.hi).abs

namespace System

variable {n : Nat} (sys : System n)

/-- The box with every unknown fixed at its guess `c` (parameters keep their ranges).
Over `Rat`, the model's `cbox` (`cboxQ_eq`). -/
def cboxQ : Array (Interval Rat) :=
  sys.box.mapIdx fun i I => if h : i < n then Interval.constQ (sys.c ⟨i, h⟩) else I

/-- The table `M = I − Y S`, from a table `S` of slope ranges.
Over `Rat`, the model's `M` (`MQ_eq`). -/
def MQ (S : Fin n → Fin n → Interval Rat) (i j : Fin n) : Interval Rat :=
  Interval.subQ (Interval.constQ (if i = j then 1 else 0))
    (isumQ n fun k => Interval.mulQ (Interval.constQ (sys.Y i k)) (S k j))

/-- The contraction factor: the largest row sum of `|M|`, with each unknown measured in units of
the width of its range. Over `Rat`, the model's `q` (`qQ_eq`). -/
def qQ (S : Fin n → Fin n → Interval Rat) : Rat :=
  maxOf n fun i => ((List.ofFn fun j => magQ (sys.MQ S i j) * sys.wd j).sum) / sys.wd i

/-- The Krawczyk range of unknown `i`: `c − Y F(c) + M (X − c)`, from the ranges `Fc` of the
rows of `Y F` at `c` (each row is bounded as one formula, `combo`, so that the parameters' effects
on different equations can cancel). Over `Rat`, the model's `K` (`KQ_eq`). -/
def KQ (S : Fin n → Fin n → Interval Rat) (Fc : Fin n → Interval Rat) (i : Fin n) : Interval Rat :=
  Interval.addQ
    (Interval.subQ (Interval.constQ (sys.c i)) (Fc i))
    (isumQ n fun j => Interval.mulQ (sys.MQ S i j) (Interval.subQ (sys.X j) (Interval.constQ
        (sys.c j))))

/-- The test, for given tables `S` (slopes) and `Fc` (values at `c`): they must be what the
formulas give, `c` must lie in the box, the contraction factor must be below 1, and every range
`K` must lie within the range of its unknown.
Over `Rat`, the model's `checkWith` (`checkWithQ_eq`). -/
def checkWithQ (S : Fin n → Fin n → Interval Rat) (Fc : Fin n → Interval Rat) : Bool :=
  decide (n ≤ sys.box.size) &&
    (List.finRange n).all (fun i =>
      ((List.finRange n).all fun j =>
        isSomeEq (slopeQ sys.box j (sys.F i)) (S i j) && decide ((S i j).lo ≤ (S i j).hi)) &&
      isSomeEq (encloseBestQ sys.cboxQ (combo (sys.Y i) sys.F)) (Fc i) &&
      decide ((sys.X i).lo ≤ sys.c i) && decide (sys.c i ≤ (sys.X i).hi) &&
      decide ((sys.X i).lo ≤ (sys.KQ S Fc i).lo) && decide ((sys.KQ S Fc i).hi ≤ (sys.X i).hi) &&
      decide (0 < sys.wd i)) &&
    decide (sys.qQ S < 1)

/-- The test: computes the slope table and the values at `c` once, then runs `checkWith`.
Over `Rat`, the model's `check` (`checkQ_eq`). -/
def checkQ : Bool :=
  let Sa := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
    (slopeQ sys.box j (sys.F i)).getD ⟨1, 0⟩
  let Fa := Array.ofFn fun i : Fin n =>
    (encloseBestQ sys.cboxQ (combo (sys.Y i) sys.F)).getD ⟨1, 0⟩
  sys.checkWithQ (fun i j => (Sa.getD i #[]).getD j ⟨1, 0⟩) (fun i => Fa.getD i ⟨1, 0⟩)

variable {sys}
variable {S : Fin n → Fin n → Interval Rat} {Fc : Fin n → Interval Rat}

end System

end Krawczyk

end Englib
