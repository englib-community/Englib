/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Exact bounds of logarithms: definitions

The definitions of `Englib.Core.Elementary.Log` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace LogBounds

/-- Lower bound of `log 2` (Mathlib, `Real.log_two_gt_d9`). -/
def log2lo : Rat := 6931471803 / 10000000000

/-- Upper bound of `log 2` (Mathlib, `Real.log_two_lt_d9`). -/
def log2hi : Rat := 6931471808 / 10000000000

/-- `q = 2 ^ k * m` with `m = q / 2 ^ k`; `x = 1 - m`. -/
def gap (q : Rat) (k : Int) : Rat := 1 - q / 2 ^ k

/-- `∑_{i < n} x^{i+1} / (i + 1)`. Over `Rat`, the model's `series` (`seriesQ_eq`). -/
def seriesQ (x : Rat) (n : Nat) : Rat :=
  (List.ofFn fun (j : Fin n) => (fun i : Nat => x ^ (i + 1) / (i + 1)) j).sum

/-- The remainder bound. Over `Rat`, the model's `rest` (`restQ_eq`). -/
def restQ (q : Rat) (k : Int) (n : Nat) : Rat := (gap q k).abs ^ (n + 1) / (1 - (gap q k).abs)

/-- The series converges. Over `Rat`, the model's `Ok` (`OkQ_eq`). -/
def OkQ (q : Rat) (k : Int) : Prop := 0 < q ∧ (gap q k).abs < 1

instance (q : Rat) (k : Int) : Decidable (OkQ q k) := by unfold OkQ; infer_instance

/-- **Lower bound** of `log q`. Over `Rat`, the model's `lo` (`loQ_eq`). -/
def loQ (q : Rat) (k : Int) (n : Nat) : Rat :=
  min (k * log2lo) (k * log2hi) - seriesQ (gap q k) n - restQ q k n

/-- **Upper bound** of `log q`. Over `Rat`, the model's `hi` (`hiQ_eq`). -/
def hiQ (q : Rat) (k : Int) (n : Nat) : Rat :=
  max (k * log2lo) (k * log2hi) - seriesQ (gap q k) n + restQ q k n

/-- `⌊log₂ n⌋` (`0` below 2), computed as core Lean can (Mathlib's `Nat.log 2`: `natLog2_eq`). -/
def natLog2 (n : Nat) : Nat := if 2 ≤ n then natLog2 (n / 2) + 1 else 0
termination_by n
decreasing_by omega

/-- `⌈log₂ n⌉` (`0` up to 1), computed as core Lean can (Mathlib's `Nat.clog 2`:
`natClog2_eq`). -/
def natClog2 (n : Nat) : Nat := if 1 < n then natClog2 ((n + 1) / 2) + 1 else 0
termination_by n
decreasing_by omega

/-- A good `k`: `⌊log₂ (4 q / 3)⌋`. Over `Rat`, the model's `choose` (`chooseQ_eq`). -/
def chooseQ (q : Rat) : Int :=
  let r := q * 4 / 3
  if 1 ≤ r then (natLog2 r.floor.toNat : Int) else -(natClog2 (-(-r⁻¹).floor).toNat : Int)

end LogBounds

end Englib
