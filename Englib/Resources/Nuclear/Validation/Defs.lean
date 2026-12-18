/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity
public import Englib.Resources.Nuclear.CriticalitySafety.Defs

/-!
# Validation of a code against benchmark experiments: definitions

The definitions of `Englib.Resources.Nuclear.Validation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- A critical or subcritical experiment and its calculation. -/
structure Benchmark where
  /-- Measured `k_eff`. -/
  measured : Rat
  /-- Bound of the measurement error. -/
  uncertainty : Rat
  /-- Calculated `k_eff`. -/
  calculated : Rat
  /-- Parameters of the experiment that define the range of validity. -/
  parameters : Validity.Point

/-- A calculation tool: program and nuclear data, with versions. -/
structure Code where
  /-- Program and version. -/
  program : String
  /-- Nuclear data library. -/
  library : String
  deriving DecidableEq, Repr

/-- A code with its benchmarks. -/
structure ValidatedCode where
  /-- The tool. -/
  code : Code
  /-- The experiments calculated with it. -/
  benchmarks : List Benchmark

end Nuclear

end Englib

namespace Englib

namespace Nuclear

/-- Bound of the code error on this benchmark. Over `Rat`, the model's `bound` (`boundQ_eq`). -/
def Benchmark.boundQ (b : Benchmark) : Rat := (b.calculated - b.measured).abs + b.uncertainty

/-- Largest bound over the benchmarks (`0` without any). Over `Rat`, the model's `worstBias`
(`worstBiasQ_eq`). -/
def worstBiasQ (l : List Benchmark) : Rat := l.foldr (fun b m => max b.boundQ m) 0

end Nuclear

end Englib
