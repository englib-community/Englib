/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Gas.Nasa.Defs

/-!
# Ideal gas mixtures: heat and entropy changes: definitions

The definitions of `Englib.Core.Gas.Mixture` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Gas

namespace Species

variable (g : Species)

/-- `T` lies in one of the gas's temperature ranges. -/
def Covers (T : Rat) : Prop := (g.piece T).isSome

instance (T : Rat) : Decidable (g.Covers T) := by unfold Covers; infer_instance

/-- Lower bound of `H/R` of the gas at `T`, from the first range holding `T`; `0`
outside every range. The model's `hRLo` (`hRLoQ_eq`); written by hand. -/
def hRLoQ (T : Rat) : Rat :=
  match g.piece T with | some c => c.hRLoQ T | none => 0

/-- Upper bound of `H/R` of the gas at `T`, from the first range holding `T`; `0`
outside every range. The model's `hRHi` (`hRHiQ_eq`); written by hand. -/
def hRHiQ (T : Rat) : Rat :=
  match g.piece T with | some c => c.hRHiQ T | none => 0

/-- Lower bound of `S°/R` of the gas at `T`, from the first range holding `T`; `0`
outside every range. The model's `sRLo` (`sRLoQ_eq`); written by hand. -/
def sRLoQ (T : Rat) : Rat :=
  match g.piece T with | some c => c.sRLoQ T | none => 0

/-- Upper bound of `S°/R` of the gas at `T`, from the first range holding `T`; `0`
outside every range. The model's `sRHi` (`sRHiQ_eq`); written by hand. -/
def sRHiQ (T : Rat) : Rat :=
  match g.piece T with | some c => c.sRHiQ T | none => 0

end Species

/-- Lower bound of the enthalpy `Σ nᵢ Hᵢ(T)/R` of the amounts `m`. The model's `hmixLo`
(`hmixLoQ_eq`); written by hand. -/
def hmixLoQ (m : List (Species × Rat)) (T : Rat) : Rat := (m.map fun p => p.2 * p.1.hRLoQ T).sum

/-- Upper bound of the enthalpy of the amounts `m`. The model's `hmixHi` (`hmixHiQ_eq`); written
by hand. -/
def hmixHiQ (m : List (Species × Rat)) (T : Rat) : Rat := (m.map fun p => p.2 * p.1.hRHiQ T).sum

/-- Lower bound of `ΔH/R` of the mixture `m` from `T1` to `T2`. The model's `dhLo` (`dhLoQ_eq`);
written by hand. -/
def dhLoQ (m : List (Species × Rat)) (T1 T2 : Rat) : Rat :=
  (m.map fun p => p.2 * (p.1.hRLoQ T2 - p.1.hRHiQ T1)).sum

/-- Upper bound of `ΔH/R` of the mixture `m` from `T1` to `T2`. The model's `dhHi` (`dhHiQ_eq`);
written by hand. -/
def dhHiQ (m : List (Species × Rat)) (T1 T2 : Rat) : Rat :=
  (m.map fun p => p.2 * (p.1.hRHiQ T2 - p.1.hRLoQ T1)).sum

/-- Lower bound of the logarithm of the pressure ratio `p2 / p1`. The model's `logRatioLo`
(`logRatioLoQ_eq`); written by hand. -/
def logRatioLoQ (p1 p2 : Rat) : Rat :=
  LogBounds.loQ (p2 / p1) (LogBounds.chooseQ (p2 / p1)) Nasa7.logTerms

/-- Upper bound of the logarithm of the pressure ratio `p2 / p1`. The model's `logRatioHi`
(`logRatioHiQ_eq`); written by hand. -/
def logRatioHiQ (p1 p2 : Rat) : Rat :=
  LogBounds.hiQ (p2 / p1) (LogBounds.chooseQ (p2 / p1)) Nasa7.logTerms

/-- Lower bound of `ΔS/R` of the mixture `m` from `(T1, p1)` to `(T2, p2)`. The model's `dsLo`
(`dsLoQ_eq`); written by hand. -/
def dsLoQ (m : List (Species × Rat)) (T1 T2 p1 p2 : Rat) : Rat :=
  (m.map fun p => p.2 * (p.1.sRLoQ T2 - p.1.sRHiQ T1)).sum - logRatioHiQ p1 p2

/-- Upper bound of `ΔS/R` of the mixture `m` from `(T1, p1)` to `(T2, p2)`. The model's `dsHi`
(`dsHiQ_eq`); written by hand. -/
def dsHiQ (m : List (Species × Rat)) (T1 T2 p1 p2 : Rat) : Rat :=
  (m.map fun p => p.2 * (p.1.sRHiQ T2 - p.1.sRLoQ T1)).sum - logRatioLoQ p1 p2

end Gas

end Englib

