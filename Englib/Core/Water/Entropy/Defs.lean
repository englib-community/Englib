/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Log.Defs
public import Englib.Core.Water.Balance.Defs

/-!
# Entropy of water and steam, and the second law for turbines: definitions

The definitions of `Englib.Core.Water.Entropy` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace IF97

/-- Region 1, Table 3: `s = R (τ γ_τ - γ)`, as `Σ c (7.1 - π) ^ I` with
`c = R n (τ - 1.222) ^ (J - 1) (τ J - (τ - 1.222))`. -/
def coeffsS1 (T : Rat) : List (Rat × Nat) :=
  region1.map fun t =>
    (gasConstant * t.n * (1386 / T - 1222 / 1000) ^ (t.J - 1) *
      (1386 / T * t.J - (1386 / T - 1222 / 1000)), t.I.toNat)

/-- Region 2, Table 12 without the term `- R log π`: the ideal-gas part gives the constant
`R Σ n° τ ^ J° (J° - 1)`, the residual part `Σ c π ^ I` with `c = R n (τ - 0.5) ^ (J - 1) (τ J -
(τ - 0.5))`. -/
def coeffsS2 (T : Rat) : List (Rat × Nat) :=
  (gasConstant * (region2Ideal.map fun t => t.n * (540 / T) ^ t.J * (t.J - 1)).sum, 0) ::
    region2.map fun t =>
      (gasConstant * t.n * (540 / T - 1 / 2) ^ (t.J - 1) *
        (540 / T * t.J - (540 / T - 1 / 2)), t.I.toNat)

/-- Entropy of liquid water at a rational point: exact. -/
def rawEntropy1 (p T : Rat) : Rat := polyEvalQ (coeffsS1 T) (71 / 10 - p / (1653 / 100))

end IF97

end Englib

namespace Englib

namespace IF97

/-- Lower bound of the steam entropy, with `k` and `n` for `Core.Elementary.Log`.
Over `Rat`, the model's `entropy2Lo` (`entropy2LoQ_eq`). -/
def entropy2LoQ (p T : Rat) (k : Int) (n : Nat) : Rat :=
  polyEvalQ (coeffsS2 T) p - gasConstant * LogBounds.hiQ p k n

/-- Upper bound of the steam entropy. Over `Rat`, the model's `entropy2Hi` (`entropy2HiQ_eq`). -/
def entropy2HiQ (p T : Rat) (k : Int) (n : Nat) : Rat :=
  polyEvalQ (coeffsS2 T) p - gasConstant * LogBounds.loQ p k n

namespace Wet

/-- Lower bound of the wet steam entropy, given the bounds of `Box` and the logarithm hints `k1`
(for `pc - w`) and `k2` (for `pc + w`). Over `Rat`, the model's `entropyLo` (`entropyLoQ_eq`). -/
def entropyLoQ (T x pc w : Rat) (k2 : Int) (n : Nat) : Rat :=
  (1 - x) * (polyEvalQ (coeffsS1 T) (a1 pc) - polyLipQ (coeffsS1 T) ((a1 pc).abs + w1 w) * w1 w) +
    x * (polyEvalQ (coeffsS2 T) pc - polyLipQ (coeffsS2 T) ((pc).abs + w) * w -
      gasConstant * LogBounds.hiQ (pc + w) k2 n)

/-- Upper bound of the wet steam entropy. Over `Rat`, the model's `entropyHi` (`entropyHiQ_eq`). -/
def entropyHiQ (T x pc w : Rat) (k1 : Int) (n : Nat) : Rat :=
  (1 - x) * (polyEvalQ (coeffsS1 T) (a1 pc) + polyLipQ (coeffsS1 T) ((a1 pc).abs + w1 w) * w1 w) +
    x * (polyEvalQ (coeffsS2 T) pc + polyLipQ (coeffsS2 T) ((pc).abs + w) * w -
      gasConstant * LogBounds.loQ (pc - w) k1 n)

end Wet

end IF97

namespace SteamBalance

open IF97

/-- **Second law for a dry turbine**, exact check: the outlet entropy (lower bound) is at least the
inlet entropy (upper bound). `k` are the hints of `Core.Elementary.Log`, `n` the number of terms.
Over `Rat`, the model's `SecondLaw` (`SecondLawQ_eq`). -/
def Turbine.SecondLawQ (U : Turbine) (ki ko : Int) (n : Nat) : Prop :=
  LogBounds.OkQ U.inPressure ki ∧ LogBounds.OkQ U.outPressure ko ∧
    entropy2HiQ U.inPressure U.inTemperature ki n ≤ entropy2LoQ U.outPressure U.outTemperature ko n

instance (U : Turbine) (ki ko : Int) (n : Nat) : Decidable (U.SecondLawQ ki ko n) := by
  unfold Turbine.SecondLawQ; infer_instance

/-- **Second law for a turbine with a wet outlet**, exact check.
Over `Rat`, the model's `SecondLaw` (`SecondLawQ_eq`). -/
def WetTurbine.SecondLawQ (U : WetTurbine) (lo hi pc w : Rat) (ki k1 k2 : Int) (n : Nat) : Prop :=
  Wet.Box U.outTemperature U.outDryness lo hi pc w ∧ LogBounds.OkQ U.inPressure ki ∧
    LogBounds.OkQ (pc - w) k1 ∧ LogBounds.OkQ (pc + w) k2 ∧
    entropy2HiQ U.inPressure U.inTemperature ki n ≤
      Wet.entropyLoQ U.outTemperature U.outDryness pc w k2 n

instance (U : WetTurbine) (lo hi pc w : Rat) (ki k1 k2 : Int) (n : Nat) :
    Decidable (U.SecondLawQ lo hi pc w ki k1 k2 n) := by
  unfold WetTurbine.SecondLawQ; infer_instance

end SteamBalance

end Englib
