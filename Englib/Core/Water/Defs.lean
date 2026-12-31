/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Water and steam (IAPWS-IF97, regions 1, 2 and 4): definitions

The definitions of `Englib.Core.Water` (see there for what they mean), without its theorems, so that
the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace IF97

/-- One term of a table: exponents `I`, `J` and the coefficient `0.m × 10^e`, where `m` holds the
14 digits printed in the release. -/
structure Term where
  /-- Exponent `I`. -/
  I : Int
  /-- Exponent `J`. -/
  J : Int
  /-- The 14 printed digits, with the sign. -/
  m : Int
  /-- Power of ten. -/
  e : Int

/-- The number `0.m × 10^e`, for the 14 printed digits `m`. -/
def sci (m e : Int) : Rat := m * (10 : Rat) ^ (e - 14)

/-- Coefficient of a term. -/
def Term.n (t : Term) : Rat := sci t.m t.e

/-- Specific gas constant of water, Eq. (1): 0.461526 kJ/(kg K). -/
def gasConstant : Rat := 461526 / 1000000

/-- Table 2: the 34 terms of region 1. -/
@[macro_inline] def region1 : List Term := [
  ⟨0, -2, 14632971213167, 0⟩,
  ⟨0, -1, -84548187169114, 0⟩,
  ⟨0, 0, -37563603672040, 1⟩,
  ⟨0, 1, 33855169168385, 1⟩,
  ⟨0, 2, -95791963387872, 0⟩,
  ⟨0, 3, 15772038513228, 0⟩,
  ⟨0, 4, -16616417199501, -1⟩,
  ⟨0, 5, 81214629983568, -3⟩,
  ⟨1, -9, 28319080123804, -3⟩,
  ⟨1, -7, -60706301565874, -3⟩,
  ⟨1, -1, -18990068218419, -1⟩,
  ⟨1, 0, -32529748770505, -1⟩,
  ⟨1, 1, -21841717175414, -1⟩,
  ⟨1, 3, -52838357969930, -4⟩,
  ⟨2, -3, -47184321073267, -3⟩,
  ⟨2, 0, -30001780793026, -3⟩,
  ⟨2, 1, 47661393906987, -4⟩,
  ⟨2, 3, -44141845330846, -5⟩,
  ⟨2, 17, -72694996297594, -15⟩,
  ⟨3, -4, -31679644845054, -4⟩,
  ⟨3, 0, -28270797985312, -5⟩,
  ⟨3, 6, -85205128120103, -9⟩,
  ⟨4, -5, -22425281908000, -5⟩,
  ⟨4, -2, -65171222895601, -6⟩,
  ⟨4, 10, -14341729937924, -12⟩,
  ⟨5, -8, -40516996860117, -6⟩,
  ⟨8, -11, -12734301741641, -8⟩,
  ⟨8, -6, -17424871230634, -9⟩,
  ⟨21, -29, -68762131295531, -18⟩,
  ⟨23, -31, 14478307828521, -19⟩,
  ⟨29, -38, 26335781662795, -22⟩,
  ⟨30, -39, -11947622640071, -22⟩,
  ⟨31, -40, 18228094581404, -23⟩,
  ⟨32, -41, -93537087292458, -25⟩]

/-- Table 10: the 9 terms of the ideal-gas part of region 2 (`I` is not used). -/
@[macro_inline] def region2Ideal : List Term := [
  ⟨0, 0, -96927686500217, 1⟩,
  ⟨0, 1, 10086655968018, 2⟩,
  ⟨0, -5, -56087911283020, -2⟩,
  ⟨0, -4, 71452738081455, -1⟩,
  ⟨0, -3, -40710498223928, 0⟩,
  ⟨0, -2, 14240819171444, 1⟩,
  ⟨0, -1, -43839511319450, 1⟩,
  ⟨0, 2, -28408632460772, 0⟩,
  ⟨0, 3, 21268463753307, -1⟩]

/-- Table 11: the 43 terms of the residual part of region 2. -/
@[macro_inline] def region2 : List Term := [
  ⟨1, 0, -17731742473213, -2⟩,
  ⟨1, 1, -17834862292358, -1⟩,
  ⟨1, 2, -45996013696365, -1⟩,
  ⟨1, 3, -57581259083432, -1⟩,
  ⟨1, 6, -50325278727930, -1⟩,
  ⟨2, 1, -33032641670203, -4⟩,
  ⟨2, 2, -18948987516315, -3⟩,
  ⟨2, 4, -39392777243355, -2⟩,
  ⟨2, 7, -43797295650573, -1⟩,
  ⟨2, 36, -26674547914087, -4⟩,
  ⟨3, 0, 20481737692309, -7⟩,
  ⟨3, 1, 43870667284435, -6⟩,
  ⟨3, 3, -32277677238570, -4⟩,
  ⟨3, 6, -15033924542148, -2⟩,
  ⟨3, 35, -40668253562649, -1⟩,
  ⟨4, 1, -78847309559367, -9⟩,
  ⟨4, 2, 12790717852285, -7⟩,
  ⟨4, 3, 48225372718507, -6⟩,
  ⟨5, 7, 22922076337661, -5⟩,
  ⟨6, 3, -16714766451061, -10⟩,
  ⟨6, 16, -21171472321355, -2⟩,
  ⟨6, 35, -23895741934104, 2⟩,
  ⟨7, 0, -59059564324270, -17⟩,
  ⟨7, 11, -12621808899101, -5⟩,
  ⟨7, 25, -38946842435739, -1⟩,
  ⟨8, 8, 11256211360459, -10⟩,
  ⟨8, 36, -82311340897998, 1⟩,
  ⟨9, 13, 19809712802088, -7⟩,
  ⟨10, 4, 10406965210174, -18⟩,
  ⟨10, 10, -10234747095929, -12⟩,
  ⟨10, 14, -10018179379511, -8⟩,
  ⟨16, 29, -80882908646985, -10⟩,
  ⟨16, 50, 10693031879409, 0⟩,
  ⟨18, 57, -33662250574171, 0⟩,
  ⟨20, 20, 89185845355421, -24⟩,
  ⟨20, 35, 30629316876232, -12⟩,
  ⟨20, 48, -42002467698208, -5⟩,
  ⟨21, 21, -59056029685639, -25⟩,
  ⟨22, 53, 37826947613457, -5⟩,
  ⟨23, 39, -12768608934681, -14⟩,
  ⟨24, 26, 73087610595061, -28⟩,
  ⟨24, 40, 55414715350778, -16⟩,
  ⟨24, 58, -94369707241210, -6⟩]

/-- Table 34: coefficients `n₁` to `n₁₀` of the saturation line. -/
def sat : Nat → Rat
  | 1 => sci 11670521452767 4
  | 2 => sci (-72421316703206) (6)
  | 3 => sci (-17073846940092) (2)
  | 4 => sci 12020824702470 5
  | 5 => sci (-32325550322333) (7)
  | 6 => sci 14915108613530 2
  | 7 => sci (-48232657361591) (4)
  | 8 => sci 40511340542057 6
  | 9 => sci (-23855557567849) (0)
  | 10 => sci 65017534844798 3
  | _ => 0

/-- Table 1: coefficients `n₁` to `n₅` of the boundary between regions 2 and 3. -/
def b23 : Nat → Rat
  | 1 => sci 34805185628969 3
  | 2 => sci (-11671859879975) (1)
  | 3 => sci 10192970039326 (-2)
  | 4 => sci 57254459862746 3
  | 5 => sci 13918839778870 2
  | _ => 0

/-- Derivative of the dimensionless Gibbs energy of region 1 in `π` (Table 4). -/
def gammaPi1 (p T : Rat) : Rat :=
  let a := 71 / 10 - p / (1653 / 100)
  let b := 1386 / T - 1222 / 1000
  (region1.map fun t => -t.n * t.I * a ^ (t.I - 1) * b ^ t.J).sum

/-- Derivative of the dimensionless Gibbs energy of region 1 in `τ` (Table 4). -/
def gammaTau1 (p T : Rat) : Rat :=
  let a := 71 / 10 - p / (1653 / 100)
  let b := 1386 / T - 1222 / 1000
  (region1.map fun t => t.n * a ^ t.I * t.J * b ^ (t.J - 1)).sum

/-- Volume of region 1 (Table 3) at any point. Use `volume1`, which checks the range. -/
def rawVolume1 (p T : Rat) : Rat := p / (1653 / 100) * gammaPi1 p T * gasConstant * T / (1000 * p)

/-- Enthalpy of region 1 (Table 3) at any point. Use `enthalpy1`, which checks the range. -/
def rawEnthalpy1 (p T : Rat) : Rat := 1386 / T * gammaTau1 p T * gasConstant * T

/-- Derivative in `π` of the Gibbs energy of region 2 (Tables 13 and 14). -/
def gammaPi2 (p T : Rat) : Rat :=
  1 / p + (region2.map fun t => t.n * t.I * p ^ (t.I - 1) * (540 / T - 1 / 2) ^ t.J).sum

/-- Derivative in `τ` of the Gibbs energy of region 2 (Tables 13 and 14). -/
def gammaTau2 (p T : Rat) : Rat :=
  (region2Ideal.map fun t => t.n * t.J * (540 / T) ^ (t.J - 1)).sum +
    (region2.map fun t => t.n * p ^ t.I * t.J * (540 / T - 1 / 2) ^ (t.J - 1)).sum

/-- Volume of region 2 at any point. Use `volume2`, which checks the range. -/
def rawVolume2 (p T : Rat) : Rat := p * gammaPi2 p T * gasConstant * T / (1000 * p)

/-- Enthalpy of region 2 at any point. Use `enthalpy2`, which checks the range. -/
def rawEnthalpy2 (p T : Rat) : Rat := 540 / T * gammaTau2 p T * gasConstant * T

/-- `ϑ` of Eq. (29b). -/
def theta (T : Rat) : Rat := T + sat 9 / (T - sat 10)

/-- `A` of Eq. (30). -/
def coefA (T : Rat) : Rat := theta T ^ 2 + sat 1 * theta T + sat 2

/-- `B` of Eq. (30). -/
def coefB (T : Rat) : Rat := sat 3 * theta T ^ 2 + sat 4 * theta T + sat 5

/-- `C` of Eq. (30). -/
def coefC (T : Rat) : Rat := sat 6 * theta T ^ 2 + sat 7 * theta T + sat 8

/-- `B² - 4 A C`, under the square root of Eq. (30). -/
def disc (T : Rat) : Rat := coefB T ^ 2 - 4 * coefA T * coefC T

/-- Exact conditions under which Eq. (30) is well formed and not negative. -/
def SatOk (T : Rat) : Prop := 0 ≤ disc T ∧ (coefB T < 0 ∨ coefB T ^ 2 < disc T) ∧ 0 ≤ coefC T

instance (T : Rat) : Decidable (SatOk T) := by unfold SatOk; infer_instance

/-- Pressure on the boundary between regions 2 and 3, Eq. (5), in MPa. -/
def b23Pressure (T : Rat) : Rat := b23 1 + b23 2 * T + b23 3 * T ^ 2

/-- Exact check of region 1, given a rational `b` with `b ^ 4 ≤ p`. -/
def Liquid.Check (p T b : Rat) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 62315 / 100 ∧ p ≤ 100 ∧ SatOk T ∧ 0 ≤ b ∧ b ^ 4 ≤ p ∧
    (2 * coefC T + b * coefB T ≤ 0 ∨ (2 * coefC T + b * coefB T) ^ 2 ≤ b ^ 2 * disc T)

instance (p T b : Rat) : Decidable (Liquid.Check p T b) := by unfold Liquid.Check; infer_instance

/-- Exact check of region 2, given a rational `b` with `p ≤ b ^ 4` (used only up to 623.15 K). -/
def Steam.Check (p T b : Rat) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 107315 / 100 ∧ 0 < p ∧ p ≤ 100 ∧
    (T ≤ 62315 / 100 → SatOk T ∧ 0 ≤ b ∧ p ≤ b ^ 4 ∧ 0 ≤ 2 * coefC T + b * coefB T ∧
      b ^ 2 * disc T ≤ (2 * coefC T + b * coefB T) ^ 2) ∧
    (62315 / 100 < T → T ≤ 86315 / 100 → p ≤ b23Pressure T)

instance (p T b : Rat) : Decidable (Steam.Check p T b) := by unfold Steam.Check; infer_instance

end IF97

end Englib

