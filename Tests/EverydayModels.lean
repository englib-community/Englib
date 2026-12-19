/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Everyday models

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Everyday models -/

-- 10 modules of 45 V on a cold day under a 1000 V inverter limit: 22 fit, 23 do not.
example : Photovoltaic.maxSeries 1000 45 = 22 := by decide +kernel

-- A 12-bit converter over 4.096 V: 1 mV steps.
example : Quantizer.lsb (4096 / 1000) 12 = 1 / 1000 := by norm_num [Quantizer.lsb]

-- A part 120 mm high in 0.2 mm layers: 600 layers.
example : Additive.layers 120 (2 / 10) = 600 := by decide +kernel

-- Boxes of 10 kg with a strength of 300 kg and a safety factor of 3: a stack of 11.
example : Packaging.maxStack 300 3 10 = 11 := by decide +kernel

-- Methane CH₄ needs 2 moles of O₂.
example : Combustion.oxygen (1 : ℚ) 4 0 = 2 := by norm_num [Combustion.oxygen]

-- The prismoidal formula and the integral agree for a cut with areas 10, 14, 22 m² over 20 m.
example : Earthwork.prismoidal (20 : ℚ) 10 14 22 = 20 * (10 + 4 * 14 + 22) / 6 := rfl

-- A camp of 1000 people with 250 people per tap needs 4 taps.
example : WaterSupply.taps 1000 250 = 4 := by decide +kernel

-- A 20-year bond paying 5 % at a 5 % yield is worth its face value.
example : Bond.price ((5 / 100) * 1000 : ℚ) 1000 (5 / 100) 20 = 1000 :=
  Bond.price_par (by norm_num) 20

-- A window of 21 frames keeps a link with a = 10 fully busy.
example : Window.utilization (21 : ℚ) 10 = 1 := by norm_num [Window.utilization]

-- One erlang of traffic on two lines: one call in five is blocked (Erlang B tables: 0.2).
example : ErlangB.blocking (1 : ℚ) 2 = 1 / 5 := by norm_num [ErlangB.blocking]

-- A duct box and a beam box that touch on all three axes clash; moved 1 m up, they do not.
example :
    let duct : Clash.Box ℚ := ⟨![0, 0, 3], ![10, 1/2, 7/2]⟩
    let beam : Clash.Box ℚ := ⟨![4, 0, 13/4], ![5, 8, 4]⟩
    let beamUp : Clash.Box ℚ := ⟨![4, 0, 17/4], ![5, 8, 5]⟩
    Clash.Overlap duct beam ∧ ¬ Clash.Overlap duct beamUp := by
  decide +kernel

-- A 1 m square has twice its area equal to 2 by the shoelace formula.
example : Shoelace.twiceArea (n := 4) (![0, 1, 1, 0] : Fin 4 → ℚ) ![0, 0, 1, 1] = 2 := by
  decide +kernel

-- The guard opens while the motor runs: the next scan stops it.
example : (Interlock.step ⟨true, true⟩ ⟨false, false, false⟩).running = false := rfl

-- A 3 m floor-to-floor height with risers of at most 18 cm needs 17 risers.
example : Stair.risers 3 (18 / 100) = 17 := by
  unfold Stair.risers
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num

-- 40 % availability, 90 % performance, 95 % quality: OEE is 34.2 %.
example : OEE.oee (4 / 10 : ℚ) (9 / 10) (95 / 100) = 342 / 1000 := by norm_num [OEE.oee]

-- Fixed cost 12000, price 50, variable cost 20: break-even at 400 units.
example : BreakEven.quantity (50 : ℚ) 20 12000 = 400 := by norm_num [BreakEven.quantity]

-- 20 tex yarn is 180 denier.
example : Yarn.denier (20 : ℚ) 1000 = 9 * Yarn.tex 20 1000 := Yarn.denier_eq _ _

-- Grain of 1000 kg at 20 % moisture dried to 14 %: 1000 × 0.06 / 0.86 = 3000/43 kg of water.
example : Drying.removed (1000 : ℚ) (20 / 100) (14 / 100) = 3000 / 43 := by
  norm_num [Drying.removed, Drying.dried]

-- PERT estimate of 2, 4 and 12 days: (2 + 16 + 12) / 6 = 5 days.
example : Estimate.mean (2 : ℚ) 4 12 = 5 := by norm_num [Estimate.mean, Estimate.modeWeight]

-- A lagoon with k = 0.2 per day and 10 days of detention cuts 90 mg/L to 30 mg/L.
example : Lagoon.out (90 : ℚ) (2 / 10) 10 = 30 := by norm_num [Lagoon.out]

-- A bridge of 120, 120, 350, 350 Ω is balanced.
example : Wheatstone.out (5 : ℚ) 120 120 350 350 = 0 := by norm_num [Wheatstone.out]

-- 6 decimal reductions leave 1 of a million spores.
example : Sterilization.survivors (1000000 : ℚ) 6 = 1 := by norm_num [Sterilization.survivors]

-- A sensor reads 4 at 0 °C and 20 at 100 °C: a reading of 12 is 50 °C.
example : Calibration.value (4 : ℚ) 0 20 100 12 = 50 := by norm_num [Calibration.value]

-- Porosity 0.4 gives the void ratio 2/3.
example : Packing.voidRatio (4 / 10 : ℚ) = 2 / 3 := by norm_num [Packing.voidRatio]

-- 20 km at 10 km/h against a current of 2 km/h takes 2.5 h.
example : Passage.time (20 : ℚ) 10 (-2) = 5 / 2 := by norm_num [Passage.time]

-- K u = f with K = [4 1; 1 4], f = (5, 5). A solver answers (0.99, 1). With R the inverse of the
-- diagonal, the rows of 1 − R K add up to 1/4 and R (f − K v) is at most 1/100: the answer is
-- within (1/100) / (3/4) = 1/75 of the exact solution.
example (u : Fin 2 → ℚ) (hu : Matrix.mulVec !![(4 : ℚ), 1; 1, 4] u = ![5, 5]) (i : Fin 2) :
    |u i - ![99 / 100, 1] i| ≤ 1 / 75 := by
  have h := VerifiedSolve.error_bound (R := !![1 / 4, 0; 0, 1 / 4]) (q := 1 / 4) (ρ := 1 / 100)
    (v := ![99 / 100, 1])
    (by
      intro i
      fin_cases i <;> simp [Matrix.one_apply, Fin.sum_univ_two])
    (by norm_num) hu
    (by
      intro i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num) i
  convert h using 1
  norm_num

-- One bar of capacity 10 holding the load p = 1: the load factor 10 is static, and stretching
-- the bar is a mechanism with factor 10, so the collapse factor is exactly 10.
example : LimitAnalysis.Static !![(1 : ℚ)] ![10] ![1] 10 ![10] := by
  refine ⟨?_, fun k => ?_⟩
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  · fin_cases k
    simp

example : LimitAnalysis.dissipation !![(1 : ℚ)] ![10] ![1] / dotProduct ![(1 : ℚ)] ![1] = 10 := by
  simp [LimitAnalysis.dissipation, Matrix.vecMul, dotProduct]

-- Dead load 40 (factor 1 to 1.35) and live load −10 (factor 0 to 1.5): the worst sum is 54.
example : Envelope.worst ![(1 : ℚ), 0] ![135 / 100, 15 / 10] ![40, -10] = 54 := by
  simp [Envelope.worst, Fin.sum_univ_two]
  norm_num

-- A strength between 230 and 250 times a factor between 0.9 and 1.1 lies between 207 and 275.
example : Interval.mul (⟨230, 250⟩ : Interval ℚ) ⟨9 / 10, 11 / 10⟩ = ⟨207, 275⟩ := by
  simp [Interval.mul]
  norm_num

-- The formula 2 x + 1 with x between 1 and 3 lies between 3 and 7.
example : Formula.enclose #[⟨1, 3⟩]
    (.add (.mul (.const 2) (.var 0)) (.const 1)) = some ⟨3, 7⟩ := by
  simp [Formula.enclose, Interval.mul, Interval.add, Interval.const]
  norm_num

-- The matrix [[2, 1], [1, 2]] is positive definite: L = [[1, 0], [1/2, 1]], D = (2, 3/2).
example : Stability.LDLCert (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) !![1, 0; 1 / 2, 1]
    ![2, 3 / 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]
    norm_num
  · intro i
    fin_cases i <;> norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp

-- The square root of an input in its range lies below the end of the computed interval.
example (box : Array (Interval ℚ)) (x : ℕ → ℝ) (hx : Formula.InBox box x) (I : Interval ℚ)
    (h : Formula.enclose box (.sqrt (.var 0)) = some I) : Real.sqrt (x 0) ≤ I.hi :=
  (Formula.mem_enclose hx _ h).2

-- e lies between the two computed fractions.
example : (ExpBounds.expLo 1 : ℝ) ≤ Real.exp ((1 : ℚ) : ℝ) ∧
    Real.exp ((1 : ℚ) : ℝ) ≤ ExpBounds.expHi 1 :=
  ⟨ExpBounds.expLo_le 1, ExpBounds.le_expHi 1⟩

-- x² − 2 changes sign between 1 and 2, so it has a root there (√2).
example : ∃ t ∈ Set.Icc (1 : ℝ) 2,
    Formula.eval (Function.update (fun _ => 0) 0 t) (.sub (.pow (.var 0) 2) (.const 2)) = 0 := by
  refine Formula.exists_root (box := #[⟨1, 2⟩]) (I := ⟨-1, 2⟩) (by norm_num) ?_ ?_ ?_
  · intro t ht j hj
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    simpa [Formula.toR, Interval.Mem] using ht
  · simp [Formula.enclose, Formula.powI, Formula.powMul, Interval.mul, Interval.sub,
      Interval.const]
    norm_num
  · left
    norm_num [Formula.eval]

-- π lies between the two fractions of `TrigBounds`.
example : (TrigBounds.piLo : ℝ) < Real.pi ∧ Real.pi < TrigBounds.piHi :=
  ⟨TrigBounds.piLo_lt, TrigBounds.lt_piHi⟩

-- The sine of an input in its range lies in the computed interval.
example (box : Array (Interval ℚ)) (x : ℕ → ℝ) (hx : Formula.InBox box x) (I : Interval ℚ)
    (h : Formula.enclose box (.sin (.var 0)) = some I) : Real.sin (x 0) ≤ I.hi :=
  (Formula.mem_enclose hx _ h).2

-- The derivative of x² in x is 2 x (written by the rules as (1 + 1) x¹ · 1).
example : Formula.diff 0 (.pow (.var 0) 2) =
    .mul (.mul (.const 2) (.pow (.var 0) 1)) (.const 1) := by
  simp [Formula.diff]
  norm_num

-- A positive definite matrix gives at most one solution.
example (M : Matrix (Fin 2) (Fin 2) ℚ) (h : Stability.PosDef M) (u v : Fin 2 → ℚ)
    (e : M.mulVec v = M.mulVec u) : v = u :=
  h.eq_of_mulVec_eq e

-- A value read from a table on [a, b] lies between the computed lowest and highest values.
example (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    Table.rangeLo [((0 : ℚ), (2 : ℚ)), (1, 4)] (0 : ℝ) 1 ≤
      Table.interp [((0 : ℚ), (2 : ℚ)), (1, 4)] t :=
  Table.rangeLo_le (by decide) ht.1 ht.2

-- A table of two inputs: rows at y = 0 (values 0 to 2) and y = 1 (values 4 to 6). On the whole
-- square the computed range is [0, 6], and at (1/2, 1/2) the value is 1 + 2 = 3.
#guard (Formula.enclose #[⟨0, 1⟩, ⟨0, 1⟩] (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (0, 6)
#guard (Table2.interp [((0 : ℚ), [((0 : ℚ), (0 : ℚ)), (1, 2)]), (1, [(0, 4), (1, 6)])]
    (1 / 2 : ℚ) (1 / 2)) = 3
-- Its slopes on the square: along x every row rises by 2 (slope 2), along y the rows differ by
-- 4 (slope between 4 − 2 = 2 and 6 − 0 = 6, from the row ranges).
#guard (Formula.slope #[⟨0, 1⟩, ⟨0, 1⟩] 0 (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (2, 2)
#guard (Formula.slope #[⟨0, 1⟩, ⟨0, 1⟩] 1 (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).map (fun I => (I.lo, I.hi)) = some (2, 6)
-- Read outside its rows (y up to 2), the table is refused.
#guard (Formula.enclose #[⟨0, 1⟩, ⟨0, 2⟩] (.table2 (.var 0) (.var 1)
    [(0, [(0, 0), (1, 2)]), (1, [(0, 4), (1, 6)])])).isNone

-- x (1 − x) ≤ 0.2501 on [0, 1] (true highest value 0.25). With the plain range alone this needs
-- about 5000 pieces; with the mean-value range 256 pieces (split 8) are enough.
-- Advice on y = 2 x with the limit y ≤ 10: at x = 6 the fix is x at most 5 (−16.7%); at x = 4
-- the room before the limit is +25% (to 5).
#guard ((Englib.Cert.adviseFail (fun xs => 2 * xs.getD 0 0) #[("x", 6)] 10 true).splitOn
  "x at most 5 (-16.7%)").length == 2
#guard ((Englib.Cert.adviseOk (fun xs => 2 * xs.getD 0 0) #[("x", 4)] 10 true).splitOn
  "x +25% (to 5)").length == 2

-- Margins and fixes are rounded to 3 significant digits, down or up.
#guard Englib.Cert.niceDown (123456 / 1000) = 123 && Englib.Cert.niceUp (123456 / 1000) = 124 &&
  Englib.Cert.sigDown (-2 / 3) = -667 / 1000

#guard (Englib.Cert.verifyRobustJson
  "{\"kind\": \"robust\", \"formula\": {\"op\": \"mul\", \"args\": [{\"input\": 0},
    {\"op\": \"sub\", \"args\": [{\"const\": {\"num\": 1, \"den\": 1}}, {\"input\": 0}]}]},
    \"inputs\": [{\"name\": \"x\", \"lo\": {\"num\": 0, \"den\": 1},
    \"hi\": {\"num\": 1, \"den\": 1}}], \"high\": {\"num\": 2501, \"den\": 10000},
    \"split\": 8}").isOk
-- x − x on [0, 1]: the plain range is [−1, 1], the mean-value range is exactly 0.
#guard (Formula.mvEnclose #[⟨0, 1⟩] (.sub (.var 0) (.var 0))).map (fun I => (I.lo, I.hi)) =
  some (0, 0)

-- x / (x + 1) on [0, 1]: its slope 1 / (x + 1)² is above 0, but the plain slope range has 0 in
-- it (x appears twice). Cutting the box into pieces shows the sign.
#guard (Formula.slope #[⟨0, 1⟩] 0 (.div (.var 0) (.add (.var 0) (.const 1)))).map
  (fun S => decide (0 < S.lo)) = some false
#guard Formula.monoSplit (.div (.var 0) (.add (.var 0) (.const 1))) 0 true 6 #[⟨0, 1⟩]

-- A formula with a slope range above 0 strictly grows: here 2 t + 1 on [0, 1].
example (x0 : ℕ → ℝ) : StrictMonoOn
    (fun t => Formula.eval (Function.update x0 0 t) (.add (.mul (.const 2) (.var 0)) (.const 1)))
    (Set.Icc 0 1) := by
  refine Formula.strictMonoOn_of_slope (box := #[⟨0, 1⟩]) (S := ⟨2, 2⟩) ?_ ?_ (by norm_num)
  · intro t ht j hj
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    simpa [Formula.toR, Interval.Mem] using ht
  · simp [Formula.slope, Formula.enclose, Interval.add, Interval.mul, Interval.const]

-- With no Lipschitz bound, the Grönwall bound is the start error plus the defect times the time.
example : Englib.ODECheck.gbUp (1 / 10) 0 (1 / 100) 2 = 3 / 25 := by
  norm_num [Englib.ODECheck.gbUp]

-- The Grönwall bound is at most its exact upper bound.
example : gronwallBound ((1 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((1 / 10 : ℚ) : ℝ) ((1 : ℚ) : ℝ) ≤
    Englib.ODECheck.gbUp 1 (1 / 2) (1 / 10) 1 :=
  Englib.ODECheck.gronwallBound_le_gbUp (by norm_num) (by norm_num)

-- Rounding up never lowers a bound.
example : (1 / 3 : ℚ) ≤ Englib.Cert.roundUp (1 / 3) := Englib.Cert.le_roundUp _

-- x' = 1 from x = 0 over one second, below 2: the path (0, 1) is exact.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"high\": [{\"num\": 2, \"den\": 1}]}").isOk
-- The same path, claimed to stay below 1/2: refused.
#guard !(Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"high\": [{\"num\": 1, \"den\": 2}]}").isOk

-- With a rate below 0 the bound shrinks: from 1, at rate -1 with no defect, after time 1 it is
-- below 1/2 (e^(-1) ≈ 0.37).
#guard decide (Englib.ODECheck.gbUp 1 (-1) 0 1 < 1 / 2)

-- x' = -x from 1 over one second, path (1, 2/5): every solution stays above 0 (true value 0.37).
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"neg\", \"args\": [{\"input\": 0}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 4},
    {\"num\": 1, \"den\": 2}, {\"num\": 3, \"den\": 4}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 1, \"den\": 1}], [{\"num\": 7788, \"den\": 10000}],
    [{\"num\": 6065, \"den\": 10000}], [{\"num\": 4724, \"den\": 10000}],
    [{\"num\": 3679, \"den\": 10000}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 2},
    \"low\": [{\"num\": 0, \"den\": 1}]}").isOk

-- The same, with the checker finding its own coordinates.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"neg\", \"args\": [{\"input\": 0}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 4},
    {\"num\": 1, \"den\": 2}, {\"num\": 3, \"den\": 4}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 1, \"den\": 1}], [{\"num\": 7788, \"den\": 10000}],
    [{\"num\": 6065, \"den\": 10000}], [{\"num\": 4724, \"den\": 10000}],
    [{\"num\": 3679, \"den\": 10000}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 2},
    \"low\": [{\"num\": 0, \"den\": 1}], \"findCoordinates\": true}").isOk

-- Substituting into a formula: x² with x replaced by 2y is 4y² (at y = 3: 36).
example : Formula.eval (fun _ => 3)
    ((Formula.pow (.var 0) 2).subst fun _ => .mul (.const 2) (.var 0))
    = 36 := by
  rw [Formula.eval_subst]; norm_num [Formula.eval]

-- The checker refuses coordinates whose product is not the identity.
#guard !(Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"coordinates\": {\"P\": [[{\"num\": 2, \"den\": 1}]], \
    \"Q\": [[{\"num\": 1, \"den\": 1}]]}}").isOk
-- With P = 2 and Q = 1/2 the same path passes.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"const\": {\"num\": 1, \"den\": 1}}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 1, \"den\": 1},
    \"coordinates\": {\"P\": [[{\"num\": 2, \"den\": 1}]], \
    \"Q\": [[{\"num\": 1, \"den\": 2}]]}}").isOk

-- x' = 2t from 0 over one second (true x = t², up to 1), claimed below 1.01, with no middle
-- state. The checker takes the middle from the slopes at both ends (0 and 2): 1/4, so the path is
-- exactly t²: accepted. (Joined by a straight line, it would miss the equation by up to 1.)
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"mul\", \"args\": [{\"const\":
    {\"num\": 2, \"den\": 1}}, {\"input\": 1}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 2, \"den\": 1},
    \"high\": [{\"num\": 101, \"den\": 100}]}").isOk
-- With the middle state 1/4 the path is the parabola t², exact: accepted.
#guard (Englib.Cert.verifyTrajectoryJson
  "{\"kind\": \"trajectory\", \"equations\": [{\"op\": \"mul\", \"args\": [{\"const\":
    {\"num\": 2, \"den\": 1}}, {\"input\": 1}]}],
    \"state\": [\"x\"], \"times\": [{\"num\": 0, \"den\": 1}, {\"num\": 1, \"den\": 1}],
    \"states\": [[{\"num\": 0, \"den\": 1}], [{\"num\": 1, \"den\": 1}]],
    \"midStates\": [[{\"num\": 1, \"den\": 4}]],
    \"startError\": {\"num\": 0, \"den\": 1}, \"radius\": {\"num\": 2, \"den\": 1},
    \"high\": [{\"num\": 101, \"den\": 100}]}").isOk

-- The rate check with slope tables: for x' = −x in plain coordinates (P = Q = 1), errors shrink
-- at rate 1, so the rate −1 passes and −2 does not.
#guard ODEMatrix.rateOkB (n := 1) (fun _ => .neg (.var 0)) (fun _ _ => 1) (fun _ _ => 1)
  #[⟨0, 1⟩, ⟨0, 1⟩] (-1)
#guard !ODEMatrix.rateOkB (n := 1) (fun _ => .neg (.var 0)) (fun _ _ => 1) (fun _ _ => 1)
  #[⟨0, 1⟩, ⟨0, 1⟩] (-2)

-- Changing coordinates: with the same coordinates the error carries over as it is. Going from
-- P = Q = 1 to P = 2, Q = 1/2 halves every length, so an error of 1 becomes 1/2 (not 1/3).
#guard decide (ODEMatrix.NodeOk (n := 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1)
  (fun _ _ => 1) 1 1)
#guard decide (ODEMatrix.NodeOk (n := 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
  (fun _ _ => 1 / 2) 1 (1 / 2))
#guard !decide (ODEMatrix.NodeOk (n := 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
  (fun _ _ => 1 / 2) 1 (1 / 3))

-- Pinning: x / (x + y) on x, y in [1, 2] rises in x and falls in y, so both inputs are pinned
-- and the exact lowest value 1/3 (x = 1, y = 2) is proved without cutting; 0.34 is refused.
#guard Formula.checkPinned (.div (.var 0) (.add (.var 0) (.var 1))) (some (1 / 3)) none 0
  #[⟨1, 2⟩, ⟨1, 2⟩]
#guard !Formula.checkPinned (.div (.var 0) (.add (.var 0) (.var 1))) (some (34 / 100)) none 0
  #[⟨1, 2⟩, ⟨1, 2⟩]

-- An even power is never below 0: x² for x in [-1, 2] is in [0, 4] (repeated products would
-- give [-2, 4]).
#guard (Formula.enclose #[⟨-1, 2⟩] (.pow (.var 0) 2)).map (fun I => (I.lo, I.hi)) == some (0, 4)

-- Pinning through the logarithm: x exp(-x y) for x in [1/2, 19/10] and y = 1/2 rises in x. Its
-- slope range holds both signs (the two parts of the product hide each other), but its logarithm
-- log x - x y has the slope 1/x - 1/2, which stays above 0.
#guard (Formula.slope #[⟨1 / 2, 19 / 10⟩, ⟨1 / 2, 1 / 2⟩] 0
  (.mul (.var 0) (.exp (.neg (.mul (.var 0) (.var 1)))))).all fun S => S.lo < 0
#guard Formula.dirOk true (.mul (.var 0) (.exp (.neg (.mul (.var 0) (.var 1)))))
  #[⟨1 / 2, 19 / 10⟩, ⟨1 / 2, 1 / 2⟩] 0
#guard !Formula.dirOk false (.mul (.var 0) (.exp (.neg (.mul (.var 0) (.var 1)))))
  #[⟨1 / 2, 19 / 10⟩, ⟨1 / 2, 1 / 2⟩] 0

-- A curve table: from (0, 0) to (1, 1), flat at both ends (an S-curve). At 1/2 its value is 1/2;
-- on [0, 1] its range is exactly [0, 1]; on [0, 1/2] it is [0, 1/2]; reading at 2 is refused.
example : Curve.interp [((0 : ℚ), (0 : ℚ), (0 : ℚ)), (1, 1, 0)] (1 / 2 : ℚ) = 1 / 2 := by
  norm_num [Curve.interp, Curve.seg, Curve.bern, Curve.frac, Curve.c0, Curve.c1, Curve.c2,
    Curve.c3]
#guard (Formula.enclose #[⟨0, 1⟩] (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 1)
#guard (Formula.enclose #[⟨0, 1 / 2⟩] (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 1 / 2)
#guard (Formula.enclose #[⟨0, 2⟩] (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).isNone
-- Its slope is proved to stay between 0 and 3: the slopes of its control values are 0, 3, 0.
-- (The true steepest slope is 3/2, at 1/2; the bound is correct but not tight.)
#guard (Formula.slope #[⟨0, 1⟩] 0 (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 3)
-- On half the range the bound is tight: between 0 and 3/2, the true steepest slope.
#guard (Formula.slope #[⟨0, 1 / 2⟩] 0 (.curve (.var 0) [(0, 0, 0), (1, 1, 0)])).map
  (fun I => (I.lo, I.hi)) = some (0, 3 / 2)

-- The defect check on pieces: `t²` on [−1, 1] is checked within 5/4 when the range is cut once
-- (on [−1, 0]: 1/4 at the middle plus a slope of at most 2 times 1/2), but not uncut (0 at the
-- middle plus a slope of up to 2 times 1).
#guard decide (ODEPath.DefectCut (.mul (.var 0) (.var 0)) 0 #[] (5 / 4) 1 (-1) 1)
#guard !decide (ODEPath.DefectCut (.mul (.var 0) (.var 0)) 0 #[] (5 / 4) 0 (-1) 1)

-- Krawczyk test: `x² − 2 = 0` has exactly one solution in [1.4, 1.5] (it is √2). The test fails
-- on [1.5, 1.6], which holds no solution, and with a guess outside the box.
#guard Krawczyk.System.check (n := 1)
  { F := fun _ => .sub (.mul (.var 0) (.var 0)) (.const 2), box := #[⟨14 / 10, 15 / 10⟩],
    c := fun _ => 141421 / 100000, Y := fun _ _ => 35355 / 100000 }
#guard !Krawczyk.System.check (n := 1)
  { F := fun _ => .sub (.mul (.var 0) (.var 0)) (.const 2), box := #[⟨15 / 10, 16 / 10⟩],
    c := fun _ => 155 / 100, Y := fun _ _ => 32 / 100 }
#guard !Krawczyk.System.check (n := 1)
  { F := fun _ => .sub (.mul (.var 0) (.var 0)) (.const 2), box := #[⟨14 / 10, 15 / 10⟩],
    c := fun _ => 16 / 10, Y := fun _ _ => 35355 / 100000 }

-- Frequency bands: one mass of 1 on a spring of 4 has `λ = 4` (ω = 2 rad/s, f ≈ 0.318 Hz).
-- The band [0.4, 0.5] Hz holds no frequency; the band [0.3, 0.35] Hz does.
#guard Cert.ldlOk (Cert.bandMat !![4] !![1] !![1] (Cert.bandLam (4 / 10) (5 / 10)).1
  (Cert.bandLam (4 / 10) (5 / 10)).2)
#guard !Cert.ldlOk (Cert.bandMat !![4] !![1] !![1] (Cert.bandLam (3 / 10) (35 / 100)).1
  (Cert.bandLam (3 / 10) (35 / 100)).2)

-- Exact polynomial integral: ∫₀¹ (1 + 3x²) dx = 2.
#guard Poly.integralQ [1, 0, 3] 0 1 = 2

-- Bar error: `-u'' = 2` on [0, 1] with u = 0 at both ends; exact u = x(1 − x). With the nodes
-- 0, 1/2, 1 and the exact nodal values, η² = 1/12, so the smallest provable bound is
-- √(1/24) ≈ 0.204 (the true largest error is 1/16): 1/4 passes and 1/100 fails.
#guard (Cert.verifyBarErrorJson "{\"kind\":\"bar-error\",\"a\":{\"num\":1,\"den\":1},
  \"c\":{\"num\":0,\"den\":1},\"load\":[{\"num\":2,\"den\":1}],
  \"nodes\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":2},{\"num\":1,\"den\":1}],
  \"values\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":4},{\"num\":0,\"den\":1}],
  \"tol\":{\"num\":1,\"den\":4}}").toBool
#guard !(Cert.verifyBarErrorJson "{\"kind\":\"bar-error\",\"a\":{\"num\":1,\"den\":1},
  \"c\":{\"num\":0,\"den\":1},\"load\":[{\"num\":2,\"den\":1}],
  \"nodes\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":2},{\"num\":1,\"den\":1}],
  \"values\":[{\"num\":0,\"den\":1},{\"num\":1,\"den\":4},{\"num\":0,\"den\":1}],
  \"tol\":{\"num\":1,\"den\":100}}").toBool

-- Design code: demand `x0` at most capacity `2` for `x0` in [1, 3/2] passes; in [1, 3] fails.
#guard (Cert.verifyDesignCodeJson "{\"kind\":\"design-code\",\"rule\":{\"issuer\":\"Test\",
  \"identifier\":\"T 1\",\"edition\":\"1\",\"jurisdiction\":\"none\",\"force\":\"standard\"},
  \"inputs\":[{\"name\":\"x\",\"lo\":{\"num\":1,\"den\":1},\"hi\":{\"num\":3,\"den\":2}}],
  \"checks\":[{\"name\":\"c\",\"clause\":\"1\",\"demand\":{\"input\":0},
  \"capacity\":{\"const\":{\"num\":2,\"den\":1}}}]}").toBool
#guard !(Cert.verifyDesignCodeJson "{\"kind\":\"design-code\",\"rule\":{\"issuer\":\"Test\",
  \"identifier\":\"T 1\",\"edition\":\"1\",\"jurisdiction\":\"none\",\"force\":\"standard\"},
  \"inputs\":[{\"name\":\"x\",\"lo\":{\"num\":1,\"den\":1},\"hi\":{\"num\":3,\"den\":1}}],
  \"checks\":[{\"name\":\"c\",\"clause\":\"1\",\"demand\":{\"input\":0},
  \"capacity\":{\"const\":{\"num\":2,\"den\":1}}}]}").toBool

-- Fault tree: two independent events of probability at most 1/10, both needed: at most 1/100.
-- Without independence, the bound is 1/10.
#guard (FaultTree.bounds true (fun _ => (0, 1 / 10)) (.and (.basic 0) (.basic 1))).2 = 1 / 100
#guard (FaultTree.bounds false (fun _ => (0, 1 / 10)) (.and (.basic 0) (.basic 1))).2 = 1 / 10
-- The same event twice is not independent of itself: the product rule is not used.
#guard (FaultTree.bounds true (fun _ => (0, 1 / 10)) (.and (.basic 0) (.basic 0))).2 = 1 / 10
-- At least 2 of 3 independent events of probability at most 1/10: at most 3/100 − 2/1000 = 7/250.
#guard (FaultTree.bounds true (fun _ => (0, 1 / 10))
  (.vote 2 (.cons (.basic 0) (.cons (.basic 1) (.cons (.basic 2) .nil))))).2 = 7 / 250

-- Counting frequencies: K = [[2, −1], [−1, 2]] and M = I have λ = 1 and 3. One `λ` lies below
-- 3/2, two below 4.
#guard Cert.negCount (!![2, -1; -1, 2] - (3 / 2 : ℚ) • !![1, 0; 0, 1]) = some 1
#guard Cert.negCount (!![2, -1; -1, 2] - (4 : ℚ) • !![1, 0; 0, 1]) = some 2

-- Buckling factors: K = [[2, −1], [−1, 2]] and KG = I buckle at 1 and 3. Factor 1 lies in
-- [1/2, 3/2), factor 2 in [5/2, 4); factor 2 does not lie in [1/2, 3/2).
#guard Cert.buckleOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 (1 / 2) (3 / 2)
#guard Cert.buckleOk !![2, -1; -1, 2] !![1, 0; 0, 1] 2 (5 / 2) 4
#guard !Cert.buckleOk !![2, -1; -1, 2] !![1, 0; 0, 1] 2 (1 / 2) (3 / 2)
-- Buckled shapes: [1, 1] is the true first shape (MAC 1); [1, 1/2] is too far off for 0.99.
#guard Cert.bShapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 (1 / 2) (5 / 2) ![1, 1] (99 / 100)
#guard !Cert.bShapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 (1 / 2) (5 / 2) ![1, 1 / 2] (99 / 100)

-- A quantity of interest on one cell [0, 1]², load f = 1, uh = 0, weight 1, zh = 1:
-- J_h = ∫ f zh = 1.
#guard
  let P : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 1, 1, fun i => i, fun j => j,
    fun _ _ => [], fun _ _ => [], fun _ _ => [], [], fun _ _ => true, fun _ _ => false,
    fun _ _ => false, fun _ _ => 0⟩
  P.goalVal (fun _ _ => [[1]]) (fun _ _ => [[1]]) = 1

-- Plate error, one cell [0, 1]²: uh = 0, load f = 1, flux (−x, 0). It balances the load, and
-- η² = ∫∫ x² = 1/3.
#guard
  let P : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 1, 1, fun i => i, fun j => j,
    fun _ _ => [], fun _ _ => [[], [-1]], fun _ _ => [], [], fun _ _ => true, fun _ _ => false,
    fun _ _ => false, fun _ _ => 0⟩
  P.ok && P.eta2 == 1 / 3

-- The same cell with its left side insulated: the flux −x is 0 at x = 0, so the check passes.
-- With its right side insulated it fails: the flux is −1 at x = 1.
#guard
  let P (side : ℕ) : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 1, 1, fun i => i,
    fun j => j, fun _ _ => [], fun _ _ => [[], [-1]], fun _ _ => [], [], fun _ _ => true,
    fun i _ => i == side, fun _ _ => false, fun _ _ => 0⟩
  (P 0).ok && !(P 1).ok

-- Two cells side by side, the second left out of the plate (a notch): its data are ignored,
-- even nonsense (uh = 5), and the right side of the first cell is held at 0. With both cells
-- in the plate, the check fails: uh jumps from 0 to 5.
#guard
  let P (both : Bool) : Hypercircle2.Plate := ⟨fun _ _ => 1, fun _ _ => [[1]], 2, 1,
    fun i => i, fun j => j, fun i _ => if i = 0 then [] else [[5]],
    fun _ _ => [[], [-1]], fun _ _ => [], [], fun i _ => i == 0 || both, fun _ _ => false,
    fun _ _ => false, fun _ _ => 0⟩
  (P false).ok && (P false).eta2 == 1 / 3 && !(P true).ok

-- Mode shapes: K = [[2, −1], [−1, 2]], M = I. The exact shape (1, 1) of λ = 1 in the window
-- λ ∈ [0, 2) gives MAC 1; the shape (1, 0) does not reach MAC 0.9 (its MAC is 1/2).
#guard Cert.shapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 0 (1 / 5) ![1, 1] 1
#guard !Cert.shapeOk !![2, -1; -1, 2] !![1, 0; 0, 1] 1 0 (1 / 5) ![1, 0] (9 / 10)

-- Polynomials in three variables: the integral of 1 over the unit cube is 1; of x y z over
-- [0, 2]³ it is 2 · 2 · 2 = 8; the derivative of x y z along y is x z.
#guard Poly3.intBox [[[1]]] 0 1 0 1 0 1 = 1
#guard Poly3.intBox [[], [[], [0, 1]]] 0 2 0 2 0 2 = 8
#guard Poly3.dy [[], [[], [0, 1]]] = [[], [[0, 1], []]]

-- One brick, the unit cube, −Δu = 1 held at 0, u_h = 0: the flux σ = (−x, 0, 0) balances the
-- load, and η² = ∫ x² = 1/3. The flux σ = (x, 0, 0) does not balance it.
#guard
  let P (s : List (List (List ℚ))) : Hypercircle3.Brick := ⟨fun _ _ _ => 1, fun _ _ _ => 0,
    fun _ _ _ => [[[1]]], 1, 1, 1, fun i => i, fun j => j, fun k => k, fun _ _ _ => [],
    fun _ _ _ => s, fun _ _ _ => [], fun _ _ _ => [], [], fun _ _ _ => true,
    fun _ _ _ => false, fun _ _ _ => false, fun _ _ _ => false⟩
  (P [[], [[-1]]]).ok && (P [[], [[-1]]]).eta2 == 1 / 3 && !(P [[], [[1]]]).ok

-- The area of the triangle (0,0), (1,0), (0,1) is 1/2, and the integral of x over it is 1/6.
#guard PolyTri.intTri [[1]] (0, 0) (1, 0) (0, 1) = 1 / 2
#guard PolyTri.intTri [[], [1]] (0, 0) (1, 0) (0, 1) = 1 / 6

-- One triangle, (0,0), (1,0), (0,1), −Δu = 1 held at 0 on all three sides, u_h = 0: the flux
-- σ = (−x, 0) balances the load, and η² = ∫ x² = 1/12. The flux σ = (x, 0) does not.
#guard
  let M (s : List (List ℚ)) : HyperTri.Mesh := ⟨1, fun _ i => [(0, 0), (1, 0), (0, 1)][i]!,
    fun _ => 1, fun _ => 0, fun _ => [[1]], fun _ => [], fun _ => s, fun _ => [], [],
    fun _ _ => (0, 0), fun _ _ => 2, fun _ => [], fun _ => []⟩
  (M [[], [-1]]).ok && (M [[], [-1]]).eta2 == 1 / 12 && !(M [[], [1]]).ok

-- A network: source 0, breaker 1 (rated 20 A), load 2 (16 A). Both cables rated 25 A.
#guard
  let N : Topo.Net := ⟨3, fun k => k - 1, fun k => k == 0, fun k => k == 1, fun k => k == 2,
    fun k => if k = 2 then 16 else 0, fun _ => 25, fun _ => 20⟩
  N.radialOk && N.ratingOk && N.graphOk && N.flow 1 == 16 && N.guard 2 == some 1

-- The same with the breaker rated 32 A: it cannot protect the 25 A cable after it.
#guard
  let N : Topo.Net := ⟨3, fun k => k - 1, fun k => k == 0, fun k => k == 1, fun k => k == 2,
    fun k => if k = 2 then 16 else 0, fun _ => 25, fun _ => 32⟩
  !N.ratingOk

-- A pipe: source 0 gives 2, junction 1, sink 2 takes 2; vessel 1 relieved by device 3 to
-- flare 4 (capacity 5 for a relief load 4). Balanced and relieved.
#guard
  let N : FlowBalance.Net := ⟨5, ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩,
      ⟨3, 4, by decide⟩]⟩, fun j => if j.val < 2 then 2 else 0,
    fun i => if i = 0 then 2 else if i = 2 then -2 else 0, fun _ => none, fun _ => false,
    fun i => i = 1, fun i => i = 3, fun i => i = 4, fun i => if i = 1 then 4 else 0,
    fun i => if i = 3 then 5 else 0⟩
  N.flowOk && N.reliefOk

-- The same with a valve that can be closed under the relief device: no relief path.
#guard
  let N : FlowBalance.Net := ⟨5, ⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩,
      ⟨3, 4, by decide⟩]⟩, fun j => if j.val < 2 then 2 else 0,
    fun i => if i = 0 then 2 else if i = 2 then -2 else 0, fun _ => none, fun j => j.val = 2,
    fun i => i = 1, fun i => i = 3, fun i => i = 4, fun i => if i = 1 then 4 else 0,
    fun i => if i = 3 then 5 else 0⟩
  N.flowOk && !N.reliefOk

-- A half adder (XOR and AND of inputs 0 and 1): for 1 + 1 the sum is 0 and the carry 1.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1]), (.and, [0, 1])], [], [2, 3]⟩
  C.tableOk [⟨[true, true], [], [false, true], []⟩] &&
    !C.tableOk [⟨[true, true], [], [true, true], []⟩] && C.fanoutOk 2 && !C.fanoutOk 1

-- The half adder's whole table, in counting order, is complete. With gate delays 2 (XOR) and 1
-- (AND) and inputs settled at 0, arrival times 2 and 1 are late enough; 1 and 1 are not.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1]), (.and, [0, 1])], [], [2, 3]⟩
  let rows : List Netlist.Circuit.Row := [⟨[false, false], [], [false, false], []⟩,
    ⟨[false, true], [], [true, false], []⟩, ⟨[true, false], [], [true, false], []⟩,
    ⟨[true, true], [], [false, true], []⟩]
  let D : Netlist.Circuit.Timing := ⟨fun _ => 0, fun k => if k = 0 then 2 else 1⟩
  C.tableOk rows && C.completeB rows && !C.completeB rows.tail &&
    C.arrivalOk D (fun i => if i = 2 then 2 else if i = 3 then 1 else 0) &&
    !C.arrivalOk D (fun i => if i ≥ 2 then 1 else 0)

-- A NOT gate and a NAND of the input with itself do the same: CaDiCaL's proof is accepted.
-- No proof, or the proof against a different pair, is refused.
#guard
  let L : Netlist.Circuit := ⟨1, 0, [(.not, [0])], [], [1]⟩
  let R : Netlist.Circuit := ⟨1, 0, [(.nand, [0, 0])], [], [1]⟩
  let B : Netlist.Circuit := ⟨1, 0, [(.buf, [0])], [], [1]⟩
  match Cert.parseLRAT "11 -1 -3 0 3 0\n11 d 3 0\n12 -3 0 10 11 9 1 0\n13 1 0 12 4 0\n\
      14 2 0 12 10 6 0\n15 0 13 14 2 0\n" with
  | .ok p => Netlist.equivOk L R p && !Netlist.equivOk L R #[] && !Netlist.equivOk L B p
  | .error _ => false

-- After reset, with no proofs: refused.
#guard
  let L : Netlist.Circuit := ⟨1, 1, [(.xor, [0, 1])], [2], [1]⟩
  !Netlist.seqOk L L 1 ([false], [false]) [] #[] #[]

-- A half adder computes s + 2·c = a + b, by algebra; with the output bits swapped it does not.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1]), (.and, [0, 1])], [], [2, 3]⟩
  let rhs : List Netlist.Arith.Term := [⟨1, [⟨[0], false⟩]⟩, ⟨1, [⟨[1], false⟩]⟩]
  Netlist.Arith.arithOk C [⟨1, [⟨[2, 3], false⟩]⟩] rhs 0 [] &&
    !Netlist.Arith.arithOk C [⟨1, [⟨[3, 2], false⟩]⟩] rhs 0 []

-- The reference ripple-carry adder passes its own check, with and without carries in and out;
-- a claim with no gates and no proof is refused.
#guard Netlist.Arith.rcaOk 4 true true && Netlist.Arith.rcaOk 4 false false &&
  Netlist.Arith.rcaOk 1 false true
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.xor, [0, 1])], [], [2]⟩
  !Netlist.Arith.adderOk C 0 ⟨[0], [1], none, [2], none, [], 1, #[]⟩

-- A flip-flop that stores its input: after inputs 1 then 0, it holds 1 (a cover is reached);
-- after 0 then 0 it does not.
#guard
  let C : Netlist.Circuit := ⟨1, 1, [(.buf, [0])], [2], [1]⟩
  Netlist.coverOk C [false] [[true], [false]] 1 && !Netlist.coverOk C [false] [[false], [false]] 1

-- Two 2-bit words differ by less than 4: equal modulo 4 means equal; modulo 3 does not.
#guard
  let t : List Netlist.Arith.Term := [⟨1, [⟨[0, 1], false⟩]⟩]
  let u : List Netlist.Arith.Term := [⟨1, [⟨[2, 3], false⟩]⟩]
  Netlist.Arith.exactOk t u 4 && !Netlist.Arith.exactOk t u 3

-- K = [[2, -1], [-1, 2]] is at least 1/2 stiff (a rounded factor of K - 3/4 I proves it), so
-- the answer v = (1, 1) of K u = (1, 1) is within the limit 1; claiming 2 or a limit of 1/2 fails.
#guard
  let K : Array SparseSolve.Row := #[[(0, 2), (1, -1)], [(0, -1), (1, 2)]]
  let L : List SparseSolve.Row := [[(0, 1145), (1, -916)], [(1, 687)]]
  let D : Int := 1024 * 1024
  let one : ℕ → ℚ := fun _ => 1
  SparseSolve.solveOk K 1 D (D / 2) 1 L one one one &&
    !SparseSolve.solveOk K 1 D (2 * D) 1 L one one one &&
    !SparseSolve.solveOk K 1 D (D / 2) 1 L one one fun _ => 1 / 2

-- Two cross-coupled NAND gates (an SR latch) with no flip-flop: a combinational loop.
#guard
  let C : Netlist.Circuit := ⟨2, 0, [(.nand, [0, 3]), (.nand, [1, 2])], [], [2, 3]⟩
  !C.orderedB

-- A footing 0 carries a column 1, which carries a beam 2: a load path. Without the column's
-- support, none.
#guard
  let M (s : ℕ → List ℕ) : ModelRefs.Model := ⟨3, fun _ => false, fun _ => false,
    fun _ => none, fun _ => none, fun _ => true, fun k => k = 0, s, fun _ => none⟩
  (M fun k => if k = 0 then [] else [k - 1]).loadPathOk &&
    (M fun k => if k = 0 then [] else [k - 1]).refsOk &&
    !(M fun k => if k = 2 then [1] else []).loadPathOk

-- A column box from height 0 to 3 under a beam box from 3 to 3.5 touch; one from 3.1 does not.
#guard
  let M (z : ℚ) : ModelRefs.Model := ⟨2, fun _ => false, fun _ => false, fun _ => none,
    fun _ => none, fun _ => true, fun k => k = 0, fun k => if k = 1 then [0] else [],
    fun k => some (if k = 0 then ⟨fun _ => 0, fun i => if i = 2 then 3 else 1⟩
      else ⟨fun i => if i = 2 then z else 0, fun i => if i = 2 then z + 1 / 2 else 1⟩)⟩
  (M 3).placeOk && !(M (31 / 10)).placeOk

-- GD&T rules: symbol 0 (flatness) takes no datum, symbol 1 (position) needs one. A drawing with
-- two datums: flatness with none and position on datums 0 and 1 pass; flatness on datum 0 fails.
#guard
  let R : FCF.Rules := ⟨2, fun s => if s = 0 then .forbidden else .required, 3⟩
  (FCF.Drawing.ok ⟨2, [⟨0, 1/20, []⟩, ⟨1, 1/10, [0, 1]⟩]⟩ R) &&
    !(FCF.Drawing.ok ⟨2, [⟨0, 1/20, [0]⟩]⟩ R) && !(FCF.Drawing.ok ⟨2, [⟨1, 1/10, [0, 0]⟩]⟩ R)

-- A dimension chain: datum 0, feature 1 at 10 ± 1/10 from it, feature 2 at 5 ± 1/10 from 1.
-- From 0 to 2 the worst case is 14.8 to 15.2.
#guard
  let C : DimChain.Chain := ⟨3, fun i => if i = 0 then ⟨0, 1, 10, -1/10, 1/10⟩
    else ⟨1, 2, 5, -1/10, 1/10⟩⟩
  C.treeOk && C.lowGap 0 2 == 148 / 10 && C.highGap 0 2 == 152 / 10 &&
    C.pos (fun i => (C.dim i).nom) 2 == 15

-- Feature 1 placed twice (a redundant dimension) and feature 2 never (a missing one): refused.
#guard
  let C : DimChain.Chain := ⟨3, fun i => if i = 0 then ⟨0, 1, 10, 0, 0⟩ else ⟨0, 1, 5, 0, 0⟩⟩
  !C.treeOk

-- The goal estimate on one triangle with corners (0,0), (1,0), (0,1): with `u_h = x`, the weight
-- 1 and `z_h = 0`, it is `∫ x = 1/6`.
#guard
  let M : HyperTri.Mesh := ⟨1, fun _ i => ([(0, 0), (1, 0), (0, 1)] : List (ℚ × ℚ))[i]!,
    fun _ => 1, fun _ => 0, fun _ => [], fun _ => [[], [1]], fun _ => [], fun _ => [], [],
    fun _ _ => (0, 0), fun _ _ => 2, fun _ => [], fun _ => []⟩
  M.goalEst (M.withDual (fun _ => [[1]]) (fun _ => []) (fun _ => []) (fun _ => [])
    (fun _ => []) (fun _ => [])) = 1 / 6

-- A lower bound on one triangle with corners (0,0), (1,0), (0,1), all sides fixed, `a = 1`,
-- load `f = 1` and `u_h = 0`: with the bubble `w = x y (1 − x − y)`, `r = ∫ w = 1/120` and
-- `N = ∫ |∇w|² = 1/90`, so the energy of the error is at least `r² / N = 1/160`. A `w` that is
-- not 0 on a fixed side is refused.
#guard
  let M : HyperTri.Mesh := ⟨1, fun _ i => ([(0, 0), (1, 0), (0, 1)] : List (ℚ × ℚ))[i]!,
    fun _ => 1, fun _ => 0, fun _ => [[1]], fun _ => [], fun _ => [], fun _ => [], [],
    fun _ _ => (0, 0), fun _ _ => 2, fun _ => [], fun _ => []⟩
  let w : ℕ → List (List ℚ) := fun _ => [[], [0, 1, -1], [0, -1]]
  M.testOk w && M.lowerRes w == 1 / 120 && M.lowerNorm w == 1 / 90 &&
    !M.testOk (fun _ => [[1]])

-- A square cut into two triangles: no overlap. The same triangle twice: overlap. A triangle
-- whose edge side has another triangle's corner in its middle: a hanging corner.
#guard
  let M (q : List (List (ℚ × ℚ))) (kind : ℕ → ℕ → ℕ) : HyperTri.Mesh :=
    ⟨q.length, fun k i => (q[k]!)[i]!, fun _ => 1, fun _ => 0, fun _ => [], fun _ => [],
      fun _ => [], fun _ => [], [], fun _ _ => (0, 0), kind, fun _ => [], fun _ => []⟩
  let sq := [[(0, 0), (1, 0), (1, 1)], [(0, 0), (1, 1), (0, 1)]]
  let twice := [[(0, 0), (1, 0), (1, 1)], [(0, 0), (1, 0), (1, 1)]]
  let hang := [[(0, 0), (2, 0), (0, 2)], [(1, 0), (2, 0), (2, 1)]]
  (M sq fun _ _ => 1).sepOk && !(M twice fun _ _ => 1).sepOk &&
    !(M hang fun _ _ => 1).hangOk && (M sq fun _ _ => 1).hangOk

-- The fast checks that checkers run (a grid for overlaps, a sweep for hanging corners) give the
-- same answers, also for a small triangle inside a big one (boxes of very different sizes) and
-- for two triangles that only share a side.
#guard
  let M (q : List (List (ℚ × ℚ))) (kind : ℕ → ℕ → ℕ) : HyperTri.Mesh :=
    ⟨q.length, fun k i => (q[k]!)[i]!, fun _ => 1, fun _ => 0, fun _ => [], fun _ => [],
      fun _ => [], fun _ => [], [], fun _ _ => (0, 0), kind, fun _ => [], fun _ => []⟩
  let sq := [[(0, 0), (1, 0), (1, 1)], [(0, 0), (1, 1), (0, 1)]]
  let twice := [[(0, 0), (1, 0), (1, 1)], [(0, 0), (1, 0), (1, 1)]]
  let hang := [[(0, 0), (2, 0), (0, 2)], [(1, 0), (2, 0), (2, 1)]]
  let inside := [[(0, 0), (100, 0), (0, 100)], [(1, 1), (2, 1), (1, 2)]]
  let apart := [[(0, 0), (1, 0), (0, 1)], [(5, 5), (6, 5), (5, 6)]]
  (M sq fun _ _ => 1).sepFast && !(M twice fun _ _ => 1).sepFast &&
    !(M inside fun _ _ => 1).sepFast && (M apart fun _ _ => 1).sepFast &&
    !(M hang fun _ _ => 1).hangFast && (M sq fun _ _ => 1).hangFast

-- A 10 × 10 grid of unit squares, each cut into two triangles (200 triangles): the grid check
-- passes; with one corner moved into the next square, two triangles overlap and it fails, as
-- the all-pairs check does.
#guard
  let tris (bump : ℚ) : List (List (ℚ × ℚ)) := (List.range 100).flatMap fun (s : ℕ) =>
    let x : ℚ := ((s % 10 : ℕ) : ℚ)
    let y : ℚ := ((s / 10 : ℕ) : ℚ)
    let far : ℚ := if s = 44 then bump else 0
    [[(x, y), (x + 1 + far, y), (x + 1, y + 1)], [(x, y), (x + 1, y + 1), (x, y + 1)]]
  let M (q : List (List (ℚ × ℚ))) : HyperTri.Mesh :=
    ⟨q.length, fun k i => (q[k]!)[i]!, fun _ => 1, fun _ => 0, fun _ => [], fun _ => [],
      fun _ => [], fun _ => [], [], fun _ _ => (0, 0), fun _ _ => 1, fun _ => [], fun _ => []⟩
  (M (tris 0)).sepFast && !(M (tris (1 / 2))).sepFast && !(M (tris (1 / 2))).sepOk

-- The checker refuses a certificate with a field its kind does not know (here a misspelt
-- `insulatedX`), and lets through one whose fields are all known.
#guard Cert.unknownField "plate-error" "{\"kind\": \"plate-error\", \"insulatedx\": []}" ==
  some "insulatedx"
#guard Cert.unknownField "plate-error" "{\"kind\": \"plate-error\", \"insulatedX\": []}" == none


-- The resistor catalog: E24 has 24 values per power of ten, 4.7 kΩ is one of them, 4.75 kΩ is
-- an E96 value only.
#guard (ESeries.resistors .e24).items.length == 24 * ESeries.decades.length
#guard (ESeries.resistors .e24).find? "4.7 kΩ" == some 4700
#guard (ESeries.resistors .e24).find? "4.75 kΩ" == none
#guard (ESeries.resistors .e96).find? "4.75 kΩ" == some 4750

-- Budgets: a rover of 2 items within 100 kg passes; at 50 kg it fails, naming the rover.
#guard (Cert.verifyBudgetJson "{\"kind\":\"budget\",\"quantity\":\"mass\",\"unit\":\"kg\",
  \"items\":[{\"name\":\"rover\",\"own\":{\"num\":10,\"den\":1},
  \"allocation\":{\"num\":100,\"den\":1}},{\"name\":\"arm\",\"parent\":\"rover\",
  \"own\":{\"num\":50,\"den\":1}}]}" |>.toOption |>.isSome)
#guard (match Cert.verifyBudgetJson "{\"kind\":\"budget\",\"quantity\":\"mass\",\"unit\":\"kg\",
  \"items\":[{\"name\":\"rover\",\"own\":{\"num\":10,\"den\":1},
  \"allocation\":{\"num\":50,\"den\":1}},{\"name\":\"arm\",\"parent\":\"rover\",
  \"own\":{\"num\":50,\"den\":1}}]}" with
  | .error e => e.startsWith "mass: \"rover\" uses 60 kg"
  | .ok _ => false)

-- Requirements: R1 split into R1.1 (tested, passed) passes; with R1.1 open it fails, naming it.
#guard (Cert.verifyRequirements { kind := "requirements", requirements := #[
  { id := "R1", text := "a" },
  { id := "R1.1", text := "b", parent := some "R1",
    evidence := some #[{ method := "test", ref := "T1", status := some "passed" }] }] }
  (fun _ => none) |>.toOption |>.isSome)
#guard (match Cert.verifyRequirements { kind := "requirements", requirements := #[
  { id := "R1", text := "a" },
  { id := "R1.1", text := "b", parent := some "R1",
    evidence := some #[{ method := "test", ref := "T1", status := some "open" }] }] }
  (fun _ => none) with
  | .error e => e.startsWith "1 of 2 requirements are not shown yet: R1.1"
  | .ok _ => false)

-- Single points of failure: in "0 or (1 and 2)", only event 0 causes the top event alone.
#guard FaultTree.singlePoints (.or (.basic 0) (.and (.basic 1) (.basic 2))) == [0]
#guard FaultTree.singlePoints (.vote 2 (.cons (.basic 0) (.cons (.basic 1) (.cons (.basic 2)
  .nil)))) == []

-- FMEA: a severity-9 mode without an action fails, naming it.
#guard (match Cert.verifyFmeaJson "{\"kind\":\"fmea\",\"scale\":10,\"severityLevel\":9,
  \"rpnLevel\":100,\"parts\":[\"pump\"],\"modes\":[{\"part\":\"pump\",\"mode\":\"stops\",
  \"effect\":\"no flow\",\"severity\":9,\"occurrence\":2,\"detection\":2}]}" with
  | .error e => e.endsWith "\"pump\" stops needs an action: severity 9 (level 9)"
  | .ok _ => false)

-- Derating: 15 V on a 25 V part derated to 50% fails, asking for a 30 V part.
#guard (match Cert.verifyDeratingJson "{\"kind\":\"derating\",\"parts\":[{\"name\":\"C1\",
  \"quantity\":\"voltage\",\"unit\":\"V\",\"rating\":{\"num\":25,\"den\":1},
  \"load\":{\"num\":15,\"den\":1},\"factor\":{\"num\":1,\"den\":2}}]}" with
  | .error e => e.endsWith "Fix: a part rated at least 30 V"
  | .ok _ => false)

-- Operating range: a part rated 0 to 70 °C in a place from -20 °C fails, naming the cold end.
#guard (match Cert.verifyOperatingRangeJson "{\"kind\":\"operating-range\",\"zones\":[{
  \"name\":\"box\",\"conditions\":[{\"condition\":\"temperature\",\"unit\":\"°C\",
  \"lo\":{\"num\":-20,\"den\":1},\"hi\":{\"num\":50,\"den\":1}}]}],\"parts\":[{\"name\":\"U1\",
  \"zone\":\"box\",\"ratings\":[{\"condition\":\"temperature\",\"lo\":{\"num\":0,\"den\":1},
  \"hi\":{\"num\":70,\"den\":1}}]}]}" with
  | .error e => e.startsWith "U1 (temperature): box goes down to -20 °C"
  | .ok _ => false)

-- Fault spread: a → b → c with c a hazard fails with the path; a barrier at b passes.
#guard (match Cert.verifyFaultSpreadJson "{\"kind\":\"fault-spread\",\"parts\":[{\"name\":\"a\",
  \"start\":true},{\"name\":\"b\"},{\"name\":\"c\",\"hazard\":true}],
  \"arrows\":[[\"a\",\"b\"],[\"b\",\"c\"]]}" with
  | .error e => e.startsWith "a fault can reach the hazard \"c\": a → b → c"
  | .ok _ => false)
#guard (Cert.verifyFaultSpreadJson "{\"kind\":\"fault-spread\",\"parts\":[{\"name\":\"a\",
  \"start\":true},{\"name\":\"b\",\"barrier\":true},{\"name\":\"c\",\"hazard\":true}],
  \"arrows\":[[\"a\",\"b\"],[\"b\",\"c\"]]}" |>.toOption |>.isSome)

-- Testability: a fault no test sees fails, naming it.
#guard (match Cert.verifyTestabilityJson "{\"kind\":\"testability\",\"faults\":[\"a\",\"b\"],
  \"tests\":[{\"name\":\"T1\",\"sees\":[\"a\"]}]}" with
  | .error e => e.startsWith "1 of 2 faults are seen by no test: \"b\""
  | .ok _ => false)

-- Testability with isolate: two faults seen by the same test are refused.
#guard (match Cert.verifyTestabilityJson "{\"kind\":\"testability\",\"faults\":[\"a\",\"b\"],
  \"tests\":[{\"name\":\"T1\",\"sees\":[\"a\",\"b\"]}],\"isolate\":true}" with
  | .error e => e.startsWith "some faults cannot be told apart"
  | .ok _ => false)

-- Testability: a second test that sees only "a" tells the two faults apart, with a proof.
#guard (match Cert.verifyTestabilityJson "{\"kind\":\"testability\",\"faults\":[\"a\",\"b\"],
  \"tests\":[{\"name\":\"T1\",\"sees\":[\"a\",\"b\"]},{\"name\":\"T2\",
  \"sees\":[\"a\"]}],\"isolate\":true}" with
  | .ok V => V.apart.isSome
  | .error _ => false)

-- Drift: 10% drift widens 1 to 2 into 0.9 to 2.2.
#guard (({ lo := ⟨1, 1⟩, hi := ⟨2, 1⟩, drift := some ⟨1, 10⟩ } : Cert.InputLit).lifeRange ==
  (9 / 10, 11 / 5))

-- Catalogs: IPE 240 has Iy = 38.92 × 10⁶ mm⁴; M12 is coarse with a 1.75 mm pitch.
#guard (Profiles.ipe.find? "IPE 240").map (·.iy) == some 38920000
#guard (Fasteners.threads.find? "M12").map (·.pitch) == some (7 / 4)
#guard (Fasteners.classes.find? "10.9").map (·.yield) == some 900
-- Bolts: "M13" is refused with its neighbours.
#guard (match Cert.verifyBoltsJson "{\"kind\":\"bolts\",\"thread\":\"M13\",\"class\":\"8.8\",
  \"count\":4,\"load\":{\"num\":1,\"den\":1},\"safetyFactor\":{\"num\":1,\"den\":1}}" with
  | .error e => e.endsWith "the nearest standard sizes are M12 and M14"
  | .ok _ => false)

-- Beam by profile: a 5 m beam under 10 N/mm with IPE 180 fails and asks for IPE 220.
#guard (match Cert.verifyBeamJson "{\"kind\":\"beam\",\"support\":\"simple\",
  \"span\":{\"num\":5000,\"den\":1},\"uniform\":{\"num\":10,\"den\":1},\"point\":{\"num\":0,
  \"den\":1},\"modulus\":{\"num\":210000,\"den\":1},\"profile\":\"IPE 180\",
  \"stress\":{\"num\":160,\"den\":1},\"deflection\":{\"num\":20,\"den\":1}}" with
  | .error e => e.endsWith "Fix: use IPE 220 (26.2 kg/m)"
  | .ok _ => false)

-- Parts catalog: a 1N4004 at 400 V with an 80% rule fails and is offered a 1N4005.
#guard (Components.parts.find? "1N4007").bind (·.rating? "voltage") == some 1000
#guard (match Cert.verifyDeratingJson "{\"kind\":\"derating\",\"parts\":[{\"name\":\"D1\",
  \"quantity\":\"voltage\",\"unit\":\"V\",\"part\":\"1N4004\",\"load\":{\"num\":400,\"den\":1},
  \"factor\":{\"num\":4,\"den\":5}}]}" with
  | .error e => (e.splitOn "Fix: use a 1N4005 (600 V)").length == 2
  | .ok _ => false)

-- Second sources: a 1N4004 used at 300 V (80% rule) can also be a 1N4005.
/-- A diode entry for the second-source test. -/
def secondSourceEntry : Cert.DeratedLit where
  name := "D1"
  quantity := "voltage"
  unit := "V"
  part := some "1N4004"
  load := ⟨300, 1⟩
  factor := ⟨4, 5⟩
#guard (Cert.secondSources #[secondSourceEntry]).endsWith "D1 (1N4004): 1N4005"

-- Uncertainty budget: two sources of 0.003 and 0.004 combine to 0.005; with k = 2 that is
-- 0.01, exactly at the limit.
#guard (Cert.verifyUncertaintyBudgetJson "{\"kind\":\"uncertainty-budget\",\"quantity\":\"l\",
  \"unit\":\"mm\",\"coverage\":{\"num\":2,\"den\":1},\"limit\":{\"num\":1,\"den\":100},
  \"sources\":[{\"name\":\"a\",\"u\":{\"num\":3,\"den\":1000}},{\"name\":\"b\",
  \"u\":{\"num\":4,\"den\":1000}}]}" |>.toOption |>.isSome)

-- Radioactive decay: 800 Bq with a 10-year half-life is at most 100 Bq after 30 years
-- (three half-lives), but not after 29 years (only two whole half-lives counted).
#guard Decay.leftBound 800 10 30 == 100
#guard (Cert.verifyRadioDecayJson "{\"kind\":\"radioactive-decay\",\"unit\":\"Bq\",
  \"timeUnit\":\"years\",\"wait\":{\"num\":29,\"den\":1},\"limit\":{\"num\":100,\"den\":1},
  \"substances\":[{\"name\":\"X\",\"amount\":{\"num\":800,\"den\":1},
  \"halfLife\":{\"num\":10,\"den\":1}}]}" |>.toOption |>.isNone)

-- HEA and HEB catalogs: 24 profiles each; HEA 300 is 290 mm high.
#guard Profiles.hea.items.length == 24 && Profiles.heb.items.length == 24
#guard (Profiles.find? "HEA 300").map (·.h) == some 290

-- Fits: H7/g6 at 40 mm gives a gap of 9 to 50 µm; H7/k6 is too tight for a gap of 5 to 60 µm
-- and the fix proposes H7/g6.
#guard (Fits.fitAt "H7/g6" 40).toOption.map (fun f => (f.minClear, f.maxClear)) == some (9, 50)
#guard (match Cert.verifyFitJson "{\"kind\":\"fit\",\"diameter\":{\"num\":40,\"den\":1},
  \"fit\":\"H7/k6\",\"minClearance\":{\"num\":5,\"den\":1},
  \"maxClearance\":{\"num\":60,\"den\":1}}" with
  | .error e => (e.splitOn "Fix: use H7/g6").length == 2
  | .ok _ => false)

-- Spares: with no failures expected, any stock lasts for sure; 4 pump seals at 1/5 a year
-- each, 1 spare, 2 years: refused, and the fix asks for 3.
#guard Spares.chanceLo 0 0 == 1
#guard (match Cert.verifySparesJson "{\"kind\":\"spares\",\"timeUnit\":\"years\",
  \"period\":{\"num\":2,\"den\":1},\"target\":{\"num\":9,\"den\":10},\"parts\":[{\"name\":
  \"seal\",\"inService\":4,\"rate\":{\"num\":1,\"den\":5},\"stock\":1}]}" with
  | .error e => (e.splitOn "seal to 3 (now 1)").length == 2
  | .ok _ => false)

-- Availability: MTBF 99, MTTR 1 works 99% of the time; two such copies work 99.99%.
#guard Availability.unit 99 1 == 99 / 100
#guard Availability.group (99 / 100) 2 == 9999 / 10000

-- Tools: an ISO M10 hex takes a 16 mm spanner, a DIN one 17 mm; an M6 socket screw a 5 mm key.
#guard Tools.toolFor "M10" .hexIso == some "spanner 16"
#guard Tools.toolFor "M10" .hexDin == some "spanner 17"
#guard Tools.toolFor "M6" .socket == some "hex key 5"
#guard Tools.toolFor "M3" .hexIso == some "spanner 5.5"

-- Assembly: B is in the way of A, C of B, A of C: no order, and the loop is named in the
-- right direction (each in the way of the next).
#guard (match Cert.verifyAssemblyJson "{\"kind\":\"assembly\",\"parts\":[\"A\",\"B\",\"C\"],
  \"inTheWay\":[{\"part\":\"A\",\"blocker\":\"B\"},{\"part\":\"B\",\"blocker\":\"C\"},
  {\"part\":\"C\",\"blocker\":\"A\"}]}" with
  | .error e => ["A → C → B → A", "C → B → A → C", "B → A → C → B"].any fun l =>
      (e.splitOn l).length == 2
  | .ok _ => false)
-- A cover in the way of a pump: to reach the pump, take off the cover.
#guard (match Cert.verifyAssemblyJson "{\"kind\":\"assembly\",\"parts\":[\"pump\",\"cover\"],
  \"inTheWay\":[{\"part\":\"pump\",\"blocker\":\"cover\"}],\"reach\":[\"pump\"]}" with
  | .ok V => (Cert.assemblyAdvice V).endsWith "to reach pump, take off cover"
  | .error _ => false)

-- Tool room: a socket of radius 12 at the origin and an obstacle of radius 10 at x = 20 overlap
-- (22 needed); at x = 30 they do not.
#guard decide (ToolRoom.Far ⟨0, 0, 12, 50, 40⟩ ⟨30, 0, 10⟩)
#guard !(decide (ToolRoom.Far ⟨0, 0, 12, 50, 40⟩ ⟨20, 0, 10⟩))

-- Spanner swing: a 170 mm spanner swinging from 0° to about 63° at the origin; a post of
-- radius 15 at (110, 60) is in its way, at (-80, 60) it is not.
#guard (match Cert.verifySpannerSwingJson "{\"kind\":\"spanner-swing\",\"unit\":\"mm\",\
  \"spanners\":[{\"name\":\"s\",\"length\":{\"num\":170,\"den\":1},\
  \"width\":{\"num\":34,\"den\":1}}],\"fasteners\":[{\"name\":\"b\",\
  \"x\":{\"num\":0,\"den\":1},\"y\":{\"num\":0,\"den\":1},\"spanner\":\"s\",\
  \"start\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":0,\"den\":1}},\
  \"finish\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":2,\"den\":1}}}],\
  \"obstacles\":[{\"name\":\"post\",\"x\":{\"num\":-80,\"den\":1},\
  \"y\":{\"num\":60,\"den\":1},\"radius\":{\"num\":15,\"den\":1}}]}" with
  | .ok V => V.n == 1
  | .error _ => false)
#guard (match Cert.verifySpannerSwingJson "{\"kind\":\"spanner-swing\",\"unit\":\"mm\",\
  \"spanners\":[{\"name\":\"s\",\"length\":{\"num\":170,\"den\":1},\
  \"width\":{\"num\":34,\"den\":1}}],\"fasteners\":[{\"name\":\"b\",\
  \"x\":{\"num\":0,\"den\":1},\"y\":{\"num\":0,\"den\":1},\"spanner\":\"s\",\
  \"start\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":0,\"den\":1}},\
  \"finish\":{\"x\":{\"num\":1,\"den\":1},\"y\":{\"num\":2,\"den\":1}}}],\
  \"obstacles\":[{\"name\":\"post\",\"x\":{\"num\":110,\"den\":1},\
  \"y\":{\"num\":60,\"den\":1},\"radius\":{\"num\":15,\"den\":1}}]}" with
  | .ok _ => false
  | .error e => (e.splitOn "post is in the way").length > 1)

-- Head-loss laws: 0.36 ^ 0.852 is about 0.419. The checker accepts 0.4 below it and 0.5 above
-- it (checked with whole powers), and refuses 0.3 as the value above it.
#guard Cert.pipeOk HeadLossLaw.hazenWilliamsV1 1 (36 / 100) (2 / 10) 1 (4 / 10) (5 / 10)
#guard !(Cert.pipeOk HeadLossLaw.hazenWilliamsV1 1 (36 / 100) (2 / 10) 1 (4 / 10) (3 / 10))
-- The quadratic law: a flow of 2 through a resistance of 3 loses 12; a drop of 12 passes with
-- tolerance 0, a drop of 11 does not.
#guard Cert.pipeOk HeadLossLaw.quadraticV1 3 2 12 0 2 2
#guard !(Cert.pipeOk HeadLossLaw.quadraticV1 3 2 11 0 2 2)
-- One-pass balance: on the path 0 → 1 → 2 with flows 5 and 3, node 1 has net outflow -2.
#guard (FinGraph.outflowArr (⟨[⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩]⟩ : FinGraph 3)
  (R := ℚ) (fun j => if j.val = 0 then 5 else 3)).toList == [5, -2, -3]

-- Logic levels: a 3.3 V output (high at least 2.9 V) is read as high by a TTL input (2 V), not
-- by a 5 V CMOS input (3.5 V).
#guard decide (LogicLevels.Ok ⟨2 / 5, 29 / 10, 33 / 10⟩ (LogicLevels.Input.ttl (11 / 2)) 0)
#guard !(decide (LogicLevels.Ok ⟨2 / 5, 29 / 10, 33 / 10⟩ (LogicLevels.Input.cmos 5 (11 / 2)) 0))

-- Calibration chain: steps of 3 and 4 make 5; with coverage 2 that is 10, exactly the limit.
#guard (Cert.verifyCalibrationChainJson "{\"kind\":\"calibration-chain\",\"unit\":\"µm\",
  \"coverage\":{\"num\":2,\"den\":1},\"steps\":[{\"name\":\"a\",\"u\":{\"num\":3,\"den\":1}},
  {\"name\":\"b\",\"u\":{\"num\":4,\"den\":1},\"limit\":{\"num\":10,\"den\":1}}]}"
  |>.toOption |>.isSome)

-- Single points: in a - b - c, with a second route a - d - c, nothing is single; drop d and b is.
#guard (match Cert.verifySinglePointsJson "{\"kind\":\"single-points\",\"source\":\"a\",
  \"target\":\"c\",\"parts\":[\"a\",\"b\",\"c\",\"d\"],\"links\":[[\"a\",\"b\"],[\"b\",\"c\"],
  [\"a\",\"d\"],[\"d\",\"c\"]]}" with
  | .ok V => V.W.cut.size == 0
  | .error _ => false)
#guard (match Cert.verifySinglePointsJson "{\"kind\":\"single-points\",\"source\":\"a\",
  \"target\":\"c\",\"parts\":[\"a\",\"b\",\"c\"],\"links\":[[\"a\",\"b\"],[\"b\",\"c\"]],
  \"redundant\":true}" with
  | .error e => e.startsWith "\"b\" is a single point of failure"
  | .ok _ => false)

-- Trade-off: "b" costs more and does no more than "a", so "a" beats it.
#guard (match Cert.verifyTradeOffJson "{\"kind\":\"trade-off\",\"chosen\":\"b\",\"criteria\":
  [{\"name\":\"cost\",\"better\":\"lower\"},{\"name\":\"flow\",\"better\":\"higher\"}],
  \"options\":[{\"name\":\"a\",\"values\":[{\"num\":1,\"den\":1},{\"num\":5,\"den\":1}]},
  {\"name\":\"b\",\"values\":[{\"num\":2,\"den\":1},{\"num\":5,\"den\":1}]}]}" with
  | .error e => e.startsWith "\"b\" is beaten by \"a\""
  | .ok _ => false)

-- Mix-ups: two plugs with the same fit in one zone are refused.
#guard (match Cert.verifyMixUpsJson "{\"kind\":\"mix-ups\",\"parts\":[{\"name\":\"a\",
  \"fit\":\"2-pin\",\"way\":\"keyed\"},{\"name\":\"b\",\"fit\":\"2-pin\",\"way\":\"keyed\"}]}" with
  | .error e => e.startsWith "in \"the assembly\", \"a\" and \"b\" have the same fit"
  | .ok _ => false)

-- Machines: a 3500 mm part on a press brake that bends up to 3000 mm is refused.
#guard (match Cert.verifyMachinesJson "{\"kind\":\"machines\",\"machines\":[{\"name\":\"PB\",
  \"limits\":[{\"property\":\"length\",\"unit\":\"mm\",\"max\":{\"num\":3000,\"den\":1}}]}],
  \"parts\":[{\"name\":\"bracket\",\"machine\":\"PB\",\"needs\":[{\"property\":\"length\",
  \"value\":{\"num\":3500,\"den\":1}}]}]}" with
  | .error e => e.startsWith "\"bracket\" cannot be made on \"PB\": length 3500 mm is above"
  | .ok _ => false)

-- Lifts: at 9 m the chart is read at 10 m (8 t), so 9 t is refused and 8 t passes.
#guard (match Cert.verifyLiftsJson "{\"kind\":\"lifts\",\"radiusUnit\":\"m\",\"loadUnit\":\"t\",
  \"cranes\":[{\"name\":\"A\",\"chart\":[{\"radius\":{\"num\":5,\"den\":1},\"capacity\":
  {\"num\":12,\"den\":1}},{\"radius\":{\"num\":10,\"den\":1},\"capacity\":{\"num\":8,\"den\":1}}]}],
  \"lifts\":[{\"name\":\"x\",\"crane\":\"A\",\"radius\":{\"num\":9,\"den\":1},
  \"load\":{\"num\":9,\"den\":1}}]}" with
  | .error e => e.startsWith "\"x\": 9 t at 9 m is more than the 8 t"
  | .ok _ => false)

-- End of life: 6 kg recycled out of 10 kg misses a 70% target by 1 kg.
#guard (match Cert.verifyEndOfLifeJson "{\"kind\":\"end-of-life\",\"unit\":\"kg\",
  \"target\":{\"num\":7,\"den\":10},\"counts\":[\"recycle\"],\"parts\":[{\"name\":\"a\",
  \"mass\":{\"num\":6,\"den\":1},\"route\":\"recycle\"},{\"name\":\"b\",\"mass\":{\"num\":4,
  \"den\":1},\"route\":\"landfill\"}]}" with
  | .error e => e.startsWith "only 60% of the mass is recycled, less than the 70% target: 1 kg"
  | .ok _ => false)

-- Controllability: a cart (position, speed) pushed by a force, sampled every 0.1 s, is
-- controllable and observable from its position; seen only through its speed, the position is
-- hidden.
#guard (match Cert.verifyControllabilityJson "{\"kind\":\"controllability\",\
  \"A\":[[{\"num\":1,\"den\":1},{\"num\":1,\"den\":10}],\
  [{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]],\
  \"B\":[[{\"num\":1,\"den\":200}],[{\"num\":1,\"den\":10}]],\
  \"C\":[[{\"num\":1,\"den\":1},{\"num\":0,\"den\":1}]]}" with
  | .ok V => V.ctrl.isSome && V.obs.isSome
  | .error _ => false)
#guard (match Cert.verifyControllabilityJson "{\"kind\":\"controllability\",\
  \"A\":[[{\"num\":1,\"den\":1},{\"num\":1,\"den\":10}],\
  [{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]],\
  \"C\":[[{\"num\":0,\"den\":1},{\"num\":1,\"den\":1}]]}" with
  | .ok _ => false
  | .error e => "differ only in x1".isPrefixOf ((e.splitOn "states that ").getD 1 ""))
-- Two equal tanks fed by one pipe: the difference of the levels never changes.
#guard (match Cert.verifyControllabilityJson "{\"kind\":\"controllability\",\
  \"A\":[[{\"num\":9,\"den\":10},{\"num\":0,\"den\":1}],\
  [{\"num\":0,\"den\":1},{\"num\":9,\"den\":10}]],\
  \"B\":[[{\"num\":1,\"den\":1}],[{\"num\":1,\"den\":1}]]}" with
  | .ok _ => false
  | .error e => (e.splitOn "combination x1 − x2").length == 2)
