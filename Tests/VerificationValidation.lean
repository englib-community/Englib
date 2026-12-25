/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: verification and validation (order of accuracy, grid convergence, area metric, ReLU
networks, cardiac test problems with and without bath, activation times, Guccione law, PCMM)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

section GridConvergence

open Verification.GridConvergence

/- Grid convergence, rule `gci-v1`. Results 0.9706, 0.9724, 0.9796 with
r = 2: R = 4, the observed order is 2 = p_f, F_s = 1.25, GCI = 1.25 × 0.0018 / 3 = 0.00075. -/
#guard caseOf 2 2 (ratio (9706 / 10000 : ℚ) (9724 / 10000) (9796 / 10000)) = .agree
#guard decide (Check 2 2 (9706 / 10000) (9724 / 10000) (9796 / 10000) (75 / 100000))
#guard !decide (Check 2 2 (9706 / 10000) (9724 / 10000) (9796 / 10000) (74 / 100000))

/- R = 2 with r = 2, p_f = 2: observed order 1, between 1/2 and p_f: F_s = 3 and r^p = R, so
GCI = 3 |f₂ − f₁| / (R − 1) = 3 × 1 / 1 = 3. -/
#guard caseOf 2 2 2 = .observed
#guard decide (Check 2 2 10 11 13 3)
#guard !decide (Check 2 2 10 11 13 (29 / 10))

/- R = 1.1 with r = 2: observed order below 1/2, so p = 1/2 and GCI = 3 / (√2 − 1) ≈ 7.243. -/
#guard caseOf 2 2 (11 / 10) = .half
#guard decide (Check 2 2 10 11 (121 / 10) (7243 / 1000))
#guard !decide (Check 2 2 10 11 (121 / 10) (7242 / 1000))

/- Oscillating results (R < 0) are refused; two meshes use F_s = 3 and p = p_f. -/
#guard !decide (Check 2 2 10 11 (105 / 10) 100)
#guard decide (TwoCheck 2 2 10 11 1)
#guard !decide (TwoCheck 2 2 10 11 (99 / 100))

/- Pathmanathan and Gray (2014), Table III, problem M-1D (exact value 1): q = 0.95326, 0.98799,
0.99698 on h = 0.1, 0.05, 0.025. R = 0.03473 / 0.00899, observed order ≈ 1.95 (paper: 1.951),
within 10 % of 2: F_s = 1.25, GCI = 1.25 × 0.00899 / 3 ≈ 0.0037458, above the true error
0.00302. -/
#guard caseOf 2 2 (ratio (99698 / 100000 : ℚ) (98799 / 100000) (95326 / 100000)) = .agree
#guard decide (Check 2 2 (99698 / 100000) (98799 / 100000) (95326 / 100000) (3746 / 1000000))
#guard !decide (Check 2 2 (99698 / 100000) (98799 / 100000) (95326 / 100000) (3745 / 1000000))
#guard (1 - 99698 / 100000 : ℚ) ≤ 3745 / 1000000

/- Table II, conduction velocity: on the three coarsest meshes 0.073638, 0.079808, 0.077012
oscillate (refused); on the three finest, 0.074505, 0.074455, 0.074437, R = 25/9 and, with
formal order 1, F_s = 3, p = 1: GCI = 3 × 0.000018 = 0.000054. -/
#guard !decide (Check 2 1 (77012 / 1000000) (79808 / 1000000) (73638 / 1000000) 1)
#guard ratio (74437 / 1000000 : ℚ) (74455 / 1000000) (74505 / 1000000) = 25 / 9
#guard caseOf 2 1 (25 / 9) = .formal
#guard decide (Check 2 1 (74437 / 1000000) (74455 / 1000000) (74505 / 1000000) (54 / 1000000))
#guard !decide (Check 2 1 (74437 / 1000000) (74455 / 1000000) (74505 / 1000000)
  (53 / 1000000))

end GridConvergence

section CohortConvergence

open Verification.Cohort

/- Infinity norms and case errors: |5 − 4| = 1; relative max(|1 − 2|, |2 − 4|) / 4 = 1/2. -/
#guard maxAbs [1, -3, 2] = 3
#guard caseError false [5] [4] = 1
#guard caseError true [1, 2] [2, 4] = 1 / 2
#guard decide (ErrLe false [5] [4] 1)
#guard !decide (ErrLe false [5] [4] (99 / 100))
#guard !decide (ErrLe true [1] [0] 1)
/- Errors 1 and 3: mean 2, sample standard deviation √2, so CoV = √2 / 2 ≈ 0.70711. -/
#guard decide (CovLe [1, 3] (7072 / 10000))
#guard !decide (CovLe [1, 3] (7071 / 10000))
/- Every case must be within the bound: an outlier is refused. -/
#guard decide (Cert.CohortCheck false [([5], [4]), ([4], [4])] 1 none)
#guard !decide (Cert.CohortCheck false [([5], [4]), ([7], [4])] 1 none)

end CohortConvergence

section PairedComparison

open Paired

/- Pairs (1, 2), (2, 2), (3, 5): Σ (s − m)² = 1 + 0 + 4 = 5, so RMS = √(5/3) ≈ 1.291;
n Σ s m − Σ s Σ m = 3 · 21 − 6 · 9 = 9, var terms 3 · 14 − 36 = 6 and 3 · 33 − 81 = 18, so
r = 9 / √108 ≈ 0.866. -/
#guard sse [(1, 2), (2, 2), (3, 5)] = 5
#guard covN [(1, 2), (2, 2), (3, 5)] = 9
#guard decide (RmsLe [(1, 2), (2, 2), (3, 5)] (1291 / 1000))
#guard !decide (RmsLe [(1, 2), (2, 2), (3, 5)] (1290 / 1000))
#guard decide (CorrGe [(1, 2), (2, 2), (3, 5)] (866 / 1000))
#guard !decide (CorrGe [(1, 2), (2, 2), (3, 5)] (867 / 1000))
/- A constant series has no correlation; at least one requirement is needed. -/
#guard !decide (CorrGe [(1, 2), (1, 3)] 0)
#guard !decide (Cert.PairedCheck [(1, 2)] none none)
#guard decide (Cert.PairedCheck [(1, 2), (2, 2), (3, 5)] (some 2) (some (1 / 2)))

end PairedComparison

section ValidationComparison

open Comparison

/- Conservative aggregation: U_num = 0.5, U_input = 0.8, U_D = 1.5 give U_val = 0.5 + √2.89 = 2.2
exactly; root-sum-square gives √3.14 ≈ 1.772. -/
#guard decide (UValLe .conservative (1 / 2) (4 / 5) (3 / 2) (22 / 10))
#guard !decide (UValLe .conservative (1 / 2) (4 / 5) (3 / 2) (219 / 100))
#guard decide (UValLe .rss (1 / 2) (4 / 5) (3 / 2) (1773 / 1000))
#guard !decide (UValLe .rss (1 / 2) (4 / 5) (3 / 2) (1772 / 1000))
/- S = 123.4, D = 121: E = 2.4, so U_val + |E| = 4.6 exactly. -/
#guard decide (Cert.ValidationComparisonCheck .conservative (1234 / 10) 121 (1 / 2) (4 / 5)
  (3 / 2) (46 / 10))
#guard !decide (Cert.ValidationComparisonCheck .conservative (1234 / 10) 121 (1 / 2) (4 / 5)
  (3 / 2) (459 / 100))
/- Case 1A needs |E| ≥ 7 × 2.2 = 15.4: E = 19.4 yes, E = 2.4 no. -/
#guard Cert.isCase1A .conservative (1234 / 10) 104 (1 / 2) (4 / 5) (3 / 2)
#guard !Cert.isCase1A .conservative (1234 / 10) 121 (1 / 2) (4 / 5) (3 / 2)

end ValidationComparison

/- Order of accuracy: errors 4/1000 then 1/1000 at h = 1/8, 1/16: observed order 2. -/
#guard decide (Cert.OrderCheck (1 / 8) (1 / 16) (4 / 1000) (1 / 1000) 2 (1 / 10))
#guard !decide (Cert.OrderCheck (1 / 8) (1 / 16) (4 / 1000) (1 / 1000) 1 (1 / 10))
/- Errors 0.0021 and 0.001 give an observed order ≈ 1.07, not 2. -/
#guard !decide (Cert.OrderCheck (1 / 8) (1 / 16) (21 / 10000) (1 / 1000) 2 (1 / 10))

/- Area metric: two single values 1 and 3 give |1 − 3| = 2; equal samples give 0;
model {0, 1} against data {1, 2}: area 1/2 + 1/2 = 1. -/
#guard AreaMetric.areaSum [1] [1] [3] 1 [3] = 2
#guard AreaMetric.areaSum [1, 2] [1, 2] [1, 2] 1 [2] = 0
#guard AreaMetric.areaSum [0, 1] [0, 1] [1, 2] 0 [1, 2] = 1
#guard decide (AreaMetric.Breaks ([0, 1] ++ [0, 1] ++ [1, 2]) 0 [1, 2])
#guard Cert.breakpoints [3, 1, 2, 1, 3] = [1, 2, 3]
/- A probability box [0, 1] against data {0, 2}: the data lie outside only on [1, 2), by 1/2. -/
#guard AreaMetric.areaSum [0] [1] [0, 2] 0 [1, 2] = 1 / 2

/- ReLU network: max(0, x) − max(0, x − 1) clips x to [0, 1]. -/
def clip : List NeuralNet.Layer := [⟨[[1], [1]], [0, -1]⟩, ⟨[[1, -1]], [0]⟩]
#guard NeuralNet.eval clip [1 / 2] = [1 / 2]
#guard NeuralNet.eval clip [3] = [1]
/- On [−1, 2] interval propagation gives [−1, 2], although the outputs lie in [0, 1]: the bound
is sound but loose. The claim [−1, 2] passes (here split in three cells); [0, 1] without
splitting fails. -/
#guard NeuralNet.bounds clip [-1] [2] = ([-1], [2])
#guard decide (Cert.ReluBoundsCheck clip [-1] [2] [3] [-1] [2])
#guard !decide (Cert.ReluBoundsCheck clip [-1] [2] [1] [0] [1])
#guard (NeuralNet.cells [0, 0] [1, 1] [2, 2]).length = 4
/- `relu-proof`: one case split on the first hidden neuron (its `z` is variable `(1, 0)`) proves
the output at most 1 on [−1, 2]. Inactive (x ≤ 0): y = 0 − max(0, x − 1) ≤ 0. Active: a = z = x,
a₁ ≥ x − 1, so y = x − a₁ ≤ 1. The same tree does not prove 9/10 (false: y(1) = 1), nor does a
single leaf. -/
def clipQ (d : Rat) : NeuralNet.Farkas.Query := ⟨clip, [-1], [2], [1], d⟩
def clipT : NeuralNet.Farkas.PTree :=
  .split (1, 0) 0 (.leaf [(0, 1, 0, -1)])
    (.leaf [(0, 0, 0, -1), (0, 0, 1, 1), (3, 0, 0, -1), (1, 0, 1, 1), (0, 1, 0, -1)])
#guard NeuralNet.Farkas.check (NeuralNet.Farkas.prep (clipQ 1)) clipT
#guard !NeuralNet.Farkas.check (NeuralNet.Farkas.prep (clipQ (9 / 10))) clipT
#guard !NeuralNet.Farkas.check (NeuralNet.Farkas.prep (clipQ 1)) (.leaf [(0, 1, 0, -1)])
/- A negative multiplier on `a ≥ z` is refused. -/
#guard !NeuralNet.Farkas.check (NeuralNet.Farkas.prep (clipQ 1))
  (.split (1, 0) 0 (.leaf [(0, 1, 0, -1), (1, 0, 1, -1)])
    (.leaf [(0, 0, 0, -1), (0, 0, 1, 1), (3, 0, 0, -1), (1, 0, 1, 1), (0, 1, 0, -1)]))
/- A lemma: x − 1 ≤ 1, from the affine map (1 − z₁ + (z₁ − x + 1) = 2 − x ≥ 0 on [−1, 2]); the
false lemma x − 1 ≤ 1/2 is refused. A split of the input at 0 keeps every leaf valid. -/
#guard NeuralNet.Farkas.check (NeuralNet.Farkas.prep (clipQ 1))
  (.lemma (1, 1) true 1 [(0, 0, 1, -1)] clipT)
#guard !NeuralNet.Farkas.check (NeuralNet.Farkas.prep (clipQ 1))
  (.lemma (1, 1) true (1 / 2) [(0, 0, 1, -1)] clipT)
#guard NeuralNet.Farkas.check (NeuralNet.Farkas.prep (clipQ 1))
  (.split (0, 0) 0 clipT clipT)
/- `relu-float-bounds`: run in floating point, the propagated bounds are a little wider than in
exact arithmetic, so the exact claim [−1, 2] fails and [−1.001, 2.001] passes, in binary64 and in
binary16. Inputs up to 70000 may overflow binary16 (largest number 65504): refused whatever the
claim. -/
#guard !decide (Cert.ReluFloatCheck (.uniform .binary64) clip [-1] [2] [3] [-1] [2])
#guard decide (Cert.ReluFloatCheck (.uniform .binary64) clip [-1] [2] [3]
  [-1001 / 1000] [2001 / 1000])
#guard decide (Cert.ReluFloatCheck (.uniform .binary16) clip [-1] [2] [3] [-11 / 10] [21 / 10])
#guard !decide (Cert.ReluFloatCheck (.uniform .binary16) clip [0] [70000] [1] [-10 ^ 9] [10 ^ 9])
#guard decide (Cert.ReluFloatCheck (.uniform .binary32) clip [0] [70000] [1] [-10 ^ 9] [10 ^ 9])
#guard Float.Fmt.binary64.max = (2 - 2 / 2 ^ 53) * 2 ^ 1023
#guard (Cert.verifyReluFloatJson "{\"kind\":\"relu-float-bounds\",\"format\":\"binary8\",\
  \"layers\":[],\"inputLow\":[],\"inputHigh\":[],\"outputLow\":[],\"outputHigh\":[]}"
  |>.toOption.isNone)
/- Mixed precision: exact products and sums in binary64 give bounds no wider than binary64
throughout; rounding every output to E4M3 (8 bits) widens them past [−1.001, 2.001], and the
sums cannot be in E4M3 above 15 terms (here 1: accepted with a wide claim). -/
#guard decide (Cert.ReluFloatCheck ⟨none, .binary64, none⟩ clip [-1] [2] [3]
  [-1001 / 1000] [2001 / 1000])
#guard !decide (Cert.ReluFloatCheck ⟨none, .binary64, some .e4m3⟩ clip [-1] [2] [3]
  [-1001 / 1000] [2001 / 1000])
#guard decide (Cert.ReluFloatCheck ⟨none, .binary64, some .e4m3⟩ clip [-1] [2] [3] [-2] [3])

/- `quantized-net-bounds`: the six roundings at the ties ±1/2 and at 5/2. -/
#guard [NeuralNet.QRound.tiesToEven, .tiesUp, .tiesAway, .floor, .ceil, .towardZero].map
  (fun R => (R.toInt (1 / 2), R.toInt (-1 / 2), R.toInt (5 / 2))) =
  [(0, 0, 2), (1, 0, 3), (1, -1, 3), (0, -1, 2), (1, 0, 3), (0, 0, 2)]
/- One integer layer: `clamp(−128, 127, R((1 + 2x) / 4))` on x ∈ [0, 10]: the accumulator runs
over [1, 21], so the outputs over [0, 5] rounding ties away (0.25 → 0, 5.25 → 5); [1, 5] is
refused; an accumulator of 5 bits (at most 15) may overflow. -/
def qOne : List NeuralNet.QLayer := [⟨[[2]], [1], 0, [1 / 4], 0, -128, 127⟩]
#guard decide (Cert.QuantNetCheck .tiesAway (2 ^ 31 - 1) qOne [0] [10] [1] [0] [5])
#guard !decide (Cert.QuantNetCheck .tiesAway (2 ^ 31 - 1) qOne [0] [10] [1] [1] [5])
#guard !decide (Cert.QuantNetCheck .tiesAway (2 ^ 4 - 1) qOne [0] [10] [1] [-128] [127])
#guard NeuralNet.qEval .tiesAway qOne [10] = [5]
/- `net-graph-bounds`: a 3 × 3 image convolved with the 2 × 2 kernel [[1, 2], [3, 4]], no
padding, gives four outputs; the first reads pixels 0, 1, 3, 4. With padding 1, the corner
output reads only pixel 0 (weight 4). A 2 × 2 max pooling of a 4 × 4 image has 4 windows, the
first {0, 1, 4, 5}. -/
#guard (Cert.conv2dRows #[#[#[#[1, 2], #[3, 4]]]] 1 3 3 1 1 0 0).size = 4
#guard (Cert.conv2dRows #[#[#[#[1, 2], #[3, 4]]]] 1 3 3 1 1 0 0)[0]! =
  #[(0, 1), (1, 2), (3, 3), (4, 4)]
#guard (Cert.conv2dRows #[#[#[#[1, 2], #[3, 4]]]] 1 3 3 1 1 1 1)[0]! = #[(0, 4)]
#guard Cert.pool2dGroups 1 4 4 2 2 2 2 = #[#[0, 1, 4, 5], #[2, 3, 6, 7], #[8, 9, 12, 13],
  #[10, 11, 14, 15]]
/- A residual block on x ∈ [−1, 1]: y = relu(x) + x lies in [−1, 2], and leaky ReLU of slope
1/10 then max over the pair gives [−1/10, 2]. -/
def resid : List NeuralNet.GOp := [.relu 0, .add 1 0]
#guard decide (Cert.GraphNetCheck resid [-1] [1] [1] [-1] [2])
#guard !decide (Cert.GraphNetCheck resid [-1] [1] [1] [0] [2])
#guard decide (Cert.GraphNetCheck (resid ++ [.leaky 2 (1 / 10), .maxpool 3 #[#[0]]]) [-1] [1] [1]
  [-1 / 10] [2])
#guard !decide (Cert.GraphNetCheck [.leaky 0 (-1)] [-1] [1] [1] [1 / 10] [10])
/- The sigmoid at 0 is 1/2 exactly (e^0 = 1 is enclosed exactly), and tanh at 0 is 0; the
softmax of two equal entries is 1/2 each. Over [0, 1], the sigmoid lies within [1/2, 0.7311]
(σ(1) = 0.731058…). -/
#guard decide (Cert.GraphNetCheck [.sigmoid 0] [0] [0] [1] [1 / 2] [1 / 2])
#guard decide (Cert.GraphNetCheck [.tanh 0] [0] [0] [1] [0] [0])
#guard decide (Cert.GraphNetCheck [.softmax 0] [0, 0] [0, 0] [1, 1] [1 / 2, 1 / 2] [1 / 2, 1 / 2])
#guard decide (Cert.GraphNetCheck [.sigmoid 0] [0] [1] [1] [1 / 2] [7311 / 10000])
#guard !decide (Cert.GraphNetCheck [.sigmoid 0] [0] [1] [1] [1 / 2] [7310 / 10000])
/- `net-graph-slopes`: y = relu(2x) on x ∈ [−1, 1] has slopes in [0, 2]: Lipschitz 2 and
increasing hold, Lipschitz 1 and decreasing do not; on [1, 2] the slope is exactly 2; with a
sigmoid after it, the slopes are in [0, 1/2]. A softmax has no slopes. -/
def twoRelu : List NeuralNet.GOp := [.affine 0 #[#[(0, 2)]] #[0], .relu 1]
#guard decide (Cert.SlopesCheck twoRelu #[-1] #[1] #[#[2]] [(0, 0, true)])
#guard !decide (Cert.SlopesCheck twoRelu #[-1] #[1] #[#[1]] [])
#guard !decide (Cert.SlopesCheck twoRelu #[-1] #[1] #[] [(0, 0, false)])
#guard (NeuralNet.outSlopes twoRelu #[1] #[2]).2 = (#[#[2]], #[#[2]])
#guard decide (Cert.SlopesCheck (twoRelu ++ [.sigmoid 2]) #[-1] #[1] #[#[1 / 2]] [])
#guard !decide (Cert.SlopesCheck [.softmax 0] #[0] #[1] #[#[1]] [])

/- Cardiac: the bounds of cos (π c) contain the known values cos 0 = 1, cos π = −1,
cos (π / 2) = 0, cos (π / 3) = 1/2. -/
#guard TrigBounds.cosPiLo 0 ≤ 1 ∧ 1 ≤ TrigBounds.cosPiHi 0
#guard TrigBounds.cosPiLo 1 ≤ -1 ∧ -1 ≤ TrigBounds.cosPiHi 1
#guard TrigBounds.cosPiLo (1 / 2) ≤ 0 ∧ 0 ≤ TrigBounds.cosPiHi (1 / 2)
#guard TrigBounds.cosPiLo (1 / 3) ≤ 1 / 2 ∧ 1 / 2 ≤ TrigBounds.cosPiHi (1 / 3)
#guard TrigBounds.cosPiHi (1 / 3) - TrigBounds.cosPiLo (1 / 3) < 1 / 10 ^ 15
/- The FDA parameters β = −1.1, −5.9, −8.6 are proved in `CardiacTestProblems`. -/
example := CardiacTestProblems.fda_beta_3d
/- Cardiac with bath (FDA 2023, Section 3.3): `a = α / σ_e = α π² (1 + √2) / 1.1 ≈ 0.2166121`,
bounded within 10⁻¹⁰; the grounded reference is `0` at `x = −1`, and its bounds contain `0`. -/
#guard decide (21661 / 100000 < Cert.CardiacBath.aIv.lo ∧ Cert.CardiacBath.aIv.hi < 21662 / 100000)
#guard decide (Cert.CardiacBath.aIv.hi - Cert.CardiacBath.aIv.lo < 1 / 10 ^ 10)
example (T : ℚ) := Cert.CardiacBath.exactPhi_ground T
#guard decide (Interval.MemQ 0 (Cert.CardiacBath.phiIv 1
  (-1, TrigBounds.cosPiLoQ (-1), TrigBounds.cosPiHiQ (-1))))

/- Activation time at 0 mV: the trace crosses between (1, −40) and (2, 20), at 1 + 40/60 = 5/3.
A trace that starts above the threshold has no activation. -/
#guard ActionPotential.activation 0 [(0, -80), (1, -40), (2, 20)] = some (5 / 3)
#guard ActionPotential.activation 0 [(0, 10), (1, 20)] = none
/- APD90: rest −80, peak 20, level 20 − 0.9 × 100 = −70, reached at t = 3 after the peak;
activation at 0.8, so APD90 = 2.2. -/
#guard ActionPotential.apd 0 (9 / 10) [(0, -80), (1, 20), (2, 20), (3, -70), (4, -80)] =
  some (11 / 5)
/- Conduction velocity: 5 mm in 5 ms is 1 mm/ms; 1.1 is refused with tolerance 0.05. -/
#guard decide (ActionPotential.VelocityOk 25 5 1 0)
#guard !decide (ActionPotential.VelocityOk 25 5 (11 / 10) (1 / 20))

/- Guccione law: under a pure fibre shear `F = I + 0.1 e₁e₂`, `E₁₂ = E₂₁ = 0.05`,
`E₂₂ = 0.005`, so `Q = 4·2·0.05² + 2·0.005² = 0.02005` with the Land 2015 problem 1 parameters,
and the stress `S₁₂ = 2·4·0.05·e^Q ≈ 0.40810`. -/
section NiedererBenchmark

open NiedererBenchmark

/- Niederer et al. (2011), Table 3: the monodomain conductivities 0.17 · 0.62 / 0.79 and
0.019 · 0.24 / 0.259 S/m. -/
#guard sigmaLong = 527 / 3950
#guard sigmaTrans = 114 / 6475
#guard Cert.setupAll 0 (setup.map (·.2))
/- The intracellular conductivity along the fibres is refused, and named. -/
#guard !Cert.setupAll (1 / 1000) ((setup.map (·.2)).set 8 (17 / 100))
#guard (Cert.setupHint (1 / 1000) "sigmaLong" (17 / 100)).length > 0
#guard (Cert.setupHint (1 / 1000) "chi" 1400).length > 0
/- P8 at 140 ms on 0.2 mm and 139 ms on 0.1 mm, order 2: GCI = 3 · 1 / 3 = 1 ms. -/
#guard decide (Cert.NiedererCheck 0 (setup.map (·.2))
  [(1 / 5, 1 / 100, 140), (1 / 10, 1 / 100, 139)] 2 (1 / 100) 139 140 1)
#guard !decide (Cert.NiedererCheck 0 (setup.map (·.2))
  [(1 / 5, 1 / 100, 140), (1 / 10, 1 / 100, 139)] 2 (1 / 100) 139 140 (99 / 100))
/- A space step that is not the benchmark's is refused. -/
#guard !Cert.runsAll [(1 / 4, 1 / 100, 140)]

end NiedererBenchmark

section Guccione
open Englib.Guccione
private def landP1 : Params := ⟨2, 8, 2, 4⟩
private def shearF : M3 := fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then 1 / 10 else 0
#guard qOf landP1 (strain shearF) = 401 / 20000
#guard 40810 / 100000 < stressLo landP1 (strain shearF) 0 1 ∧
  stressHi landP1 (strain shearF) 0 1 < 40811 / 100000
#guard decide (det shearF = 1)
/- Uniaxial fibre stretch: unstretched, the nominal stress is the active tension alone; at
λ = 1.1 it is ≈ 2.200628 kPa with the problem 1 parameters. -/
#guard uniLo landP1 0 1 = 0 ∧ uniHi landP1 60 1 = 60
#guard 2200627 / 1000000 < uniLo landP1 0 (11 / 10) ∧ uniHi landP1 0 (11 / 10) < 2200629 / 1000000
end Guccione

section PCMM

open Credibility

/- PCMM, SAND2007-5948, Tables 2 and 4: assessed [1, 2, 1, 0, 1, 0] against required
[2, 2, 1, 2, 2, 3] colours the rows yellow, green, green, pink, yellow, red. -/
#guard ([1, 2, 1, 0, 1, 0].zip [2, 2, 1, 2, 2, 3] : List (ℚ × ℚ)).map (fun p => colour p.1 p.2) =
  [.yellow, .green, .green, .pink, .yellow, .red]
#guard !decide (Cert.PcmmCheck [1, 2, 1, 0, 1, 0] [2, 2, 1, 2, 2, 3])
#guard decide (Cert.PcmmCheck [2, 2, 1, 2, 2, 3] [2, 2, 1, 2, 2, 3])
#guard !decide (Credibility.InScale (15 / 100))
#guard decide (Credibility.InScale (15 / 10))
/- SAND2007-5948, Eq. (1), on the scores of its Table 2: [min, mean, max] = [0, 5/6, 2]. -/
#guard Credibility.triple [1, 2, 1, 0, 1, 0] = (0, 5 / 6, 2)

/- NASA-STD-7009B: five capability factors against thresholds of 2; levels 1 and 0 leave gaps
of 1 and 2. -/
#guard decide (Cert.NasaCheck 5 [2, 3, 2, 2, 3] [2, 2, 2, 2, 2])
#guard !decide (Cert.NasaCheck 5 [2, 3, 1, 0, 3] [2, 2, 2, 2, 2])
#guard !decide (Cert.NasaCheck 6 [2, 3, 2, 2, 3] [2, 2, 2, 2, 2])
#guard !decide (Cert.NasaCheck 5 [5, 3, 2, 2, 3] [2, 2, 2, 2, 2])
#guard ([2, 3, 1, 0, 3].zip [2, 2, 2, 2, 2]).map (fun p => nasaGap p.1 p.2) = [0, 0, 1, 2, 0]

/- FDA 2023 guidance, Figure 2: medium influence and low consequence give low-medium; a goal 2
below the commensurate level 3 needs a rationale; an assessed level must reach the goal. -/
#guard riskName (fda2023Risk 1 0) = "low-medium"
#guard riskName (fda2023Risk 2 2) = "high"
#guard decide (GridMonotone fda2023Grid)
#guard !decide (GridMonotone [[0, 1, 2], [1, 0, 3], [2, 3, 4]])
#guard decide (FactorOk ⟨5, 3, some 2, none, true⟩)
#guard !decide (FactorOk ⟨5, 3, some 2, none, false⟩)
#guard !decide (FactorOk ⟨4, 3, some 4, some 3, false⟩)
#guard decide (FactorOk ⟨4, 3, some 3, some 4, false⟩)

end PCMM

end Englib.Tests
