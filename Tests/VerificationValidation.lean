/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: verification and validation (order of accuracy, grid convergence, area metric, ReLU
networks, cardiac test problems, PCMM)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

section GridConvergence

open Verification.GridConvergence

/- Grid convergence, Oberkampf and Roy (2010), Table 8.1. Results 0.9706, 0.9724, 0.9796 with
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

section ValidationComparison

open Comparison

/- Roache (2017), Eq. (4): U_num = 0.5, U_input = 0.8, U_D = 1.5 give U_val = 0.5 + √2.89 = 2.2
exactly; Eq. (3) gives √3.14 ≈ 1.772. -/
#guard decide (UValLe .roache2017 (1 / 2) (4 / 5) (3 / 2) (22 / 10))
#guard !decide (UValLe .roache2017 (1 / 2) (4 / 5) (3 / 2) (219 / 100))
#guard decide (UValLe .rss (1 / 2) (4 / 5) (3 / 2) (1773 / 1000))
#guard !decide (UValLe .rss (1 / 2) (4 / 5) (3 / 2) (1772 / 1000))
/- S = 123.4, D = 121: E = 2.4, so U_val + |E| = 4.6 exactly. -/
#guard decide (Cert.ValidationComparisonCheck .roache2017 (1234 / 10) 121 (1 / 2) (4 / 5)
  (3 / 2) (46 / 10))
#guard !decide (Cert.ValidationComparisonCheck .roache2017 (1234 / 10) 121 (1 / 2) (4 / 5)
  (3 / 2) (459 / 100))
/- Case 1A (Eq. (8)) needs |E| ≥ 7 × 2.2 = 15.4: E = 19.4 yes, E = 2.4 no. -/
#guard Cert.isCase1A .roache2017 (1234 / 10) 104 (1 / 2) (4 / 5) (3 / 2)
#guard !Cert.isCase1A .roache2017 (1234 / 10) 121 (1 / 2) (4 / 5) (3 / 2)

end ValidationComparison

/- Order of accuracy: errors 4/1000 then 1/1000 at h = 1/8, 1/16: observed order 2. -/
#guard decide (Cert.OrderCheck (1 / 8) (1 / 16) (4 / 1000) (1 / 1000) 2 (1 / 10))
#guard !decide (Cert.OrderCheck (1 / 8) (1 / 16) (4 / 1000) (1 / 1000) 1 (1 / 10))
/- Errors 0.0021 and 0.001 give an observed order ≈ 1.07, not 2. -/
#guard !decide (Cert.OrderCheck (1 / 8) (1 / 16) (21 / 10000) (1 / 1000) 2 (1 / 10))

/- Area metric, Eq. (12.52): two single values 1 and 3 give |1 − 3| = 2; equal samples give 0;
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

/- Cardiac: the bounds of cos (π c) contain the known values cos 0 = 1, cos π = −1,
cos (π / 2) = 0, cos (π / 3) = 1/2. -/
#guard TrigBounds.cosPiLo 0 ≤ 1 ∧ 1 ≤ TrigBounds.cosPiHi 0
#guard TrigBounds.cosPiLo 1 ≤ -1 ∧ -1 ≤ TrigBounds.cosPiHi 1
#guard TrigBounds.cosPiLo (1 / 2) ≤ 0 ∧ 0 ≤ TrigBounds.cosPiHi (1 / 2)
#guard TrigBounds.cosPiLo (1 / 3) ≤ 1 / 2 ∧ 1 / 2 ≤ TrigBounds.cosPiHi (1 / 3)
#guard TrigBounds.cosPiHi (1 / 3) - TrigBounds.cosPiLo (1 / 3) < 1 / 10 ^ 15
/- The FDA parameters β = −1.1, −5.9, −8.6 are proved in `CardiacTestProblems`. -/
example := CardiacTestProblems.fda_beta_3d

section PCMM

open Credibility

/- PCMM, Oberkampf and Roy (2010), Table 15.4: assessed [1, 2, 1, 0, 1, 0] against required
[2, 2, 1, 2, 2, 3] colours the rows yellow, green, green, pink, yellow, red. -/
#guard ([1, 2, 1, 0, 1, 0].zip [2, 2, 1, 2, 2, 3] : List (ℚ × ℚ)).map (fun p => colour p.1 p.2) =
  [.yellow, .green, .green, .pink, .yellow, .red]
#guard !decide (Cert.PcmmCheck [1, 2, 1, 0, 1, 0] [2, 2, 1, 2, 2, 3])
#guard decide (Cert.PcmmCheck [2, 2, 1, 2, 2, 3] [2, 2, 1, 2, 2, 3])
#guard !decide (Credibility.InScale (15 / 100))
#guard decide (Credibility.InScale (15 / 10))
/- Eq. (15.1) on the scores of Table 15.2: [min, mean, max] = [0, 5/6, 2]. -/
#guard Credibility.triple [1, 2, 1, 0, 1, 0] = (0, 5 / 6, 2)

/- NASA-STD-7009B: five capability factors against thresholds of 2; levels 1 and 0 leave gaps
of 1 and 2. -/
#guard decide (Cert.NasaCheck 5 [2, 3, 2, 2, 3] [2, 2, 2, 2, 2])
#guard !decide (Cert.NasaCheck 5 [2, 3, 1, 0, 3] [2, 2, 2, 2, 2])
#guard !decide (Cert.NasaCheck 6 [2, 3, 2, 2, 3] [2, 2, 2, 2, 2])
#guard !decide (Cert.NasaCheck 5 [5, 3, 2, 2, 3] [2, 2, 2, 2, 2])
#guard ([2, 3, 1, 0, 3].zip [2, 2, 2, 2, 2]).map (fun p => nasaGap p.1 p.2) = [0, 0, 1, 2, 0]

end PCMM

end Englib.Tests
