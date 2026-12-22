/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.Statistics.Binomial.Defs

/-!
# Tests: exact binomial tails

`Englib.Statistics.binomCdf` against Python's exact `Fraction` sums
`Σ comb(n, i) p^i (1 − p)^(n − i)`: the exact values are long, so each test compares the reduced
numerator and denominator modulo the prime `10^9 + 7`. Then the edge cases `p = 0`, `p = 1`,
`k ≥ n` and no trial, and the zero-failure test.
-/

open Englib.Statistics

#guard (binomCdf 59 0 ((1 : Rat) / 20)).num % 1000000007 == 915675972
#guard (binomCdf 59 0 ((1 : Rat) / 20)).den % 1000000007 == 867520856
#guard (binomCdf 200 2 ((33 : Rat) / 1250)).num % 1000000007 == 401325632
#guard (binomCdf 200 2 ((33 : Rat) / 1250)).den % 1000000007 == 276290410
#guard (binomCdf 10 10 ((1 : Rat) / 3)).num % 1000000007 == 1
#guard (binomCdf 10 10 ((1 : Rat) / 3)).den % 1000000007 == 1
#guard (binomCdf 0 0 ((1 : Rat) / 2)).num % 1000000007 == 1
#guard (binomCdf 0 0 ((1 : Rat) / 2)).den % 1000000007 == 1
#guard (binomCdf 5 2 ((0 : Rat) / 1)).num % 1000000007 == 1
#guard (binomCdf 5 2 ((0 : Rat) / 1)).den % 1000000007 == 1
#guard (binomCdf 5 2 ((1 : Rat) / 1)).num % 1000000007 == 0
#guard (binomCdf 5 2 ((1 : Rat) / 1)).den % 1000000007 == 1
#guard (binomCdf 80 2 ((1 : Rat) / 100)).num % 1000000007 == 300741039
#guard (binomCdf 80 2 ((1 : Rat) / 100)).den % 1000000007 == 65865116
#guard (binomCdf 30 3 ((7 : Rat) / 100)).num % 1000000007 == 321170141
#guard (binomCdf 30 3 ((7 : Rat) / 100)).den % 1000000007 == 824499594
#guard binomCdf 10 10 (1 / 3) == 1
#guard binomCdf 0 0 (1 / 2) == 1
#guard binomCdf 5 2 0 == 1
#guard binomCdf 5 2 1 == 0
-- the zero-failure test: 59 trials show 5% at 95%, 58 do not
#guard binomCdf 59 0 (1 / 20) ≤ 1 / 20 && !(binomCdf 58 0 (1 / 20) ≤ 1 / 20)
-- `choose` is the binomial coefficient on a few values
#guard (List.range 11).map (choose 10) == [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1]
#guard choose 5 7 == 0
