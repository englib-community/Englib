/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Binomial tails: definitions

The definitions of `Englib.Core.Statistics.Binomial` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Statistics

/-- The binomial coefficient `n choose i`, computed as `∏ (n − j) / (j + 1)`, each division
exact (`Englib.Statistics.choose_eq` proves it is Mathlib's `Nat.choose`). -/
def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => choose n i * (n - i) / (i + 1)

/-- The probability of exactly `i` failures in `n` independent trials, each failing with
probability `p`: `C(n, i) p^i (1 − p)^(n − i)`. -/
def binomPmf (n i : Nat) (p : Rat) : Rat :=
  (choose n i : Rat) * p ^ i * (1 - p) ^ (n - i)

/-- The probability of at most `k` failures in `n` independent trials, each failing with
probability `p`: `Σ_{i ≤ k} C(n, i) p^i (1 − p)^(n − i)`. -/
def binomCdf (n k : Nat) (p : Rat) : Rat :=
  (List.ofFn fun (i : Fin (k + 1)) => binomPmf n i p).sum

end Statistics

end Englib
