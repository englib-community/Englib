/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.IntRange
public import Englib.Core.IntRange

/-!
# Integer ranges and case tables: what a verified certificate means

The theorems about verified `integer-ranges` and `integer-cases` certificates, apart from the
checker so that the checker runs without them.

## Main statements

* `Cert.VerifiedIntegerRanges.no_overflow`, `Cert.VerifiedIntegerRanges.loop`,
  `Cert.VerifiedIntegerRanges.initial_mem`, `Cert.VerifiedIntegerCases.unique`.
-/

@[expose] public section

namespace Englib.Cert

open Englib.IntRange Englib.IntRange.Program

/-- **No overflow**: for all values of the variables within their ranges, every node with a
declared range (its type) stays in it, and every next value of a state variable stays in that
variable's range. -/
theorem VerifiedIntegerRanges.no_overflow (V : VerifiedIntegerRanges) {v : Nat → Int}
    (hv : ∀ x < V.P.nV, Mem (v x) (V.P.rangeCell x)) : V.P.Good v :=
  check_sound V.ok hv

/-- **At every pass of the loop**: starting within the ranges, with inputs within their ranges
at each pass and the state updated by its nodes, the values stay within their ranges and every
declared range holds, at every pass. -/
theorem VerifiedIntegerRanges.loop (V : VerifiedIntegerRanges) (s : Nat → Nat → Int)
    (h0 : ∀ x < V.P.nV, Mem (s 0 x) (V.P.rangeCell x))
    (hstep : ∀ n, ∀ x < V.P.nV,
      (∃ i, (x, i) ∈ V.P.next ∧ s (n + 1) x = (V.P.values (s n)).getD i 0) ∨
        Mem (s (n + 1) x) (V.P.rangeCell x)) (n : Nat) :
    (∀ x < V.P.nV, Mem (s n x) (V.P.rangeCell x)) ∧ V.P.Good (s n) :=
  run_valid V.ok s h0 hstep n

/-- The initial values given lie within their ranges (so a loop started there satisfies the
first hypothesis of `loop` for those variables). -/
theorem VerifiedIntegerRanges.initial_mem (V : VerifiedIntegerRanges) {x : Nat} {k : Int}
    (h : (x, k) ∈ V.init) : Mem k (V.P.rangeCell x) := by
  have := List.all_eq_true.1 V.okInit _ h
  simp only [Program.sub, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, this.2⟩

/-- **Exactly one case** applies at every integer point of the domain: no gap, no overlap. -/
theorem VerifiedIntegerCases.unique (V : VerifiedIntegerCases) {v : Nat → Int}
    (hv : ∀ x < V.T.nV, Mem (v x) (V.T.rangeCell x)) :
    ∃ k, V.T.In k v ∧ ∀ k', V.T.In k' v → k' = k :=
  Table.check_sound V.ok hv

end Englib.Cert
