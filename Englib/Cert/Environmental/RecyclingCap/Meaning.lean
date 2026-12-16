/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.RecyclingCap
public import Englib.Environmental.LifeCycle

/-!
# Recycling cap certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRecyclingCap.total_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **After any number of rounds the total use is at most the bound.** -/
theorem VerifiedRecyclingCap.total_le (V : VerifiedRecyclingCap) (n : ℕ) :
    V.m * ∑ k ∈ Finset.range n, V.r ^ k ≤ V.M := by
  obtain ⟨hm, h0, h1, h⟩ := V.ok
  refine le_trans ?_ h
  have := mul_le_mul_of_nonneg_left (LifeCycle.recycle h0 h1 n) hm
  rwa [mul_one_div] at this

end Englib.Cert
