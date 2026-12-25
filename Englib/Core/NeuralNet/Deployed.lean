/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Deployed.Defs
public import Englib.Core.NeuralNet.FloatGap

/-!
# Claims on a network as deployed

A property proved of a network in exact arithmetic (`Englib.Core.NeuralNet.Farkas`) holds for the
network as it runs, in floating point or in integers, only up to the distance between the two at
the same input (`Englib.Core.NeuralNet.FloatGap`, `Englib.Core.NeuralNet.QuantGap`). This module
joins them: when output `k` as deployed is within `G_k` of the exact one, a claim `c · y ≤ d'` on
the exact outputs gives `c · y' ≤ d' + Σ |c_k| G_k` on the deployed ones. So a claim `c · y' ≤ d`
on the deployed network follows from the stricter claim with `d' = d − Σ |c_k| G_k` on the exact
one.

## Main definitions

* `NeuralNet.Deployed.claimsOk`, `NeuralNet.Deployed.anyOk` (in `Deployed.Defs`): the claims on the
  deployed outputs are covered by those on the exact outputs.

## Main statements

* `NeuralNet.Deployed.claims_of_near`: **claims that must all hold carry over to the deployed
  outputs**.
* `NeuralNet.Deployed.any_of_near`: the same when at least one claim must hold.

## Tags

neural network, deployment, floating point, quantisation, margin, verification

## Summary

- Contents: claims on a network as deployed, from claims on the exact network and the gaps between
- Results: **a claim proved with a margin of `Σ |c_k| G_k` holds for every output within the gaps
  `G` of the exact one**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Deployed

open Farkas (AnyClaim)

/-- **Claims that must all hold carry over**: `y'` within `G` of `y`, and the claims `qs` true of
`y`, give the claims `ps` true of `y'`. -/
theorem claims_of_near {G y y' : List ℚ} (hn : Near y' y G) : ∀ {ps qs : List (List ℚ × ℚ)},
    claimsOk G ps qs = true → (∀ q ∈ qs, dot q.1 y ≤ q.2) → ∀ p ∈ ps, dot p.1 y' ≤ p.2
  | [], [], _, _ => by simp
  | p :: ps, q :: qs, h, hq => by
    simp only [claimsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · have h4 := (abs_le.1 (dot_sub_le r.1 y' y G hn)).2
      have h5 := hq q (by simp)
      rw [← h1] at h5
      linarith
    · exact claims_of_near hn h3 (fun q' hq' => hq q' (by simp [hq'])) r hr

/-- **At least one claim carries over**: `y'` within `G` of `y`, and one of the claims `qs` true of
the input `x` and `y`, give one of the claims `ps` true of `x` and `y'`. -/
theorem any_of_near {G x y y' : List ℚ} (hn : Near y' y G) : ∀ {ps qs : List AnyClaim},
    anyOk G ps qs = true → (∃ q ∈ qs, q.Holds x y) → ∃ p ∈ ps, p.Holds x y'
  | [], [], _, h => by simp at h
  | p :: ps, q :: qs, h, hq => by
    simp only [anyOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨r, hr, hh⟩ := hq
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨p, by simp, ?_⟩
      have h6 := (abs_le.1 (dot_sub_le p.c y' y G hn)).2
      unfold AnyClaim.Holds at hh ⊢
      rw [← h1, ← h2, ← h3] at hh
      split_ifs at hh ⊢ <;> linarith
    · obtain ⟨p', hp', hh'⟩ := any_of_near hn h5 ⟨r, hr, hh⟩
      exact ⟨p', by simp [hp'], hh'⟩

end Deployed

end NeuralNet

end Englib
