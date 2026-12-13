/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.List.FinRange

/-!
# Mix-ups: can a part go in the wrong place, or the wrong way round?

Each part (or plug, or connector) has a *fit key*: what decides where it fits, such as a
connector's family, pin count and coding, or a part's shape. Two different parts with the same
fit key can be swapped by mistake if a fitter can reach both places. A part whose direction
matters must also be keyed, so that it cannot go in the wrong way round.

A *zone* is a group of parts that are within reach of each other (an engine bay, a cabinet).

## Main definitions

* `MixUps.Way`: `any` (works either way), `keyed` (fits one way only), `unkeyed` (direction
  matters but nothing stops the wrong way).
* `MixUps.Check`: in each zone, the part a fit key names (`rep`) is the part with that key; no
  part is `unkeyed`.

## Main statements

* `MixUps.no_swap`: **in a zone, two parts with the same fit key are the same part**, so no part
  fits another's place.
* `MixUps.right_way`: **every part works either way or fits one way only.**

## Implementation notes

The witness `rep` names, for each zone and key, the one part with that key: one look-up per
part, no comparison of pairs. Whether a key really keeps a part out is the designer's claim (the
fit keys are data).

## Tags

mistake-proofing, poka-yoke, connector, keying, assembly

## Summary

- Contents: mistake-proofing: plugs and parts that could be swapped or turned round
- Results: **no part fits another's place; none goes in the wrong way round**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.MixUps

/-- Which way round a part can go. -/
inductive Way where
  /-- It works either way round. -/
  | any
  /-- It fits one way only. -/
  | keyed
  /-- Its direction matters, but nothing stops the wrong way. -/
  | unkeyed
  deriving DecidableEq, Repr, Inhabited

variable {n : ℕ}

/-- **The exact check.** In each zone, `rep` gives back each part from its key; no part is
`unkeyed`. -/
def Check (key : Fin n → String) (way : Fin n → Way) (zones : Array (Array (Fin n)))
    (rep : ℕ → String → Fin n) : Prop :=
  (∀ z ∈ List.range zones.size, ∀ a ∈ zones.getD z #[], rep z (key a) = a) ∧
    ∀ a ∈ List.finRange n, way a ≠ .unkeyed

/-- The check, decided by plain loops (fast on long lists). -/
instance (key : Fin n → String) (way : Fin n → Way) (zones : Array (Array (Fin n)))
    (rep : ℕ → String → Fin n) : Decidable (Check key way zones rep) :=
  decidable_of_iff ((List.range zones.size).all (fun z =>
      (zones.getD z #[]).toList.all fun a => rep z (key a) == a) = true ∧
      (List.finRange n).all (fun a => way a != .unkeyed) = true)
    (by simp only [Check, List.all_eq_true, Array.mem_toList_iff, beq_iff_eq, bne_iff_ne,
      ne_eq])

variable {key : Fin n → String} {way : Fin n → Way} {zones : Array (Array (Fin n))}
  {rep : ℕ → String → Fin n}

/-- **In a zone, two parts with the same fit key are the same part.** -/
theorem no_swap (h : Check key way zones rep) {z : ℕ} (hz : z < zones.size) {a b : Fin n}
    (ha : a ∈ zones.getD z #[]) (hb : b ∈ zones.getD z #[]) (hab : key a = key b) : a = b := by
  have h1 := h.1 z (List.mem_range.2 hz) a ha
  have h2 := h.1 z (List.mem_range.2 hz) b hb
  rw [← h1, ← h2, hab]

/-- **Every part works either way round or fits one way only.** -/
theorem right_way (h : Check key way zones rep) (a : Fin n) : way a = .any ∨ way a = .keyed := by
  have := h.2 a (List.mem_finRange a)
  cases hw : way a with
  | any => exact Or.inl rfl
  | keyed => exact Or.inr rfl
  | unkeyed => exact absurd hw this

end Englib.MixUps
