/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.FailureTolerance.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.List.GetD

/-!
# Networks that survive k failures

A supply must reach a user (power to a hospital, water to a district, data to a control room)
even when parts of the network fail: cables are cut, breakers trip, pumps stop. A network
survives any `k` failures of its links if it has `k + 1` routes from the source to the user
that share no link: `k` failures hit at most `k` of them, so one is left (the same for parts,
with routes that share no part between the ends). The other way, a set of `c` links whose
loss separates the user from the source shows that `c` failures can cut it. By Menger's
theorem, the most disjoint routes and the fewest links of such a cut are equal, so the two
certificates meet; the checker only needs to check each.

## Main definitions

* `FailureTolerance.Walks N s t r`: route `r` goes from `s` to `t` through links of `N`.
* `LinkDisjoint`, `PartDisjoint`: no link (part between the ends) belongs to two routes,
  shown by the route that owns each.
* `LinkCut`, `PartCut`: removing a set separates `t` from `s`, shown by the side of each part.

## Main statements

* `survives_links`: **with `k + 1` routes sharing no link, any `k` failed links leave a route
  that uses none of them.**
* `survives_parts`: the same for failed parts (other than the ends).
* `cut_links`, `cut_parts`: **every route from `s` to `t` uses a link (a part) of the cut.**

## Implementation notes

The links work both ways. Failures are of links or of parts, not mixed: a cable can be modelled
as a part between its two ends. The claim is about connection, not capacity: that the route
left carries the whole demand (cable ratings, pump heads) is a separate check.

## Tags

redundancy, disjoint paths, Menger's theorem, minimum cut, k failures, fault tolerance

## Summary

- Contents: networks that keep a source and a user connected when parts fail
- Results: **any `k` failures leave a route** (from `k + 1` disjoint routes); **a cut of `c`
  elements separates them**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.FailureTolerance

open SinglePoints Finset

variable {n : ℕ}

/-- Route `j` of a list, for `j` below its length, is in the list. -/
theorem routeAt_mem {routes : List (Route n)} {j : ℕ} (hj : j < routes.length) :
    routeAt routes j ∈ routes := by
  simp only [routeAt, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-- **Any `k` failed links leave a route**: with routes that share no link, for every set `F`
of failed links smaller than the number of routes, some route uses no link of `F`. -/
theorem survives_links {N : Net n} {s t : Fin n} {routes : List (Route n)} {owner : ℕ → ℕ}
    (hw : ∀ r ∈ routes, Walks N s t r) (hd : LinkDisjoint routes owner) (F : Finset ℕ)
    (hF : F.card < routes.length) : ∃ r ∈ routes, Walks N s t r ∧ ∀ i ∈ r.2, i ∉ F := by
  have hc : (F.image owner).card < (range routes.length).card := by
    rw [card_range]; exact (card_image_le).trans_lt hF
  obtain ⟨j, hj, hjF⟩ := exists_mem_notMem_of_card_lt_card hc
  have hjl := mem_range.1 hj
  refine ⟨routeAt routes j, routeAt_mem hjl, hw _ (routeAt_mem hjl), fun i hi hiF => hjF ?_⟩
  rw [← hd j (List.mem_range.2 hjl) i hi]
  exact mem_image_of_mem owner hiF

/-- **Any `k` failed parts leave a route**: with routes that share no part between their ends,
for every set `F` of failed parts smaller than the number of routes, some route has no part of
`F` between its ends. -/
theorem survives_parts {N : Net n} {s t : Fin n} {routes : List (Route n)}
    {owner : Fin n → ℕ} (hw : ∀ r ∈ routes, Walks N s t r) (hd : PartDisjoint routes owner)
    (F : Finset (Fin n)) (hF : F.card < routes.length) :
    ∃ r ∈ routes, Walks N s t r ∧ ∀ x ∈ inner r, x ∉ F := by
  have hc : (F.image owner).card < (range routes.length).card := by
    rw [card_range]; exact (card_image_le).trans_lt hF
  obtain ⟨j, hj, hjF⟩ := exists_mem_notMem_of_card_lt_card hc
  have hjl := mem_range.1 hj
  refine ⟨routeAt routes j, routeAt_mem hjl, hw _ (routeAt_mem hjl), fun x hx hxF => hjF ?_⟩
  rw [← hd j (List.mem_range.2 hjl) x hx]
  exact mem_image_of_mem owner hxF

/-- A link that `stepsOk` uses joins the two parts of its step. -/
theorem step_link {N : Net n} {u v : Fin n} {i : ℕ}
    (h : (N.links[i]? == some (u, v) || N.links[i]? == some (v, u)) = true) :
    i < N.links.size ∧ ((u, v) ∈ N.links[i]? ∨ (v, u) ∈ N.links[i]?) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact ⟨(Array.getElem?_eq_some_iff.1 h).1, Or.inl (by simp [h])⟩
  · exact ⟨(Array.getElem?_eq_some_iff.1 h).1, Or.inr (by simp [h])⟩

/-- Along a route whose every step keeps the side, every part is on the side of the first. -/
theorem walk_side {N : Net n} (side : Fin n → Bool) (good : ℕ → Prop)
    (hstep : ∀ i u v, good i → i < N.links.size →
      ((u, v) ∈ N.links[i]? ∨ (v, u) ∈ N.links[i]?) → side u = side v) :
    ∀ (rest : List (Fin n)) (u : Fin n) (q : List ℕ), N.stepsOk (u :: rest) q = true →
      (∀ i ∈ q, good i) → ∀ x ∈ u :: rest, side x = side u := by
  intro rest
  induction rest with
  | nil => intro u q _ _ x hx; rw [List.mem_singleton.1 hx]
  | cons v rest ih =>
    intro u q h hg x hx
    cases q with
    | nil => simp [Net.stepsOk] at h
    | cons i is =>
      simp only [Net.stepsOk, Bool.and_eq_true] at h
      obtain ⟨hi, hor⟩ := step_link h.1
      have huv := hstep i u v (hg i List.mem_cons_self) hi hor
      have := ih v is h.2 (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      rcases List.mem_cons.1 hx with e | e
      · rw [e]
      · rw [this x e, huv]

/-- The parts of a route from `s` to `t` start with `s` and contain `t`. -/
theorem walks_shape {N : Net n} {s t : Fin n} {r : Route n} (h : Walks N s t r) :
    ∃ rest, r.1 = s :: rest ∧ t ∈ r.1 := by
  obtain ⟨-, hh, hl⟩ := h
  obtain ⟨rest, e⟩ : ∃ rest, r.1 = s :: rest := by
    cases e : r.1 with
    | nil => rw [e] at hh; exact absurd hh (by simp)
    | cons a rest => rw [e, List.head?_cons, Option.some.injEq] at hh; exact ⟨rest, by rw [hh]⟩
  exact ⟨rest, e, List.mem_of_getLast? hl⟩

/-- **Every route from `s` to `t` uses a link of the cut.** -/
theorem cut_links {N : Net n} {s t : Fin n} {cut : List ℕ} {side : Fin n → Bool}
    (hc : LinkCut N s t cut side) {r : Route n} (hw : Walks N s t r) : ∃ i ∈ r.2, i ∈ cut := by
  by_contra hno
  push Not at hno
  obtain ⟨rest, e, ht⟩ := walks_shape hw
  have hs := walk_side side (fun i => i ∉ cut)
    (fun i u v hg hi hor => by
      rcases hor with h | h
      · exact hc.2.2 i (List.mem_range.2 hi) hg _ h
      · exact (hc.2.2 i (List.mem_range.2 hi) hg _ h).symm)
    rest s r.2 (e ▸ hw.1) hno t (e ▸ ht)
  rw [hc.1, hc.2.1] at hs
  exact absurd hs (by decide)

/-- **Every route from `s` to `t` passes through a part of the cut** (between its ends, since
`s` and `t` are not in the cut). -/
theorem cut_parts {N : Net n} {s t : Fin n} {cut : List (Fin n)} {side : Fin n → Bool}
    (hc : PartCut N s t cut side) {r : Route n} (hw : Walks N s t r) : ∃ x ∈ r.1, x ∈ cut := by
  by_contra hno
  push Not at hno
  obtain ⟨rest, e, ht⟩ := walks_shape hw
  -- every step joins two parts of the route, which are outside the cut
  have hmem : ∀ (rest : List (Fin n)) (u : Fin n) (q : List ℕ),
      N.stepsOk (u :: rest) q = true → (∀ x ∈ u :: rest, x ∉ cut) →
        ∀ x ∈ u :: rest, side x = side u := by
    intro rest
    induction rest with
    | nil => intro u q _ _ x hx; rw [List.mem_singleton.1 hx]
    | cons v rest ih =>
      intro u q h hout x hx
      cases q with
      | nil => simp [Net.stepsOk] at h
      | cons i is =>
        simp only [Net.stepsOk, Bool.and_eq_true] at h
        obtain ⟨hi, hor⟩ := step_link h.1
        have hu := hout u List.mem_cons_self
        have hv := hout v (List.mem_cons_of_mem _ List.mem_cons_self)
        have huv : side u = side v := by
          rcases hor with h' | h'
          · exact hc.2.2.2.2 i (List.mem_range.2 hi) _ h' hu hv
          · exact (hc.2.2.2.2 i (List.mem_range.2 hi) _ h' hv hu).symm
        have := ih v is h.2 (fun y hy => hout y (List.mem_cons_of_mem _ hy))
        rcases List.mem_cons.1 hx with e | e
        · rw [e]
        · rw [this x e, huv]
  have hs := hmem rest s r.2 (e ▸ hw.1) (e ▸ hno) t (e ▸ ht)
  rw [hc.1, hc.2.1] at hs
  exact absurd hs (by decide)

end Englib.FailureTolerance
