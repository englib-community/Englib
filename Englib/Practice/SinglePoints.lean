/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.FinRange

/-!
# Single points of failure in a network

A network of parts (switches, pumps, valves, cables modelled as parts) joined by links, with a
start `s` and an end `t`: a power source and a load, a server and a user. A *single point of
failure* is a part whose failure alone cuts `t` off from `s`: every route from `s` to `t` passes
through it.

## Main definitions

* `SinglePoints.Net n`: `n` parts and the links between them (both ways).
* `SinglePoints.Net.Walk s t p`: `p` is a route from `s` to `t`, link by link.
* `SinglePoints.Witness`: what the checker computes: the single points in order from `s` to
  `t`, a level for each part, two routes between each pair of neighbouring single points, and an
  owner for each part on those routes.
* `SinglePoints.Check`: the conditions on the witness, checked in one pass.
* `SinglePoints.checkB`: the same check as a Boolean loop; `check_of_checkB` proves it sound.

## Main statements

* `SinglePoints.cut`: **every route from `s` to `t` passes through each listed single point.**
* `SinglePoints.avoid`: **any other part (not `s`, not `t`) can fail: there is still a route
  from `s` to `t` without it.**

## Implementation notes

No pair of parts is compared, so the check grows with the size of the network. The levels go
up by at most one from an even level and two from an odd one; only the `i`-th single point has
level `2i + 1`, so a route from level `0` to level `2k` must pass it. Between neighbouring single
points, two routes that share no part in between show that no other part is needed.

A failed link can be checked too: model the cable as a part between its two ends.

## Tags

single point of failure, redundancy, network, cut vertex, reliability

## Summary

- Contents: single points of failure in a network
- Results: **the list is exact: each one cuts, every other part has a way around**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.SinglePoints

/-- A network of `n` parts. The links work both ways. -/
structure Net (n : ℕ) where
  /-- The links, each between two parts. -/
  links : Array (Fin n × Fin n)

namespace Net

variable {n : ℕ} (N : Net n)

/-- Parts `u` and `v` are linked (the `i`-th link joins them, either way). -/
def Adj (u v : Fin n) : Prop := ∃ i : ℕ, N.links[i]? = some (u, v) ∨ N.links[i]? = some (v, u)

/-- `p` is a route from `s` to `t`: it starts at `s`, ends at `t`, and each part is linked to
the next. -/
def Walk (s t : Fin n) (p : List (Fin n)) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ p.IsChain N.Adj

/-- Each step of `p` uses the link whose index is given in `q`. -/
def stepsOk : List (Fin n) → List ℕ → Bool
  | [_], [] => true
  | u :: v :: rest, i :: is =>
    (N.links[i]? == some (u, v) || N.links[i]? == some (v, u)) && stepsOk (v :: rest) is
  | _, _ => false

/-- Checked steps make a chain of links. -/
theorem chain_of_stepsOk : ∀ (p : List (Fin n)) (q : List ℕ), N.stepsOk p q = true →
    p.IsChain N.Adj
  | [_], [], _ => List.isChain_singleton _
  | u :: v :: rest, i :: is, h => by
    simp only [stepsOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact List.isChain_cons_cons.2 ⟨⟨i, h.1⟩, chain_of_stepsOk (v :: rest) is h.2⟩
  | [], _, h => by simp [stepsOk] at h
  | [_], _ :: _, h => by simp [stepsOk] at h
  | _ :: _ :: _, [], h => by simp [stepsOk] at h

end Net

/-- What the checker computes. -/
structure Witness (n : ℕ) where
  /-- The single points of failure, in order from `s` to `t`. -/
  cut : Array (Fin n)
  /-- A level for each part: `0` at `s`, `2k` at `t`, `2i + 1` only at the `i`-th single
  point. -/
  level : Fin n → ℕ
  /-- For each stretch `b` between neighbouring single points, two routes (with the index of
  each link used), at places `2b` and `2b + 1`. -/
  paths : Array (List (Fin n) × List ℕ)
  /-- The route each part lies on, inside a stretch. -/
  owner : Fin n → ℕ

variable {n : ℕ}

/-- Where stretch `b` starts: `s`, then each single point. -/
def entry (s : Fin n) (W : Witness n) : ℕ → Fin n
  | 0 => s
  | b + 1 => W.cut.getD b s

/-- Where stretch `b` ends: each single point, then `t`. -/
def exit (s t : Fin n) (W : Witness n) (b : ℕ) : Fin n :=
  if b < W.cut.size then W.cut.getD b s else t

/-- The parts of route `j`. -/
def route (W : Witness n) (j : ℕ) : List (Fin n) := (W.paths.getD j ([], [])).1

/-- **The exact check.** -/
def Check (N : Net n) (s t : Fin n) (W : Witness n) : Prop :=
  W.level s = 0 ∧ W.level t = 2 * W.cut.size ∧
  (∀ i ∈ List.range W.cut.size, ∀ c ∈ W.cut[i]?, W.level c = 2 * i + 1) ∧
  (∀ x ∈ List.finRange n, W.level x % 2 = 1 → W.cut[W.level x / 2]? = some x) ∧
  (∀ i ∈ List.range N.links.size, ∀ e ∈ N.links[i]?,
    W.level e.2 ≤ W.level e.1 + 1 + W.level e.1 % 2 ∧
      W.level e.1 ≤ W.level e.2 + 1 + W.level e.2 % 2) ∧
  (∀ j ∈ List.range (2 * (W.cut.size + 1)),
    (route W j).head? = some (entry s W (j / 2)) ∧
    (route W j).getLast? = some (exit s t W (j / 2)) ∧
    N.stepsOk (route W j) (W.paths.getD j ([], [])).2 = true ∧
    ∀ x ∈ route W j, x ≠ entry s W (j / 2) → x ≠ exit s t W (j / 2) → W.owner x = j)

instance (N : Net n) (s t : Fin n) (W : Witness n) : Decidable (Check N s t W) := by
  unfold Check; infer_instance

/-- The same check as a plain Boolean loop, fast to run on large networks. -/
def checkB (N : Net n) (s t : Fin n) (W : Witness n) : Bool :=
  W.level s == 0 && W.level t == 2 * W.cut.size &&
  (List.range W.cut.size).all (fun i => (W.cut[i]?).all fun c => W.level c == 2 * i + 1) &&
  (List.finRange n).all (fun x => W.level x % 2 != 1 || W.cut[W.level x / 2]? == some x) &&
  (List.range N.links.size).all (fun i => (N.links[i]?).all fun e =>
    decide (W.level e.2 ≤ W.level e.1 + 1 + W.level e.1 % 2) &&
      decide (W.level e.1 ≤ W.level e.2 + 1 + W.level e.2 % 2)) &&
  (List.range (2 * (W.cut.size + 1))).all fun j =>
    (route W j).head? == some (entry s W (j / 2)) &&
    (route W j).getLast? == some (exit s t W (j / 2)) &&
    N.stepsOk (route W j) (W.paths.getD j ([], [])).2 &&
    (route W j).all fun x =>
      x == entry s W (j / 2) || x == exit s t W (j / 2) || W.owner x == j

/-- **The Boolean loop is sound**: when it says yes, the check holds. -/
theorem check_of_checkB {N : Net n} {s t : Fin n} {W : Witness n}
    (h : checkB N s t W = true) : Check N s t W := by
  simp only [checkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.all_eq_true_iff_get,
    decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro i hi c hc
    have := h3 i hi (by simp [Option.mem_def.1 hc])
    simpa [Option.mem_def.1 hc] using this
  · intro x hx hodd
    rcases h4 x hx with h | h
    · exact absurd hodd h
    · exact h
  · intro i hi e he
    have := h5 i hi (by simp [Option.mem_def.1 he])
    simpa [Option.mem_def.1 he] using this
  · intro j hj
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h6 j hj
    refine ⟨ha, hb, hc, fun x hx hne hne' => ?_⟩
    rcases hd x hx with (h | h) | h
    · exact absurd h hne
    · exact absurd h hne'
    · exact h

variable {N : Net n} {s t : Fin n} {W : Witness n}

/-- Along a link, the level goes up by at most one from an even level, two from an odd one. -/
theorem level_step (hC : Check N s t W) {a b : Fin n} (h : N.Adj a b) :
    W.level b ≤ W.level a + 1 + W.level a % 2 := by
  obtain ⟨i, hi⟩ := h
  have hlt : i < N.links.size := by
    rcases hi with hi | hi <;> exact (Array.getElem?_eq_some_iff.1 hi).1
  rcases hi with hi | hi
  · exact (hC.2.2.2.2.1 i (List.mem_range.2 hlt) (a, b) hi).1
  · exact (hC.2.2.2.2.1 i (List.mem_range.2 hlt) (b, a) hi).2

/-- A route that starts below the odd level `m` and avoids the only part at level `m` stays
below `m`. -/
theorem below (hC : Check N s t W) {m : ℕ} (hm : m % 2 = 1) {c : Fin n}
    (hc : ∀ x, W.level x = m → x = c) :
    ∀ (l : List (Fin n)) (a : Fin n), (a :: l).IsChain N.Adj → c ∉ a :: l → W.level a < m →
      ∀ x ∈ a :: l, W.level x < m
  | [], a, _, _, ha, x, hx => by rw [List.mem_singleton.1 hx]; exact ha
  | b :: l, a, h, hcm, ha, x, hx => by
    obtain ⟨hab, h'⟩ := List.isChain_cons_cons.1 h
    have hb : W.level b < m := by
      have hbm : W.level b ≠ m := fun e => hcm (by rw [← hc b e]; simp)
      have := level_step hC hab
      omega
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact below hC hm hc l b h' (fun e => hcm (List.mem_cons_of_mem _ e)) hb x hx

/-- **Every route from `s` to `t` passes through each listed single point.** -/
theorem cut (hC : Check N s t W) {i : ℕ} (hi : i < W.cut.size) {p : List (Fin n)}
    (hp : N.Walk s t p) : W.cut[i] ∈ p := by
  by_contra hno
  obtain ⟨hs, ht, hch⟩ := hp
  cases p with
  | nil => simp at hs
  | cons a l =>
    have ha : a = s := by simpa using hs
    have hc : ∀ x, W.level x = 2 * i + 1 → x = W.cut[i] := fun x hx => by
      have := hC.2.2.2.1 x (List.mem_finRange x) (by omega)
      rw [hx, show (2 * i + 1) / 2 = i by omega, Array.getElem?_eq_getElem hi] at this
      exact (Option.some.inj this).symm
    have hall := below hC (m := 2 * i + 1) (by omega) hc l a hch hno
      (by rw [ha, hC.1]; omega)
    have := hall t (List.mem_of_getLast? ht)
    rw [hC.2.1] at this
    omega

/-- `getD` gives an element of the array or the default. -/
theorem getD_eq_or_mem (a : Array (Fin n)) (b : ℕ) (d : Fin n) :
    a.getD b d = d ∨ a.getD b d ∈ a := by
  unfold Array.getD
  split
  · exact Or.inr (Array.getElem_mem _)
  · exact Or.inl rfl

/-- In stretch `b`, one of the two routes avoids `w` (a part that is not `s`, not `t` and not a
single point). -/
theorem block_avoid (hC : Check N s t W) {w : Fin n} (hs : w ≠ s) (ht : w ≠ t)
    (hw : w ∉ W.cut) {b : ℕ} (hb : b ≤ W.cut.size) :
    ∃ q : List (Fin n), q.head? = some (entry s W b) ∧ q.getLast? = some (exit s t W b) ∧
      q.IsChain N.Adj ∧ w ∉ q := by
  have hen : w ≠ entry s W b := by
    cases b with
    | zero => exact hs
    | succ b =>
      intro he
      simp only [entry] at he
      rcases getD_eq_or_mem W.cut b s with h | h
      · exact hs (he.trans h)
      · exact hw (he ▸ h)
  have hex : w ≠ exit s t W b := by
    intro he
    rw [exit] at he
    by_cases hb' : b < W.cut.size
    · rw [ite_eq_left hb'] at he
      rcases getD_eq_or_mem W.cut b s with h | h
      · exact hs (he.trans h)
      · exact hw (he ▸ h)
    · rw [ite_eq_right hb'] at he
      exact ht he
  have get := fun (j : ℕ) (hj : j / 2 = b) =>
    hC.2.2.2.2.2 j (List.mem_range.2 (by omega))
  obtain ⟨h0, l0, s0, o0⟩ := get (2 * b) (by omega)
  obtain ⟨h1, l1, s1, o1⟩ := get (2 * b + 1) (by omega)
  have e0 : 2 * b / 2 = b := by omega
  have e1 : (2 * b + 1) / 2 = b := by omega
  rw [e0] at h0 l0 o0
  rw [e1] at h1 l1 o1
  by_cases hw0 : w ∈ route W (2 * b)
  · refine ⟨route W (2 * b + 1), h1, l1, N.chain_of_stepsOk _ _ s1, fun hw1 => ?_⟩
    have := (o0 w hw0 hen hex).symm.trans (o1 w hw1 hen hex)
    omega
  · exact ⟨route W (2 * b), h0, l0, N.chain_of_stepsOk _ _ s0, hw0⟩

/-- **Any other part can fail: there is still a route from `s` to `t` without it.** -/
theorem avoid (hC : Check N s t W) {w : Fin n} (hs : w ≠ s) (ht : w ≠ t) (hw : w ∉ W.cut) :
    ∃ p, N.Walk s t p ∧ w ∉ p := by
  have key : ∀ b ≤ W.cut.size, ∃ p : List (Fin n), p.head? = some s ∧
      p.getLast? = some (exit s t W b) ∧ p.IsChain N.Adj ∧ w ∉ p := by
    intro b
    induction b with
    | zero => intro hb; exact block_avoid hC hs ht hw hb
    | succ b ih =>
      intro hb
      obtain ⟨P, hPh, hPl, hPc, hPw⟩ := ih (by omega)
      obtain ⟨Q, hQh, hQl, hQc, hQw⟩ := block_avoid hC hs ht hw hb
      have hlink : exit s t W b = entry s W (b + 1) := by
        simp [exit, entry, show b < W.cut.size by omega]
      cases Q with
      | nil => simp at hQh
      | cons e rest =>
        have he : e = exit s t W b := by rw [hlink]; simpa using hQh
        refine ⟨P ++ rest, ?_, ?_, ?_, ?_⟩
        · cases P with
          | nil => simp at hPh
          | cons x P => simpa using hPh
        · rw [List.getLast?_cons] at hQl
          cases hr : rest.getLast? with
          | none =>
            rw [hr] at hQl
            simp only [List.getLast?_append, hr, Option.none_or, hPl]
            rw [← he]
            simpa using hQl
          | some z =>
            rw [hr] at hQl
            simpa [List.getLast?_append, hr] using hQl
        · refine hPc.append hQc.tail fun x hx y hy => ?_
          rw [hPl, Option.mem_some_iff] at hx
          subst hx
          rw [← he]
          exact (List.isChain_cons.1 hQc).1 y hy
        · simp only [List.mem_append, not_or]
          exact ⟨hPw, fun h => hQw (List.mem_cons_of_mem _ h)⟩
  obtain ⟨p, h1, h2, h3, h4⟩ := key W.cut.size le_rfl
  refine ⟨p, ⟨h1, ?_, h3⟩, h4⟩
  simpa [exit] using h2

end Englib.SinglePoints
