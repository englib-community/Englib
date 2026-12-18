/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Single points of failure in a network: definitions

The definitions of `Englib.Practice.SinglePoints` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.SinglePoints

/-- A network of `n` parts. The links work both ways. -/
structure Net (n : Nat) where
  /-- The links, each between two parts. -/
  links : Array (Fin n × Fin n)

namespace Net

variable {n : Nat} (N : Net n)

/-- Parts `u` and `v` are linked (the `i`-th link joins them, either way). -/
def Adj (u v : Fin n) : Prop := ∃ i : Nat, N.links[i]? = some (u, v) ∨ N.links[i]? = some (v, u)

/-- Each step of `p` uses the link whose index is given in `q`. -/
def stepsOk : List (Fin n) → List Nat → Bool
  | [_], [] => true
  | u :: v :: rest, i :: is =>
    (N.links[i]? == some (u, v) || N.links[i]? == some (v, u)) && stepsOk (v :: rest) is
  | _, _ => false

end Net

/-- What the checker computes. -/
structure Witness (n : Nat) where
  /-- The single points of failure, in order from `s` to `t`. -/
  cut : Array (Fin n)
  /-- A level for each part: `0` at `s`, `2k` at `t`, `2i + 1` only at the `i`-th single
  point. -/
  level : Fin n → Nat
  /-- For each stretch `b` between neighbouring single points, two routes (with the index of
  each link used), at places `2b` and `2b + 1`. -/
  paths : Array (List (Fin n) × List Nat)
  /-- The route each part lies on, inside a stretch. -/
  owner : Fin n → Nat

variable {n : Nat}

/-- Where stretch `b` starts: `s`, then each single point. -/
def entry (s : Fin n) (W : Witness n) : Nat → Fin n
  | 0 => s
  | b + 1 => W.cut.getD b s

/-- Where stretch `b` ends: each single point, then `t`. -/
def exit (s t : Fin n) (W : Witness n) (b : Nat) : Fin n :=
  if b < W.cut.size then W.cut.getD b s else t

/-- The parts of route `j`. -/
def route (W : Witness n) (j : Nat) : List (Fin n) := (W.paths.getD j ([], [])).1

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

variable {N : Net n} {s t : Fin n} {W : Witness n}

end Englib.SinglePoints

