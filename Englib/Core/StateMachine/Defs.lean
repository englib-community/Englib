/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# State machines with integer variables: definitions

The definitions of `Englib.Core.StateMachine` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace StateMachine

/-- An assignment `x := k + Σ c · y` of a transition, evaluated on the values before it. -/
structure Assign where
  /-- The variable assigned. -/
  var : Nat
  /-- The terms `c · y`: coefficient and variable. -/
  terms : List (Int × Nat)
  /-- The constant `k`. -/
  const : Int

/-- A transition: from state `src` on event `ev` to state `dst`, enabled when each variable `x`
lies in `guard[x]` (an interval, ends included), with its assignments done together. -/
structure Trans where
  /-- The state it leaves. -/
  src : Nat
  /-- The event. -/
  ev : Nat
  /-- The guard: one interval per variable. -/
  guard : Array (Int × Int)
  /-- The state it enters. -/
  dst : Nat
  /-- The assignments. -/
  effect : List Assign

/-- A transition to fill missing places (never used on a checked machine). -/
def Trans.none : Trans := ⟨0, 0, #[], 0, []⟩

/-- A state machine: `nS` states, integer variables each with its range (its type, a declared
range, or the codes of an enumeration), an initial state and values, and transitions. -/
structure Machine where
  /-- The number of states. -/
  nS : Nat
  /-- The range of each variable. -/
  range : Array (Int × Int)
  /-- The initial state. -/
  init : Nat
  /-- The initial values. -/
  initVal : Array Int
  /-- The transitions. -/
  trans : Array Trans

namespace Machine

variable (M : Machine)

/-- The number of variables. -/
def nV : Nat := M.range.size

/-- Transition number `i`. -/
def tr (i : Nat) : Trans := M.trans.getD i Trans.none

/-- The values `v` lie in the cell `b`: each variable within its interval. -/
def inCell (b : Nat → Int × Int) (v : Array Int) : Bool :=
  (List.range M.nV).all fun x => decide ((b x).1 ≤ v.getD x 0) && decide (v.getD x 0 ≤ (b x).2)

/-- The ranges as a cell. -/
def rangeCell (x : Nat) : Int × Int := M.range.getD x (0, 0)

/-- The values are within the ranges of the variables, one value per variable. -/
def valid (v : Array Int) : Bool := v.size == M.nV && M.inCell M.rangeCell v

/-- Transition `t` is enabled by the values `v`. -/
def enabled (t : Trans) (v : Array Int) : Bool := M.inCell (fun x => t.guard.getD x (0, 0)) v

/-- The value of `k + Σ c · y` on the values `v`. -/
def evalAssign (v : Array Int) (a : Assign) : Int :=
  a.terms.foldl (fun s q => s + q.1 * v.getD q.2 0) a.const

/-- The values after a transition: its assignments, all evaluated on the values before. -/
def apply (t : Trans) (v : Array Int) : Array Int :=
  t.effect.foldl (fun w a => w.set! a.var (evalAssign v a)) v

/-! ### Determinism -/

/-- Two guards cannot hold together: on some variable their intervals (within its range) do not
meet. -/
def disjoint (g h : Array (Int × Int)) : Bool :=
  (List.range M.nV).any fun x =>
    decide (max (max (g.getD x (0, 0)).1 (h.getD x (0, 0)).1) (M.rangeCell x).1 >
      min (min (g.getD x (0, 0)).2 (h.getD x (0, 0)).2) (M.rangeCell x).2)

/-- The state and event of a transition, ordered first by state then by event. -/
def keyLe (a b : Trans) : Bool := a.src < b.src || (a.src == b.src && a.ev ≤ b.ev)

/-- Two transitions leave the same state on the same event. -/
def sameKey (a b : Trans) : Bool := a.src == b.src && a.ev == b.ev

/-- **The determinism check**: the transitions are sorted by state and event; for each
transition `i`, the group of its state and event starts at `start i` (any function: it is
checked), and its guard is disjoint from those of the transitions before it in the group. Linear
in the number of transitions plus the pairs within each group. -/
def deterministic (start : Nat → Nat) : Bool :=
  (List.range M.trans.size).all fun i =>
    (i == 0 || keyLe (M.tr (i - 1)) (M.tr i)) &&
    decide (start i ≤ i) &&
    (start i == 0 || !sameKey (M.tr (start i - 1)) (M.tr i)) &&
    (List.range (i - start i)).all fun k =>
      sameKey (M.tr (start i + k)) (M.tr i) && M.disjoint (M.tr (start i + k)).guard (M.tr i).guard

/-! ### No deadlock -/

/-- A proof that a state always has an enabled transition: the box of values is split on a
variable at a value until each piece lies inside the guard of a transition of the state. -/
inductive Cover where
  /-- The piece lies inside the guard of transition `t`. -/
  | leaf (t : Nat)
  /-- Split on variable `x`: the values at most `c`, then those at least `c + 1`. -/
  | split (x : Nat) (c : Int) (le gt : Cover)

/-- The cell `b` with the interval of variable `x` replaced by `q`. -/
def setCell (b : Nat → Int × Int) (x : Nat) (q : Int × Int) : Nat → Int × Int :=
  fun y => if y = x then q else b y

/-- Every value of the cell `b` lies inside the guard `g`. -/
def cellIn (b : Nat → Int × Int) (g : Array (Int × Int)) : Bool :=
  (List.range M.nV).all fun x =>
    decide ((g.getD x (0, 0)).1 ≤ (b x).1) && decide ((b x).2 ≤ (g.getD x (0, 0)).2)

/-- Every value of the cell `b` enables some transition leaving state `s`, as the tree shows. -/
def covers (s : Nat) : (Nat → Int × Int) → Cover → Bool
  | b, .leaf t => decide (t < M.trans.size) && (M.tr t).src == s && M.cellIn b (M.tr t).guard
  | b, .split x c le gt =>
    decide (x < M.nV) && covers s (setCell b x ((b x).1, c)) le &&
      covers s (setCell b x (c + 1, (b x).2)) gt

/-! ### Reachability -/

/-- A step of a run, for the reachability check: the state and values reached, the witness it
comes from (`none`: the initial state and values) and the transition taken. -/
structure Witness where
  /-- The state reached. -/
  state : Nat
  /-- The values reached. -/
  val : Array Int
  /-- The earlier witness it comes from, or `none` for the start. -/
  parent : Option Nat
  /-- The transition taken from there. -/
  trans : Nat

/-- Witness `k` is the start, or one step from an earlier witness by a transition that leaves
its state, is enabled by its values, and leads to this state and these values (within range). -/
def witnessOk (w : Array Witness) (k : Nat) : Bool :=
  match w[k]? with
  | none => false
  | some x =>
    match x.parent with
    | none => x.state == M.init && x.val == M.initVal && M.valid M.initVal
    | some p =>
      match w[p]? with
      | none => false
      | some y =>
        decide (p < k) && decide (x.trans < M.trans.size) && (M.tr x.trans).src == y.state &&
          M.enabled (M.tr x.trans) y.val && (M.tr x.trans).dst == x.state &&
          x.val == apply (M.tr x.trans) y.val && M.valid x.val

/-- **The reachability check**: every witness is a step from an earlier one (or the start), and
every state has one, at the place `wit s`. Linear in the size of the witnesses. -/
def reachable (w : Array Witness) (wit : Nat → Nat) : Bool :=
  (List.range w.size).all (M.witnessOk w) &&
    (List.range M.nS).all fun s => (w[wit s]?.map (·.state)) == some s

end Machine

end StateMachine

end Englib
