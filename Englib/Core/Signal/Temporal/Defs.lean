/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Requirements with times on recorded signals: definitions

The definitions of `Englib.Core.Signal.Temporal` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.Temporal

/-- A requirement on signals, in signal temporal logic. -/
inductive Formula where
  /-- Signal `signal` is at least `value` (`atLeast`), or at most `value`. -/
  | atom (signal : Nat) (atLeast : Bool) (value : Rat)
  /-- Not `f`. -/
  | not (f : Formula)
  /-- `f` and `g`. -/
  | and (f g : Formula)
  /-- `f` or `g`. -/
  | or (f g : Formula)
  /-- `f` at every time from `a` to `b` later. -/
  | always (a b : Rat) (f : Formula)
  /-- `f` at some time from `a` to `b` later. -/
  | eventually (a b : Rat) (f : Formula)
  /-- `f` at some time from `a` to `b` earlier. -/
  | once (a b : Rat) (f : Formula)
  /-- `f` at every time from `a` to `b` earlier. -/
  | historically (a b : Rat) (f : Formula)
  /-- `g` at some time from `a` to `b` earlier, and `f` from then until now. -/
  | since (a b : Rat) (f g : Formula)
  /-- `g` at some time from `a` to `b` later, and `f` from now until then. -/
  | upTo (a b : Rat) (f g : Formula)

/-- The record cut into cells `[l j, r j]`, `j < m`, with bounds of every signal on each cell. In
the reading by samples a cell is one sample (`l = r`); between samples it is an interval. -/
structure Cells where
  /-- Number of cells. -/
  m : Nat
  /-- Start of cell `j`. -/
  l : Nat → Rat
  /-- End of cell `j`. -/
  r : Nat → Rat
  /-- End of the record. -/
  stop : Rat
  /-- A lower bound of signal `i` on cell `j`. -/
  lo : Nat → Nat → Rat
  /-- An upper bound of signal `i` on cell `j`. -/
  hi : Nat → Nat → Rat

/-- `runs l` at position `i`: how many entries in a row are true from position `i` on. -/
def runs : List Bool → List Nat
  | [] => []
  | b :: bs =>
    let r := runs bs
    (if b then r.headD 0 + 1 else 0) :: r

/-- A row of answers, one per cell, with the lengths of its runs of true entries. -/
structure Row where
  /-- The answers. -/
  val : Array Bool
  /-- `runs` of the answers. -/
  run : Array Nat

/-- The row of the answers `p 0, …, p (m − 1)`. -/
def Row.of (m : Nat) (p : Nat → Bool) : Row :=
  let val := Array.ofFn (n := m) fun j => p j.val
  { val, run := (runs val.toList).toArray }

/-- The answer for cell `j` (false beyond the record). -/
def Row.get (a : Row) (j : Nat) : Bool := a.val.getD j false

/-- Is the answer true for every cell `k` with `lo ≤ k < hi`? -/
def Row.all (a : Row) (lo hi : Nat) : Bool := decide (hi - lo ≤ a.run.getD lo 0)

/-- The first cell from `lo` on where an answer is false, given the row of its negation: the
end of the run of true entries of the negation. -/
def Row.find (no : Row) (lo : Nat) : Nat := lo + no.run.getD lo 0

/-- Search for the first index from `lo` to `hi` where `p` holds, `p` being monotone. What it
finds is verified by the caller. -/
def search (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if p mid then search p fuel lo mid else search p fuel (mid + 1) hi
    else lo

/-- The first cell that ends at `x` or later, and whether it is shown to be the first. -/
def Cells.first (c : Cells) (x : Rat) : Nat × Bool :=
  let k := search (fun k => decide (x ≤ c.r k)) (c.m + 1) 0 c.m
  (k, decide (k ≤ c.m) && (k == 0 || decide (c.r (k - 1) < x)))

/-- The first cell that starts after `y`, and whether it is shown to start after `y` or to be
beyond the record. -/
def Cells.past (c : Cells) (y : Rat) : Nat × Bool :=
  let k := search (fun k => decide (y < c.l k)) (c.m + 1) 0 c.m
  (k, decide (c.m ≤ k) || decide (y < c.l k))

/-- Is `a` true on every cell that meets `[x, y]`? -/
def Cells.everywhere (c : Cells) (a : Row) (x y : Rat) : Bool :=
  (c.first x).2 && (c.past y).2 && a.all (c.first x).1 (c.past y).1

/-- Is `a` true on some cell that meets `[x, y]`? `no` is the row of the negation of `a`. -/
def Cells.somewhere (c : Cells) (a no : Row) (x y : Rat) : Bool :=
  let k := no.find (c.first x).1
  decide (k < c.m) && a.get k && decide (x ≤ y) && decide (x ≤ c.r k) && decide (c.l k ≤ y)

/-- The negation of a row. -/
def Cells.negate (c : Cells) (a : Row) : Row := Row.of c.m fun j => !a.get j

/-- `g` from `a` to `b` later with `f` until then, shown for all times of cell `j`. -/
def Cells.upToHolds (c : Cells) (a b : Rat) (f g gNo : Row) (j : Nat) : Bool :=
  let k := gNo.find (c.first (c.r j + a)).1
  let s := max (c.l k) (c.r j + a)
  decide (k < c.m) && g.get k && decide (c.r j + a ≤ c.l j + b) &&
    decide (c.r j + a ≤ c.r k) && decide (c.l k ≤ c.l j + b) &&
    (c.past s).2 && f.all j (c.past s).1

/-- The failure of the same, for all times of cell `j`: everywhere in the window `g` fails, or
`f` has failed before. -/
def Cells.upToFails (c : Cells) (a b : Rat) (fFails fFailsNo gFails : Row) (j : Nat) : Bool :=
  let x := c.l j + a
  let y := c.r j + b
  let i := fFailsNo.find j
  let first := (c.first x).1
  let last := (c.past y).1
  decide (c.r j + b ≤ c.stop) && (c.first x).2 && (c.past y).2 &&
    (if decide (i < c.m) && fFails.get i && decide (j ≤ i) then
      decide (i = j) || decide (c.l i ≤ x) || gFails.all first (min last i)
    else gFails.all first last)

/-- The record run backwards: time `t` becomes `−t`, and the last cell comes first. -/
def Cells.mirror (c : Cells) : Cells :=
  { m := c.m, l := fun j => -c.r (c.m - 1 - j), r := fun j => -c.l (c.m - 1 - j), stop := -c.l 0,
    lo := fun i j => c.lo i (c.m - 1 - j), hi := fun i j => c.hi i (c.m - 1 - j) }

/-- A row read backwards. -/
def Cells.flip (c : Cells) (a : Row) : Row := Row.of c.m fun j => a.get (c.m - 1 - j)

/-- For every cell: is the requirement shown to hold at all its times, and to fail at all its
times, each by the margin `margin`? -/
def Cells.eval (c : Cells) (margin : Rat) : Formula → Row × Row
  | .atom i atLeast v =>
    if atLeast then
      (Row.of c.m fun j => decide (v + margin ≤ c.lo i j),
       Row.of c.m fun j => decide (c.hi i j < v - margin))
    else
      (Row.of c.m fun j => decide (c.hi i j ≤ v - margin),
       Row.of c.m fun j => decide (v + margin < c.lo i j))
  | .not f =>
    let p := c.eval margin f
    (p.2, p.1)
  | .and f g =>
    let p := c.eval margin f
    let q := c.eval margin g
    (Row.of c.m fun j => p.1.get j && q.1.get j, Row.of c.m fun j => p.2.get j || q.2.get j)
  | .or f g =>
    let p := c.eval margin f
    let q := c.eval margin g
    (Row.of c.m fun j => p.1.get j || q.1.get j, Row.of c.m fun j => p.2.get j && q.2.get j)
  | .always a b f =>
    let p := c.eval margin f
    let no := c.negate p.2
    (Row.of c.m fun j =>
        decide (c.r j + b ≤ c.stop) && c.everywhere p.1 (c.l j + a) (c.r j + b),
     Row.of c.m fun j => c.somewhere p.2 no (c.r j + a) (c.l j + b))
  | .eventually a b f =>
    let p := c.eval margin f
    let no := c.negate p.1
    (Row.of c.m fun j => c.somewhere p.1 no (c.r j + a) (c.l j + b),
     Row.of c.m fun j =>
        decide (c.r j + b ≤ c.stop) && c.everywhere p.2 (c.l j + a) (c.r j + b))
  | .once a b f =>
    let p := c.eval margin f
    let no := c.negate p.1
    (Row.of c.m fun j => c.somewhere p.1 no (c.r j - b) (c.l j - a),
     Row.of c.m fun j =>
        decide (c.l 0 ≤ c.l j - b) && c.everywhere p.2 (c.l j - b) (c.r j - a))
  | .historically a b f =>
    let p := c.eval margin f
    let no := c.negate p.2
    (Row.of c.m fun j =>
        decide (c.l 0 ≤ c.l j - b) && c.everywhere p.1 (c.l j - b) (c.r j - a),
     Row.of c.m fun j => c.somewhere p.2 no (c.r j - b) (c.l j - a))
  | .since a b f g =>
    -- "since" is "until" on the record run backwards
    let p := c.eval margin f
    let q := c.eval margin g
    let d := c.mirror
    let f1 := c.flip p.1
    let g1 := c.flip q.1
    let f2 := c.flip p.2
    let g2 := c.flip q.2
    let g1No := d.negate g1
    let f2No := d.negate f2
    (c.flip (Row.of d.m fun j => d.upToHolds a b f1 g1 g1No j),
     c.flip (Row.of d.m fun j => d.upToFails a b f2 f2No g2 j))
  | .upTo a b f g =>
    let p := c.eval margin f
    let q := c.eval margin g
    let gNo := c.negate q.1
    let fNo := c.negate p.2
    (Row.of c.m fun j => c.upToHolds a b p.1 q.1 gNo j,
     Row.of c.m fun j => c.upToFails a b p.2 fNo q.2 j)

/-- Every window has `0 ≤ a`: it starts no earlier than now, or for a past window ends no later
than now. -/
def Formula.forward : Formula → Bool
  | .atom .. => true
  | .not f => f.forward
  | .and f g | .or f g => f.forward && g.forward
  | .always a _ f | .eventually a _ f | .once a _ f | .historically a _ f =>
    decide (0 ≤ a) && f.forward
  | .since a _ f g | .upTo a _ f g => decide (0 ≤ a) && f.forward && g.forward

/-- A record: sample times and the values of each signal at them. -/
structure Record where
  /-- The sample times. -/
  times : Array Rat
  /-- The values: `values[i][j]` is signal `i` at time `j`. -/
  values : Array (Array Rat)

/-- The time of sample `j`. -/
def Record.t (d : Record) (j : Nat) : Rat := d.times.getD j 0

/-- The value of signal `i` at sample `j` (0 for a signal the record does not have). -/
def Record.v (d : Record) (i j : Nat) : Rat := (d.values.getD i #[]).getD j 0

/-- The times increase from each sample to the next. -/
def Record.increasing (d : Record) : Bool :=
  (List.range (d.times.size - 1)).all fun j => decide (d.t j < d.t (j + 1))

/-- The reading by samples: one cell per sample, holding only its value. -/
def Record.bySamples (d : Record) : Cells :=
  { m := d.times.size, l := d.t, r := d.t, stop := d.t (d.times.size - 1),
    lo := d.v, hi := d.v }

/-- The rate limit of signal `i`. -/
def rateOf (rate : Array Rat) (i : Nat) : Rat := rate.getD i 0

/-- No signal moves between two samples by more than its rate limit allows. -/
def Record.within (d : Record) (rate : Array Rat) : Bool :=
  (List.range d.values.size).all fun i => decide (0 ≤ rateOf rate i) &&
    (List.range (d.times.size - 1)).all fun j =>
      decide (d.v i (j + 1) - d.v i j ≤ rateOf rate i * (d.t (j + 1) - d.t j)) &&
      decide (d.v i j - d.v i (j + 1) ≤ rateOf rate i * (d.t (j + 1) - d.t j))

/-- The reading between samples: cell `0` is the first sample time, and cell `j` the interval
from sample `j − 1` to sample `j` (with `Nat` subtraction, cell `0` is the point). A signal that
changes no faster than `L` stays within `L h / 2` of the mean of the two values, `h` the length of
the interval. -/
def Record.between (d : Record) (rate : Array Rat) : Cells :=
  { m := d.times.size, l := fun j => d.t (j - 1), r := d.t, stop := d.t (d.times.size - 1),
    lo := fun i j => (d.v i (j - 1) + d.v i j - rateOf rate i * (d.t j - d.t (j - 1))) / 2,
    hi := fun i j => (d.v i (j - 1) + d.v i j + rateOf rate i * (d.t j - d.t (j - 1))) / 2 }

end Englib.Temporal
