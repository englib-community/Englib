/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Clearance.Defs

/-!
# A CNC program: what its lines mean

The text of a program for a 3-axis milling machine, read into a list of moves of the tool. This
is the **definition** of the part of G-code that Englib understands: what a program does is what
`Cnc.parse` says. Every code that is not listed here is refused, with its line number, and never
skipped.

## What is read (stage 1)

* Words: a letter and a number, in any order, several on a line. Comments `( ... )` and `; ...`,
  line numbers `N`, a program number `O` and lines starting with `%` are ignored.
* Motion: `G0` (rapid) and `G1` (cutting at the feed `F`), with `X Y Z`. Absolute (`G90`) or
  relative (`G91`). A motion code stays active until another one.
* Units: `G21`, millimetres, must come before the first motion. `G20` is refused.
* Work offset: `G54` to `G59`, from the certificate. `G54` is active at the start.
* Spindle: `S` (whole revolutions per minute), `M3`, `M4`, `M5`. Tools: `T` and `M6`.
* Without effect: `G17 G40 G49 G80 G94`, `G43 H`, `M0 M1 M7 M8 M9`.
* End: `M2` or `M30`. Later lines are not read.

Not read yet, and refused: arcs (`G2 G3`), inches, canned cycles, cutter compensation (`G41 G42`),
returns to the machine's home (`G28 G30 G53`), subprograms, macros, other axes.

## What a number is

Lengths are whole numbers of micrometres: a program number with more than three decimals is
refused unless the extra decimals are zeros. A feed is in micrometres per minute.

## What is checked about the moves

For **every point** of every move: the tool tip is inside the travel of the machine; a cutting
move has a feed and a spindle speed within the limits of the machine; and no cylinder of the tool
(the cutting part, the holder, ...) comes into any obstacle (a clamp, the vise, the part, the
stock for a rapid move). Obstacles are prisms: triangles of the plane with a range of heights, in
a tree of boxes: a move is compared with its neighbours, never with every obstacle.

## What the tool does between two points

A cutting move is the straight line. A rapid move (`G0`) is not assumed to be straight, because
many machines move each axis on its own: its path is only known to lie in the box of its two ends.
Whether this is safe is the business of `Englib.Core.Clearance` and of the checker.

## Summary

- Contents: the lines of a 3-axis milling program (G0, G1, spindle, tools, offsets) read as moves
- Results: **what a program orders is defined by one function**; every code outside the subset is
  refused, with its line

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Cnc

/-- A point of the machine, in micrometres. -/
structure P3 where
  /-- Along the first axis. -/
  x : Int
  /-- Along the second axis. -/
  y : Int
  /-- Along the third axis. -/
  z : Int
  deriving Inhabited, DecidableEq, Repr

/-- One move of the tool tip, in the machine's coordinates. -/
structure Move where
  /-- The line of the program that orders it, counted from 1. -/
  line : Nat
  /-- `true` for a rapid move (`G0`), `false` for a cutting move (`G1`). -/
  rapid : Bool
  /-- Where it starts. -/
  a : P3
  /-- Where it ends. -/
  b : P3
  /-- The feed in micrometres per minute; 0 for a rapid move. -/
  feed : Int
  /-- Whether the spindle turns. -/
  spinning : Bool
  /-- Revolutions per minute; 0 when the spindle does not turn. -/
  rpm : Nat
  /-- The tool in the spindle, by its number; 0 before the first tool change. -/
  tool : Nat
  deriving Inhabited, DecidableEq, Repr

/-- What the program is run on. -/
structure Cfg where
  /-- The work offsets: the number after `G` (54 to 59) and the machine position of the zero. -/
  offsets : List (Nat × P3)
  /-- Where the tool tip is before the first line. -/
  start : P3
  deriving Inhabited

/-- The digits of a number, or `none` if there is another character. -/
def natOf? (l : List Char) : Option Nat :=
  if l.all Char.isDigit then some (l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none

/-- The text before the first point, and the text after it, if there is one. -/
def splitDot : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '.' :: r => ([], some r)
  | c :: r => let p := splitDot r; (c :: p.1, p.2)

/-- A decimal number in thousandths: `"-12.345"` gives `-12345`. More than three decimals are
accepted only when the others are zeros. -/
def milli (s : String) : Option Int :=
  let parts : Bool × List Char := match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let sp := splitDot parts.2
  let fl := sp.2.getD []
  if sp.1.isEmpty && fl.isEmpty then none else
  match natOf? sp.1, natOf? (fl.take 3 ++ List.replicate (3 - (fl.take 3).length) '0'),
      (fl.drop 3).all (· == '0') with
  | some i, some f, true =>
    some (if parts.1 then -((i * 1000 + f : Nat) : Int) else ((i * 1000 + f : Nat) : Int))
  | _, _, _ => none

/-- The words of a line, with the letters in capitals, without the comments. -/
partial def words : List Char → List (Char × String) → Except String (List (Char × String))
  | [], acc => .ok acc.reverse
  | c :: r, acc =>
    if c == ' ' || c == '\t' || c == '\r' then words r acc
    else if c == ';' then .ok acc.reverse
    else if c == '(' then
      match r.dropWhile (· != ')') with
      | [] => .error "a comment ( is not closed"
      | _ :: r' => words r' acc
    else if c.isAlpha then
      let p := r.span fun d => d.isDigit || d == '.' || d == '-' || d == '+'
      if p.1.isEmpty then .error s!"the letter {c} has no number"
      else words p.2 ((c.toUpper, String.ofList p.1) :: acc)
    else .error s!"unexpected character {c}"

/-- Where the program is, and what is on. -/
structure St where
  /-- The tool tip, in machine coordinates. -/
  pos : P3
  /-- The work offset in use. -/
  off : Option P3
  /-- Absolute (`G90`) or relative (`G91`) coordinates. -/
  absolute : Bool
  /-- The motion code in use: `some true` rapid, `some false` cutting. -/
  mode : Option Bool
  /-- The feed in micrometres per minute. -/
  feed : Option Int
  /-- The spindle speed. -/
  rpm : Option Nat
  /-- Whether the spindle turns. -/
  spinning : Bool
  /-- The tool in the spindle. -/
  tool : Nat
  /-- The tool named by `T`, waiting for `M6`. -/
  pending : Option Nat
  /-- Whether `G21` was given. -/
  metric : Bool
  /-- Whether `M2` or `M30` was read. -/
  ended : Bool
  deriving Inhabited

/-- An error, with the line of the program. -/
def fail {α : Type} (n : Nat) (m : String) : Except String α := .error s!"line {n}: {m}"

/-- A whole number of units from a number in thousandths, or `none`. -/
def whole? (v : Int) : Option Nat := if v % 1000 == 0 && 0 ≤ v then some (v / 1000).toNat else none

/-- What one line does: the new state and the moves so far. -/
def step (cfg : Cfg) (n : Nat) (ws : List (Char × String)) (st : St) (out : Array Move) :
    Except String (St × Array Move) := do
  let mut st := st
  let mut tx : Option Int := none
  let mut ty : Option Int := none
  let mut tz : Option Int := none
  let mut motion := false
  let mut g43 := false
  let mut hword := false
  let mut ms : List Nat := []
  for (c, s) in ws do
    let some v := milli s | fail n s!"{c}{s} is not a number with at most 3 decimals"
    match c with
    | 'N' | 'O' => pure ()
    | 'X' => tx := some v
    | 'Y' => ty := some v
    | 'Z' => tz := some v
    | 'H' => hword := true
    | 'F' =>
      unless 0 < v do fail n "F: the feed must be positive"
      st := { st with feed := some v }
    | 'S' =>
      let some r := whole? v | fail n s!"S{s}: the spindle speed must be a whole number"
      st := { st with rpm := some r }
    | 'T' =>
      let some t := whole? v | fail n s!"T{s}: the tool number must be a whole number"
      st := { st with pending := some t }
    | 'M' =>
      let some m := whole? v | fail n s!"M{s} is not a whole number"
      ms := ms ++ [m]
    | 'G' =>
      let some g := whole? v | fail n s!"G{s} is not in the subset"
      match g with
      | 0 | 1 =>
        if motion then fail n "two motion codes (G0, G1) on one line"
        motion := true
        st := { st with mode := some (g == 0) }
      | 17 | 40 | 49 | 80 | 94 => pure ()
      | 43 => g43 := true
      | 20 => fail n "G20 (inches) is not in the subset: write the program in millimetres, G21"
      | 21 => st := { st with metric := true }
      | 90 => st := { st with absolute := true }
      | 91 => st := { st with absolute := false }
      | 54 | 55 | 56 | 57 | 58 | 59 =>
        let some o := cfg.offsets.lookup g | fail n s!"G{g}: the certificate gives no offset for it"
        st := { st with off := some o }
      | _ => fail n s!"G{g} is not in the subset (arcs, canned cycles, cutter compensation and \
          returns to home are not read yet)"
    | _ => fail n s!"the word {c}{s} is not in the subset"
  if hword && !g43 then fail n "H is read only with G43"
  for m in ms do
    match m with
    | 0 | 1 | 7 | 8 | 9 => pure ()
    | 2 | 30 => st := { st with ended := true }
    | 3 | 4 => st := { st with spinning := true }
    | 5 => st := { st with spinning := false }
    | 6 =>
      let some t := st.pending | fail n "M6 without a tool (T)"
      st := { st with tool := t, pending := none }
    | _ => fail n s!"M{m} is not in the subset"
  if tx.isSome || ty.isSome || tz.isSome then
    unless st.metric do fail n "a motion before G21: the unit is not known"
    let some rapid := st.mode | fail n "a motion without G0 or G1"
    let some off := st.off | fail n "no work offset is active (G54 to G59)"
    let p := st.pos
    let target : P3 := if st.absolute then
        ⟨tx.elim p.x (· + off.x), ty.elim p.y (· + off.y), tz.elim p.z (· + off.z)⟩
      else ⟨p.x + tx.getD 0, p.y + ty.getD 0, p.z + tz.getD 0⟩
    let feed ← if rapid then pure 0 else match st.feed with
      | some f => pure f
      | none => fail n "a cutting move (G1) before any feed (F)"
    let rpm ← if st.spinning then match st.rpm with
      | some r => pure r
      | none => fail n "the spindle turns (M3 or M4) without a speed (S)"
      else pure 0
    let mv : Move := ⟨n, rapid, p, target, feed, st.spinning, rpm, st.tool⟩
    st := { st with pos := target }
    if mv.a != mv.b then return (st, out.push mv)
  return (st, out)

/-- The moves that a program orders, or the first line that is not in the subset. -/
def parse (cfg : Cfg) (text : String) : Except String (Array Move) := do
  let mut st : St := ⟨cfg.start, cfg.offsets.lookup 54, true, none, none, none, false, 0, none,
    false, false⟩
  let mut out : Array Move := #[]
  let mut n := 0
  for raw in text.splitOn "\n" do
    n := n + 1
    if st.ended || raw.startsWith "%" then continue
    let ws ← (words raw.toList []).mapError fun e => s!"line {n}: {e}"
    if ws.isEmpty then continue
    let r ← step cfg n ws st out
    st := r.1
    out := r.2
  return out

/-! ### The machine, the tools and the obstacles -/

/-- A cylinder of a tool, all around its axis, from `lo` to `hi` above the tip (micrometres). -/
structure Cyl where
  /-- Radius. -/
  r : Int
  /-- Lowest height above the tip. -/
  lo : Int
  /-- Highest height above the tip. -/
  hi : Int
  /-- Whether it is the cutting part of the tool: it may enter the stock when it cuts. -/
  cutting : Bool
  deriving Inhabited, DecidableEq, Repr

/-- A tool: its number, and the cylinders that it takes in space. -/
structure Tool where
  /-- The number that `T` and `M6` give. -/
  number : Nat
  /-- The cylinders of the tool and of its holder. -/
  cyls : List Cyl
  deriving Inhabited

/-- What the tool must not enter, in two trees of prisms (triangles of the plane between two
heights): the solid obstacles (clamps, the vise, the finished part) and the stock, which the
cutting part may enter when it cuts. -/
structure Scene where
  /-- What no part of the tool may enter. -/
  solid : Englib.Core.Clearance.Tree
  /-- What the cutting part may enter while it cuts. -/
  stock : Englib.Core.Clearance.Tree
  deriving Inhabited

/-- An obstacle with its name, for the answers only. -/
structure Named where
  /-- Its name. -/
  name : String
  /-- Its prisms. -/
  prisms : List Englib.Core.Clearance.Prism
  /-- Whether it is stock. -/
  stock : Bool
  deriving Inhabited

/-- What the machine can do. -/
structure Machine where
  /-- The lowest corner of the travel. -/
  lo : P3
  /-- The highest corner of the travel. -/
  hi : P3
  /-- The largest feed, in micrometres per minute. -/
  maxFeed : Int
  /-- The lowest speed of the spindle when it cuts. -/
  minRpm : Nat
  /-- The highest speed of the spindle. -/
  maxRpm : Nat
  deriving Inhabited

/-- The point is in the travel of the machine. -/
def P3.inside (p : P3) (M : Machine) : Bool :=
  M.lo.x ≤ p.x && p.x ≤ M.hi.x && M.lo.y ≤ p.y && p.y ≤ M.hi.y && M.lo.z ≤ p.z && p.z ≤ M.hi.z

/-- The machine allows the move: both ends in the travel (so the whole move, which is in the box
of its ends), and a cutting move with a feed and a spindle speed within the limits. -/
def Machine.allows (M : Machine) (m : Move) : Bool :=
  m.a.inside M && m.b.inside M &&
  (m.rapid || (decide (m.feed ≤ M.maxFeed) && m.spinning && decide (M.minRpm ≤ m.rpm))) &&
  decide (m.rpm ≤ M.maxRpm)

/-- The box of the two ends of a move, in the plane (the heights are not used). -/
def Move.box (m : Move) : Englib.Core.Clearance.Box :=
  ⟨min m.a.x m.b.x, min m.a.y m.b.y, max m.a.x m.b.x, max m.a.y m.b.y, 0, 0⟩

/-- The move goes straight up: a rapid move with the same place in the plane and no lower end.
The tool is already where it starts, so its cutting part only leaves the material that it cut. -/
def Move.rises (m : Move) : Bool := m.rapid && m.a.x == m.b.x && m.a.y == m.b.y && m.a.z ≤ m.b.z

/-- The cylinder carried by the move, in a tree of prisms: at least `r` from every one, at the
heights that the cylinder takes during the move. A cutting move is the straight line; a rapid move
may be any path in the box of its ends. The heights are taken together, for the whole move: exact
for vertical and for horizontal moves, and a little strict for oblique ones. -/
def Move.clearTree (m : Move) (c : Cyl) (T : Englib.Core.Clearance.Tree) : Bool :=
  let z0 := min m.a.z m.b.z + c.lo
  let z1 := max m.a.z m.b.z + c.hi
  if m.rapid then T.clearBox m.box c.r z0 z1
  else T.clear ⟨m.a.x, m.a.y⟩ ⟨m.b.x, m.b.y⟩ c.r z0 z1

/-- The cylinder, carried by the move, stays clear of the scene. The cutting part may be in stock
when it cuts, or when it goes straight up. -/
def Cyl.clearOf (c : Cyl) (m : Move) (S : Scene) : Bool :=
  m.clearTree c S.solid && ((c.cutting && (!m.rapid || m.rises)) || m.clearTree c S.stock)

/-- The tool of a move is in the list, and none of its cylinders comes into the scene. -/
def moveClear (tools : List Tool) (S : Scene) (m : Move) : Bool :=
  match tools.find? (·.number == m.tool) with
  | none => false
  | some t => t.cyls.all fun c => c.clearOf m S

/-- No tool has a negative radius. -/
def toolsOk (tools : List Tool) : Bool := tools.all fun t => t.cyls.all fun c => 0 ≤ c.r

/-- Every move is allowed by the machine and clear of the scene. -/
def checkMoves (M : Machine) (tools : List Tool) (S : Scene) (moves : Array Move) : Bool :=
  moves.all fun m => M.allows m && moveClear tools S m

/-- The scene made of one obstacle (to tell which one is hit). -/
def Named.scene (o : Named) : Scene :=
  let t := Englib.Core.Clearance.Tree.ofList o.prisms.length o.prisms
  if o.stock then ⟨.empty, t⟩ else ⟨t, .empty⟩

/-- What is wrong with the first move that fails, in words; `none` if every move is right. Only
for the answer: the proof is `checkMoves`. -/
def diagnose (M : Machine) (tools : List Tool) (S : Scene) (named : Array Named)
    (moves : Array Move) : Option String := Id.run do
  let um := fun (v : Int) => s!"{(v : Int) / 1000}.{(v.natAbs % 1000) / 100}{(v.natAbs % 100) / 10}\
    {v.natAbs % 10}"
  for m in moves do
    unless m.a.inside M && m.b.inside M do
      return some s!"line {m.line}: the tool leaves the travel of the machine \
        ({um m.b.x}, {um m.b.y}, {um m.b.z})"
    unless m.rapid || decide (m.feed ≤ M.maxFeed) do
      return some s!"line {m.line}: the feed {um m.feed} is above the limit {um M.maxFeed}"
    unless m.rapid || m.spinning do
      return some s!"line {m.line}: a cutting move with the spindle off"
    unless m.rapid || decide (M.minRpm ≤ m.rpm) do
      return some s!"line {m.line}: the spindle turns at {m.rpm}, below {M.minRpm}"
    unless decide (m.rpm ≤ M.maxRpm) do
      return some s!"line {m.line}: the spindle turns at {m.rpm}, above {M.maxRpm}"
    match tools.find? (·.number == m.tool) with
    | none => return some s!"line {m.line}: tool {m.tool} is not in the list of tools"
    | some t =>
      for c in t.cyls do
        unless c.clearOf m S do
          let hit := named.find? fun o => !c.clearOf m o.scene
          return some s!"line {m.line}: the {if c.cutting then "cutting part" else "holder"} \
            of tool {t.number} may touch \"{(hit.map (·.name)).getD "an obstacle"}\""
  return none

end Englib.Manufacturing.Cnc
