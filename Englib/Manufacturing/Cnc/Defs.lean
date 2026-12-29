/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Clearance.Defs
public import Englib.Core.Clearance.Cone.Defs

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
* Units: `G21` (millimetres) or `G20` (inches) must come before the first motion. In inches, every
  length (`X Y Z I J K R Q F`, at most 4 decimals) is rounded to a micrometre (the feed up) and the
  tool is made wider by `inchGrow` micrometres; incremental coordinates (`G91`) are read in
  millimetres only, because the roundings would add up.
* Work offset: `G54` to `G59`, from the certificate. `G54` is active at the start.
* Spindle: `S` (whole revolutions per minute), `M3`, `M4`, `M5`. Tools: `T` and `M6`.
* Arcs `G2`, `G3` in the plane of `X` and `Y` (`G17`), with `I J` (the centre, from the start) or
  `R` (the radius: positive for the shorter arc, negative for the longer; the centre is computed
  without any approximation beyond a micrometre, and the arc is widened by `rFormPad`).
* Arcs in the planes `G18` (`Z` and `X`, centre `I K`) and `G19` (`Y` and `Z`, centre `J K`): the
  tool is taken anywhere in the boxes round the pieces of the arc (`Move.box`, `arcBoxesUV`).
* `G92` (the offset such that the tool is where the coordinates say) and subprograms (`M98 P L`,
  `O ... M99` after the end of the program).
* Canned cycles `G73 G74 G81 G82 G83 G84 G85 G86 G89` (`G80` ends them, `G98 G99`), `G28 G30 G53
  G4`.
* Cutter compensation `G41 G42` (`G40` ends it), if the certificate gives its reach: the tool
  axis may then be anywhere within that reach of the programmed point.
* Without effect: `G49 G61 G64 G94`, `G43 H`, `M0 M1 M7 M8 M9`.
* End: `M2` or `M30`. Later lines are not read.

* Parameters `#1` to `#199` and `#500` to `#999`, set by a line `#n = expression` (alone on its
  line) and used in any word as `#n` or `[expression]` (`+ - * /`, brackets, exact fractions:
  a value is refused if it has more than three decimals where it is used). They are global,
  except `#1` to `#33`, which a `G65` call gives its own (below).

* Control: `GOTO n`, `IF [a EQ b] GOTO n`, `IF [a EQ b] THEN #1 = ..` and `WHILE [..] DOm` ..
  `ENDm` (`EQ NE GT LT GE LE`, in the program or subprogram that holds them; at most
  `maxRunLines` lines are run). Functions `SIN COS TAN ASIN ACOS ATAN SQRT ABS FIX FUP ROUND MOD`,
  where the result is exact. The parameters `#5001` to `#5003` (position in the work), `#5021` to
  `#5023` (in the machine) and the offsets `#5201`, `#5221`, ... may be read. `AND OR XOR` on
  whole numbers that are not negative, in values and between conditions
  (`[[#1 GT 0] AND [#2 LT 5]]`).
* `G65 P.. L.. A..` calls a subprogram as a macro: the letters of the arguments set the local
  variables `#1` to `#33` (`A` is `#1`, `B` is `#2`, `I` is `#4`, `D` is `#7`, ...), which the
  caller gets back unchanged afterwards. No `G66`.
* `G76` and `G87`: the tool is shifted by `Q` in a direction that the controller chooses, so the
  tip is taken anywhere in the square of side `2 Q` round the axis, over the height that it
  covers (`Move.box`).

Not read, and refused: the other parameters of the controller (`#3000`, the modal ones, ...),
`BIN`, `G66` and the other macro calls, other axes.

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

open Englib.Core.Clearance (isqrtUp isqrtDown sectorChain coneAll Pt)

/-- A point of the machine, in micrometres. -/
structure P3 where
  /-- Along the first axis. -/
  x : Int
  /-- Along the second axis. -/
  y : Int
  /-- Along the third axis. -/
  z : Int
  deriving Inhabited, DecidableEq, Repr

/-- The circle of an arc in the plane of `x` and `y`: its centre, and whether the tool turns
counter-clockwise (`G3`) or clockwise (`G2`). -/
structure Arc where
  /-- The centre, in micrometres. -/
  c : Englib.Core.Clearance.Pt
  /-- Counter-clockwise. -/
  ccw : Bool
  /-- How much wider than the two radii of its ends the arc is taken, on each side, in
  micrometres: 0 for a centre given by `I` and `J`; `rFormPad` for a centre computed from `R`
  (the centre is rounded to a whole number of micrometres, so the circle is a little off). -/
  pad : Int := 0
  deriving Inhabited, DecidableEq, Repr

/-- How much an arc whose centre is computed from its radius (`R`) is widened, in micrometres:
the centre is rounded to the nearest micrometre (an error under 0.71) and its square root is
rounded down (an error under 0.01 for a chord of a millimetre), so each distance to the true
circle's points changes by under 1 on each side, and the two sides make 2. -/
def rFormPad : Int := 2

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
  /-- A vertical rapid move back down into the hole that the tool has just cut at the same
  place (a peck of `G83`): its cutting part moves in what it cut. -/
  inCut : Bool := false
  /-- A circular arc (`G2`, `G3`) in the plane of `x` and `y`, with `z` changing in a straight line
  (a helix); `none` for a straight move. -/
  arc : Option Arc := none
  /-- How far the tool axis may be from the programmed point in the plane while cutter
  compensation (`G41`, `G42`) is on, in micrometres; 0 when it is off. -/
  grow : Int := 0
  /-- For an arc in a plane that holds the axis `z` (`G18`, `G19`): boxes, each from its lowest
  to its highest corner, that together hold the whole path of the tool tip; empty otherwise. -/
  box : List (P3 × P3) := []
  deriving Inhabited, DecidableEq, Repr

/-- What the program is run on. -/
structure Cfg where
  /-- The work offsets: the number after `G` (54 to 59) and the machine position of the zero. -/
  offsets : List (Nat × P3)
  /-- Where the tool tip is before the first line. -/
  start : P3
  /-- The machine position that `G28` returns to, if the machine has one. -/
  home : Option P3 := none
  /-- The machine position that `G30` returns to, if the machine has one. -/
  home2 : Option P3 := none
  /-- How far above the depth already reached a peck of `G83` starts again: a parameter of the
  controller. -/
  peck : Option Int := none
  /-- How much the radius of an arc at its end may differ from its radius at its start: a
  parameter of the controller, in micrometres. -/
  arcTol : Option Int := none
  /-- With cutter compensation on (`G41`, `G42`), the largest distance in the plane between the
  tool axis and the programmed point: the radius offset in the controller's table, and what the
  controller adds at corners. A parameter of the controller and of the set-up, in micrometres. -/
  compReach : Option Int := none
  deriving Inhabited

/-- The digits of a number, or `none` if there is another character. -/
def natOf? (l : List Char) : Option Nat :=
  if l.all Char.isDigit then some (l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none

/-- The text before the first point, and the text after it, if there is one. -/
def splitDot : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '.' :: r => ([], some r)
  | c :: r => let p := splitDot r; (c :: p.1, p.2)

/-- A decimal number times `10 ^ k`: with `k = 3`, `"-12.345"` gives `-12345`. More than `k`
decimals are accepted only when the others are zeros. -/
def scaled (k : Nat) (s : String) : Option Int :=
  let parts : Bool × List Char := match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let sp := splitDot parts.2
  let fl := sp.2.getD []
  if sp.1.isEmpty && fl.isEmpty then none else
  match natOf? sp.1, natOf? (fl.take k ++ List.replicate (k - (fl.take k).length) '0'),
      (fl.drop k).all (· == '0') with
  | some i, some f, true =>
    let v : Int := ((i * 10 ^ k + f : Nat) : Int)
    some (if parts.1 then -v else v)
  | _, _, _ => none

/-- A decimal number in thousandths: `"-12.345"` gives `-12345`. More than three decimals are
accepted only when the others are zeros. -/
def milli (s : String) : Option Int := scaled 3 s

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

/-- An exact fraction (numerator, denominator above 0): the value of a parameter or of an
expression of a program. Nothing is rounded: a result that is not a number of at most three
decimals is refused where it is used. -/
abbrev Frac := Int × Nat

/-- The fraction `p / d` in lowest terms. -/
def Frac.norm (p : Int) (d : Nat) : Frac :=
  let g := Nat.gcd p.natAbs d
  if g == 0 then (p, d) else (p / (g : Int), d / g)

/-- The number as the text of a word, with three decimals, if it has at most three. -/
def Frac.text? (a : Frac) : Option String :=
  let m := a.1 * 1000
  if a.2 == 0 || m % (a.2 : Int) != 0 then none else
    let k := m / (a.2 : Int)
    let w := k.natAbs
    let fr := toString (w % 1000)
    some ((if k < 0 then "-" else "") ++ toString (w / 1000) ++ "." ++
      String.ofList (List.replicate (3 - fr.length) '0') ++ fr)

/-- The parameters of a program that may be set: `#1` to `#199` and `#500` to `#999` (the others
are the controller's own). Their values are global to the program and its subprograms. -/
def userVar (k : Nat) : Bool := (1 ≤ k && k ≤ 199) || (500 ≤ k && k ≤ 999)

/-- The parameters of the controller that a program may read: the position of the tool in the
coordinates of the work (`#5001` to `#5003`) and of the machine (`#5021` to `#5023`), the external
offset (`#5201` to `#5203`, always 0) and the offsets `G54` to `G59` (`#5221` to `#5223`, then
twenty more for each). A position is where the previous move ended. -/
def sysReadable (k : Nat) : Bool :=
  (5001 ≤ k && k ≤ 5003) || (5021 ≤ k && k ≤ 5023) || (5201 ≤ k && k ≤ 5203) ||
    (5221 ≤ k && k ≤ 5323 && (k - 5221) % 20 ≤ 2)

/-- The largest `n` with `n * n ≤ m`, by Newton's method from above. -/
partial def natSqrt (m : Nat) : Nat :=
  if m < 2 then m else go m
where
  /-- The steps of the method. -/
  go (x : Nat) : Nat :=
    let y := (x + m / x) / 2
    if y < x then go y else x

/-- The square root of a fraction, if it is a fraction. -/
def Frac.sqrt? (a : Frac) : Option Frac :=
  if a.1 < 0 then none else
    let p := natSqrt a.1.toNat
    let q := natSqrt a.2
    if p * p == a.1.toNat && q * q == a.2 then some (Frac.norm p q) else none

/-- The sine of an angle in degrees, where it is a whole number or a half (multiples of 30). -/
def sinExact? (deg : Frac) : Option Frac :=
  if deg.2 != 1 then none else
  match (deg.1 % 360).toNat with
  | 0 | 180 => some (0, 1)
  | 30 | 150 => some (1, 2)
  | 90 => some (1, 1)
  | 210 | 330 => some (-1, 2)
  | 270 => some (-1, 1)
  | _ => none

/-- The local variable that the letter of an argument of `G65` sets (`A` is `#1`, `B` is `#2`,
`I` is `#4`, `D` is `#7`, and so on, as on the usual controllers). -/
def macroArg (c : Char) : Option Nat :=
  match c with
  | 'A' => some 1 | 'B' => some 2 | 'C' => some 3 | 'I' => some 4 | 'J' => some 5
  | 'K' => some 6 | 'D' => some 7 | 'E' => some 8 | 'F' => some 9 | 'H' => some 11
  | 'M' => some 13 | 'Q' => some 17 | 'R' => some 18 | 'S' => some 19 | 'T' => some 20
  | 'U' => some 21 | 'V' => some 22 | 'W' => some 23 | 'X' => some 24 | 'Y' => some 25
  | 'Z' => some 26 | _ => none

/-- A function of the language of a program (`SIN`, `COS`, `TAN`, `ASIN`, `ACOS`, `ATAN`, `SQRT`,
`ABS`, `FIX`, `FUP`, `ROUND`; angles in degrees), at a value. The ones that give a number that is
not a fraction are read only where the result is exact: `SQRT[4]`, `SIN[30]`, `ACOS[0.5]`. -/
def applyFn (name : String) (v : Frac) : Except String Frac :=
  let bad : Except String Frac := throw s!"{name}[{v.1}/{v.2}] is not a number that is exact: \
    the functions SIN, COS, TAN, ASIN, ACOS, ATAN and SQRT are read where the result is a \
    fraction"
  let ok (a : Int) (b : Nat := 1) : Except String Frac := pure (Frac.norm a b)
  match name with
  | "ABS" => ok v.1.natAbs v.2
  | "FIX" => ok (v.1 / (v.2 : Int))
  | "FUP" => ok (-((-v.1) / (v.2 : Int)))
  | "ROUND" => ok ((2 * v.1 + v.2) / (2 * (v.2 : Int)))
  | "SQRT" => match v.sqrt? with
    | some s => pure s
    | none => bad
  | "SIN" => match sinExact? v with
    | some s => pure s
    | none => bad
  | "COS" => match sinExact? (Frac.norm (v.1 + 90 * v.2) v.2) with
    | some s => pure s
    | none => bad
  | "TAN" =>
    if v.2 != 1 then bad else
    match (v.1 % 360).toNat with
    | 0 | 180 => ok 0
    | 45 | 225 => ok 1
    | 135 | 315 => ok (-1)
    | 90 | 270 => throw "TAN of 90 or 270 degrees is not defined"
    | _ => bad
  | "ASIN" =>
    if v == (0, 1) then ok 0 else if v == (1, 2) then ok 30 else if v == (1, 1) then ok 90
    else if v == (-1, 2) then ok (-30) else if v == (-1, 1) then ok (-90) else bad
  | "ACOS" =>
    if v == (1, 1) then ok 0 else if v == (1, 2) then ok 60 else if v == (0, 1) then ok 90
    else if v == (-1, 2) then ok 120 else if v == (-1, 1) then ok 180 else bad
  | "ATAN" => if v == (0, 1) then ok 0 else if v == (1, 1) then ok 45
    else if v == (-1, 1) then ok (-45) else bad
  | _ => throw s!"{name} is not a function that is read (SIN COS TAN ASIN ACOS ATAN SQRT ABS FIX \
    FUP ROUND)"

/-- Digits of a number, with the rest of the characters. -/
def numberChars (cs : List Char) : List Char × List Char :=
  cs.span fun d => d.isDigit || d == '.'

/-- `a AND b`, `a OR b`, `a XOR b` of the language of a program, on whole numbers that are not
negative (bit by bit, as the controllers do). Anything else is refused. -/
def bitOp (name : String) (a b : Frac) : Except String Frac :=
  if a.2 != 1 || b.2 != 1 || a.1 < 0 || b.1 < 0 then
    throw s!"{name} is read on whole numbers that are not negative"
  else
    let x := a.1.toNat
    let y := b.1.toNat
    let z : Nat := match name with
      | "AND" => x &&& y
      | "OR" => x ||| y
      | _ => x ^^^ y
    pure (Frac.norm z 1)

mutual
/-- A value `[..]`, `#n` or a number, with an optional sign before it. -/
partial def primary (vars : List (Nat × Frac)) (cs : List Char) :
    Except String (Frac × List Char) :=
  match cs.dropWhile (· == ' ') with
  | '-' :: r => do
    let (v, r') ← primary vars r
    pure ((-v.1, v.2), r')
  | '+' :: r => primary vars r
  | '[' :: r => do
    let (v, r') ← expr vars r
    match r'.dropWhile (· == ' ') with
    | ']' :: r'' => pure (v, r'')
    | _ => throw "a [ is not closed by ] in an expression"
  | '#' :: r =>
    let (ds, r') := r.span Char.isDigit
    match (String.ofList ds).toNat? with
    | none => throw "# needs the number of a parameter (#1, #2, ...)"
    | some k =>
      if !(userVar k || sysReadable k) then
        throw s!"#{k} is a variable of the controller, not read"
      else match vars.lookup k with
        | some v => pure (v, r')
        | none => throw s!"#{k} is used before it is set"
  | cs' =>
    if cs'.head?.any Char.isAlpha then do
      let (nm, r') := cs'.span Char.isAlpha
      let name := (String.ofList nm).toUpper
      match r' with
      | '[' :: r'' =>
        let (v, r3) ← expr vars r''
        match r3.dropWhile (· == ' ') with
        | ']' :: r4 => pure (← applyFn name v, r4)
        | _ => throw s!"a [ is not closed by ] after {name}"
      | _ => throw s!"{name} in an expression: a function is written with brackets, SQRT[4]"
    else
    let (ds, r') := numberChars cs'
    match scaled 3 (String.ofList ds) with
    | some m => if ds.isEmpty then throw "a number was expected in an expression"
        else pure (Frac.norm m 1000, r')
    | none => throw s!"{String.ofList ds} is not a number with at most 3 decimals"

/-- A product or a quotient of values. -/
partial def term (vars : List (Nat × Frac)) (cs : List Char) :
    Except String (Frac × List Char) := do
  let (v, r) ← primary vars cs
  termRest vars v r

/-- The rest of a product, after its first value. -/
partial def termRest (vars : List (Nat × Frac)) (v : Frac) (cs : List Char) :
    Except String (Frac × List Char) :=
  match cs.dropWhile (· == ' ') with
  | '*' :: r => do
    let (w, r') ← primary vars r
    termRest vars (Frac.norm (v.1 * w.1) (v.2 * w.2)) r'
  | '/' :: r => do
    let (w, r') ← primary vars r
    if w.1 == 0 then throw "a division by zero in an expression"
    let s : Int := if w.1 < 0 then -1 else 1
    termRest vars (Frac.norm (s * v.1 * w.2) (v.2 * w.1.natAbs)) r'
  | c1 :: c2 :: c3 :: r =>
    if (String.ofList [c1, c2, c3]).toUpper == "AND" then do
      let (w, r') ← primary vars r
      termRest vars (← bitOp "AND" v w) r'
    else if (String.ofList [c1, c2, c3]).toUpper == "MOD" then do
      let (w, r') ← primary vars r
      if w.1 == 0 then throw "a division by zero in an expression (MOD)"
      -- a MOD b = a - b * floor (a / b), with a = p / q and b = r / s
      let num : Int := v.1 * w.2
      let den : Int := (v.2 : Int) * w.1
      let fl : Int := if den < 0 then (-num) / (-den) else num / den
      termRest vars (Frac.norm (v.1 * w.2 - w.1 * fl * (v.2 : Int)) (v.2 * w.2)) r'
    else pure (v, cs)
  | _ => pure (v, cs)

/-- A sum of products. -/
partial def expr (vars : List (Nat × Frac)) (cs : List Char) :
    Except String (Frac × List Char) := do
  let (v, r) ← term vars cs
  exprRest vars v r

/-- The rest of a sum, after its first product. -/
partial def exprRest (vars : List (Nat × Frac)) (v : Frac) (cs : List Char) :
    Except String (Frac × List Char) :=
  match cs.dropWhile (· == ' ') with
  | '+' :: r => do
    let (w, r') ← term vars r
    exprRest vars (Frac.norm (v.1 * w.2 + w.1 * v.2) (v.2 * w.2)) r'
  | '-' :: r => do
    let (w, r') ← term vars r
    exprRest vars (Frac.norm (v.1 * w.2 - w.1 * v.2) (v.2 * w.2)) r'
  | c1 :: c2 :: r =>
    if (String.ofList [c1, c2]).toUpper == "OR" then do
      let (w, r') ← term vars r
      exprRest vars (← bitOp "OR" v w) r'
    else match r with
    | c3 :: r3 =>
      if (String.ofList [c1, c2, c3]).toUpper == "XOR" then do
        let (w, r') ← term vars r3
        exprRest vars (← bitOp "XOR" v w) r'
      else pure (v, cs)
    | _ => pure (v, cs)
  | _ => pure (v, cs)
end

/-- Replace each `#n` and `[expression]` of the text of a line by its value, outside the
comments. -/
partial def substVars (vars : List (Nat × Frac)) (cs acc : List Char) : Except String (List Char) :=
  match cs with
  | [] => .ok acc.reverse
  | c :: r =>
    if c == ';' then .ok (acc.reverse ++ cs)
    else if c == '(' then
      let (cm, rest) := r.span (· != ')')
      substVars vars (rest.drop 1) ((')' :: cm.reverse) ++ '(' :: acc)
    else if c == '#' || c == '[' || ((c == '-' || c == '+') && (r.head? == some '#' ||
        r.head? == some '[')) then do
      let (v, r') ← primary vars cs
      let some s := v.text? | throw "an expression whose value is not a number of at most three \
        decimals"
      substVars vars r' (s.toList.reverse ++ acc)
    else substVars vars r (c :: acc)

/-- The text of a line with every `#n` and every `[...]` (brackets may nest) replaced by `0`, to
look for its codes (`M2`, `M30`, `M99`, `O`) without knowing the values. -/
partial def blankExprs (cs : List Char) (depth : Nat) (acc : List Char) : List Char :=
  match cs with
  | [] => acc.reverse
  | c :: r =>
    if depth > 0 then
      blankExprs r (if c == '[' then depth + 1 else if c == ']' then depth - 1 else depth) acc
    else if c == '[' then blankExprs r 1 ('0' :: acc)
    else if c == '#' then blankExprs (r.dropWhile Char.isDigit) 0 ('0' :: acc)
    else blankExprs r 0 (c :: acc)

/-- A line that sets a parameter, `#n = expression`, and nothing else: the parameter and its value.
-/
def assignment? (vars : List (Nat × Frac)) (raw : String) :
    Except String (Option (Nat × Frac)) :=
  let cs := raw.toList.dropWhile (· == ' ')
  let cs := match cs with
    | c :: r => if (c == 'N' || c == 'n') && r.head?.any Char.isDigit then
        (r.dropWhile Char.isDigit).dropWhile (· == ' ') else cs
    | [] => cs
  match cs with
  | '#' :: r =>
    let (ds, r') := r.span Char.isDigit
    match (String.ofList ds).toNat?, r'.dropWhile (· == ' ') with
    | some k, '=' :: e => do
      unless userVar k do throw s!"#{k} is a variable of the controller, not set here"
      let (v, rest) ← expr vars e
      match rest.dropWhile (· == ' ') with
      | [] => pure (some (k, v))
      | ';' :: _ => pure (some (k, v))
      | '(' :: _ => pure (some (k, v))
      | _ => throw "a line that sets a parameter has nothing else on it"
    | _, _ => pure none
  | _ => pure none

/-- A canned cycle that is on (`G81`, `G82`, `G83`): its depth, its plane of return and the step of
a peck, in machine coordinates, and the height at which the cycle began. -/
structure Cyc where
  /-- 73, 74, 81, 82, 83, 84, 85, 86 or 89. -/
  code : Nat
  /-- The depth. -/
  z : Option Int
  /-- The plane of return (`R`). -/
  r : Option Int
  /-- The depth of a peck (`Q`). -/
  q : Option Int
  /-- The height of the tool when the cycle began (the level that `G98` goes back to). -/
  init : Int
  deriving Inhabited

/-- A motion code that stays on. -/
inductive Motion where
  /-- `G0`. -/
  | rapid
  /-- `G1`. -/
  | line
  /-- `G2`: an arc clockwise. -/
  | cw
  /-- `G3`: an arc counter-clockwise. -/
  | ccw
  deriving Inhabited, DecidableEq

/-- Where the program is, and what is on. -/
structure St where
  /-- The tool tip, in machine coordinates. -/
  pos : P3
  /-- The work offset in use. -/
  off : Option P3
  /-- Absolute (`G90`) or relative (`G91`) coordinates. -/
  absolute : Bool
  /-- The motion code in use. -/
  mode : Option Motion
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
  /-- Whether the program is in inches (`G20`): lengths are rounded to a micrometre. -/
  inch : Bool := false
  /-- Whether `M2` or `M30` was read. -/
  ended : Bool
  /-- The canned cycle that is on, if any. -/
  cycle : Option Cyc := none
  /-- `G99`: a cycle returns to the plane `R`; with `G98` (the default) to where it began. -/
  retractR : Bool := false
  /-- The reach of the cutter compensation that is on (`G41`, `G42`); 0 when it is off. -/
  grow : Int := 0
  /-- Whether `G92` set the offset: a later `G54` to `G59` is then refused, because controllers
  differ on whether the shift of `G92` stays. -/
  shifted : Bool := false
  /-- The plane of the arcs: 0 for `G17` (`X` and `Y`), 1 for `G18` (`Z` and `X`), 2 for `G19` (`Y`
  and `Z`). -/
  plane : Nat := 0
  /-- The work offsets in force: `G10 L2` changes them. -/
  table : List (Nat × P3) := []
  /-- The number (54 to 59) of the work offset in use, if one was chosen. -/
  offNum : Option Nat := none
  /-- `G90.1`: the centre of an arc is given by absolute coordinates; `G91.1` (the default): from
  the start. -/
  centreAbs : Bool := false
  deriving Inhabited

/-- An error, with the line of the program. -/
def fail {α : Type} (n : Nat) (m : String) : Except String α := .error s!"line {n}: {m}"

/-- A whole number of units from a number in thousandths, or `none`. -/
def whole? (v : Int) : Option Nat := if v % 1000 == 0 && 0 ≤ v then some (v / 1000).toNat else none

/-- The most that a length read in inches can differ from the true one, per coordinate, after
its rounding to a micrometre: half a micrometre. In a program in inches the tool is made wider,
and the travel smaller, by `inchGrow` micrometres: three, for a point, a centre and a radius. -/
def inchGrow : Int := 3

/-- The growth of the tool and of the walls of the travel for a move: the cutter compensation, and
the rounding of lengths in inches. -/
def St.moveGrow (st : St) : Int := st.grow + if st.inch then inchGrow else 0

/-- The moves between waypoints (rapid or cutting, and whether it is a move in the hole that the
tool has just cut), from `p`; a waypoint where the tool already is gives no move. -/
def legs (n : Nat) (st : St) (feed : Int) (rpm : Nat) (p : P3) (ws : List (Bool × Bool × P3)) :
    P3 × Array Move := Id.run do
  let mut p := p
  let mut out : Array Move := #[]
  for (rapid, cut, b) in ws do
    if p != b then
      out := out.push
        ⟨n, rapid, p, b, if rapid then 0 else feed, st.spinning, rpm, st.tool, cut, none,
          st.moveGrow, []⟩
      p := b
  return (p, out)

/-- The waypoints of one hole of a canned cycle at `(x, y)`, from the tool at `p`. -/
def holeWaypoints (st : St) (c : Cyc) (z r : Int) (x y : Int) (clr : Int) :
    List (Bool × Bool × P3) := Id.run do
  let top := max st.pos.z r
  let mut ws : List (Bool × Bool × P3) := []
  if st.pos.z < r then ws := ws ++ [(true, false, ⟨st.pos.x, st.pos.y, r⟩)]
  ws := ws ++ [(true, false, ⟨x, y, top⟩), (true, false, ⟨x, y, r⟩)]
  if c.code == 83 || c.code == 73 then
    let q := c.q.getD 1
    let mut depth := r
    for _ in [0:((r - z).toNat / q.toNat + 2)] do
      if depth ≤ z then break
      let next := max z (depth - q)
      ws := ws ++ [(false, false, ⟨x, y, next⟩)]
      depth := next
      if next > z then
        if c.code == 73 then
          -- a short retraction in the hole, that breaks the chip
          ws := ws ++ [(true, true, ⟨x, y, min r (depth + clr)⟩)]
        else
          ws := ws ++ [(true, false, ⟨x, y, r⟩), (true, true, ⟨x, y, min r (depth + clr)⟩)]
  else
    ws := ws ++ [(false, false, ⟨x, y, z⟩)]
    -- tapping, boring: the way out is at the feed
    if c.code == 84 || c.code == 74 || c.code == 85 || c.code == 89 then
      ws := ws ++ [(false, false, ⟨x, y, r⟩)]
  let back := if st.retractR then r else max c.init r
  return ws ++ [(true, false, ⟨x, y, back⟩)]

/-- The quarter of the circle that a direction from the centre is in, counter-clockwise from the
direction `(1, 0)`: 0 for angles from 0 (included) to 90 (excluded) degrees, and so on. -/
def quarter (du dv : Int) : Nat :=
  if 0 < du && 0 ≤ dv then 0 else if du ≤ 0 && 0 < dv then 1 else if du < 0 && dv ≤ 0 then 2 else 3

/-- Boxes round an arc in a plane of two axes `(u, v)`, each as `(u0, u1, v0, v1)`: the centre
`(cu, cv)`, the start `(au, av)`, the end `(bu, bv)`, the sense (`true` for counter-clockwise), the
radius `big` that the tool may reach, and the `margin` added on every side (the difference of the
radii of the two ends, and the rounding of the centre). The arc is cut at the extreme points of
the circle that it passes (all four if the two ends are in the same quarter and the arc is not the
short way round), so that each piece lies in one quarter, where both coordinates change in one
sense: its box is the box of its two ends. -/
def arcBoxesUV (cu cv au av bu bv : Int) (ccw : Bool) (big margin : Int) :
    List (Int × Int × Int × Int) := Id.run do
  let sa := if ccw then (au - cu, av - cv) else (bu - cu, bv - cv)
  let sb := if ccw then (bu - cu, bv - cv) else (au - cu, av - cv)
  let qa := quarter sa.1 sa.2
  let qb := quarter sb.1 sb.2
  let cross := sa.1 * sb.2 - sa.2 * sb.1
  let k : Nat := if qa == qb then (if 0 < cross then 0 else 4) else (qb + 4 - qa) % 4
  let mut pts : List (Int × Int) := [(cu + sa.1, cv + sa.2)]
  for i in [1:k + 1] do
    pts := pts ++ [match (qa + i) % 4 with
      | 0 => (cu + big, cv)
      | 1 => (cu, cv + big)
      | 2 => (cu - big, cv)
      | _ => (cu, cv - big)]
  pts := pts ++ [(cu + sb.1, cv + sb.2)]
  let mut out : List (Int × Int × Int × Int) := []
  for (p, q) in pts.zip pts.tail do
    out := out ++ [(min p.1 q.1 - margin, max p.1 q.1 + margin, min p.2 q.2 - margin,
      max p.2 q.2 + margin)]
  return out

/-- The words that are lengths (and so are in inches after `G20`): the axes, the centre and the
radius of an arc, the depth `Q` of a cycle, and the feed. -/
def isLength (c : Char) : Bool := "XYZIJKRQF".toList.contains c

/-- The length in the text `s`, in inches with at most four decimals, in micrometres, and whether
it is exact (`1 in = 25.4 mm`, so `0.0001 in = 2.54` µm). Rounded to the nearest, except the
feed, which is rounded up (a program is never taken slower than it is). -/
def inchMicro (up : Bool) (s : String) : Option (Int × Bool) :=
  (scaled 4 s).map fun v =>
    let p := v * 254
    (if up then (p + 99) / 100 else (2 * p + 100) / 200, p % 100 == 0)

/-- What one line does: the new state and the moves so far. -/
def step (cfg : Cfg) (n : Nat) (ws : List (Char × String)) (st : St) (out : Array Move) :
    Except String (St × Array Move) := do
  let mut st := st
  let mut tx : Option Int := none
  let mut ty : Option Int := none
  let mut tz : Option Int := none
  let mut rw : Option Int := none
  let mut qw : Option Int := none
  let mut iw : Option Int := none
  let mut jw : Option Int := none
  let mut kw : Option Int := none
  let mut pw := false
  let mut motion := false
  let mut cycleCode : Option Nat := none
  let mut cancel := false
  let mut g43 := false
  let mut g53 := false
  let mut dwell := false
  let mut home : Option Nat := none
  let mut hword := false
  let mut dword := false
  let mut g92 := false
  let mut g64 := false
  let mut g10 := false
  let mut lw : Option Int := none
  let mut pv : Option Int := none
  let mut comp := false
  let mut ms : List Nat := []
  for (c, s) in ws do
    let v ← if st.inch && isLength c then
        match inchMicro (c == 'F') s with
        | some (v, exact) =>
          if c == 'Q' && !exact then
            fail n s!"Q{s}: a depth of a peck in inches must be a whole number of micrometres"
          else pure v
        | none => fail n s!"{c}{s} is not a number of inches with at most 4 decimals"
      else match milli s with
        | some v => pure v
        | none => fail n s!"{c}{s} is not a number with at most 3 decimals"
    match c with
    | 'N' | 'O' => pure ()
    | 'X' => tx := some v
    | 'Y' => ty := some v
    | 'Z' => tz := some v
    | 'R' => rw := some v
    | 'Q' => qw := some v
    | 'I' => iw := some v
    | 'J' => jw := some v
    | 'K' => kw := some v
    | 'P' =>
      pw := true
      pv := some v
    | 'L' => lw := some v
    | 'H' => hword := true
    | 'D' => dword := true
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
      match (if v == 90100 then some true else if v == 91100 then some false else none) with
      | some b => st := { st with centreAbs := b }
      | none =>
        let some g := whole? v | fail n s!"G{s} is not in the subset"
        match g with
        | 0 | 1 =>
          if motion then fail n "two motion codes (G0, G1, G81 ...) on one line"
          motion := true
          cancel := true
          st := { st with mode := some (if g == 0 then .rapid else .line) }
        | 2 | 3 =>
          if motion then fail n "two motion codes (G0, G1, G81 ...) on one line"
          motion := true
          cancel := true
          st := { st with mode := some (if g == 2 then .cw else .ccw) }
        | 73 | 74 | 76 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 89 =>
          if motion then fail n "two motion codes (G0, G1, G81 ...) on one line"
          motion := true
          cycleCode := some g
        | 80 => cancel := true
        | 4 => dwell := true
        | 28 | 30 => home := some g
        | 53 => g53 := true
        | 92 => g92 := true
        | 98 => st := { st with retractR := false }
        | 99 => st := { st with retractR := true }
        | 49 | 61 | 94 => pure ()
        | 64 => g64 := true
        | 10 => g10 := true
        | 17 | 18 | 19 =>
          if st.grow != 0 then fail n s!"G{g} with cutter compensation on: compensation is read in \
  the plane of X and Y only"
          st := { st with plane := g - 17 }
        | 40 => st := { st with grow := 0 }
        | 41 | 42 =>
          comp := true
          if st.plane != 0 then fail n s!"G{g} in a plane other than G17 is not read"
          match cfg.compReach with
          | some k => st := { st with grow := k }
          | none => fail n s!"G{g}: the certificate gives no reach for cutter compensation (the \
              largest distance between the tool axis and the programmed point)"
        | 43 => g43 := true
        | 20 =>
          unless st.absolute do fail n "G20 with incremental coordinates (G91): the rounding of \
            each step would add up"
          st := { st with metric := true, inch := true }
        | 21 => st := { st with metric := true, inch := false }
        | 90 => st := { st with absolute := true }
        | 91 =>
          if st.inch then fail n "G91 in inches: the rounding of each step to a micrometre would \
            add up, so incremental coordinates are read in millimetres only"
          st := { st with absolute := false }
        | 54 | 55 | 56 | 57 | 58 | 59 =>
          if st.shifted then fail n s!"G{g} after G92: controllers differ on whether the shift of \
            G92 stays"
          let some o := st.table.lookup g | fail n s!"G{g}: the certificate gives no offset for it"
          st := { st with off := some o, offNum := some g }
        | _ => fail n s!"G{g} is not in the subset (the cycles G77, G88 and others, and the \
            codes of other machines, are not read)"
    | _ => fail n s!"the word {c}{s} is not in the subset"
  if g64 then
    -- G64 P.. Q..: the tolerance of the path, of no effect on the moves
    pw := false
    qw := none
  if lw.isSome && !g10 then fail n "L is read only with G10"
  if hword && !g43 then fail n "H is read only with G43"
  if dword && !comp then fail n "D is read only with G41 or G42"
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
  if dwell then
    -- the X or P of a dwell (G4) is a time
    if cycleCode.isSome || home.isSome then fail n "G4 with a motion on the same line"
    return (st, out)
  if cancel then st := { st with cycle := none }
  let moves := tx.isSome || ty.isSome || tz.isSome
  -- what a motion needs
  let needs : Except String (P3 × Bool) := do
    unless st.metric do fail n "a motion before G21: the unit is not known"
    let some off := st.off | fail n "no work offset is active (G54 to G59)"
    if g53 && !st.absolute then fail n "G53 is read with absolute coordinates (G90) only"
    pure (if g53 then ⟨0, 0, 0⟩ else off, st.absolute)
  let cutting : Except String (Int × Nat) := do
    let feed ← match st.feed with
      | some f => pure f
      | none => fail n "a cutting move before any feed (F)"
    let rpm ← if st.spinning then match st.rpm with
      | some r => pure r
      | none => fail n "the spindle turns (M3 or M4) without a speed (S)"
      else pure 0
    pure (feed, rpm)
  let rpmOf : Except String Nat := do
    if st.spinning then match st.rpm with
      | some r => pure r
      | none => fail n "the spindle turns (M3 or M4) without a speed (S)"
    else pure 0
  let target (off : P3) (abs : Bool) : P3 :=
    let p := st.pos
    if abs then ⟨tx.elim p.x (· + off.x), ty.elim p.y (· + off.y), tz.elim p.z (· + off.z)⟩
    else ⟨p.x + tx.getD 0, p.y + ty.getD 0, p.z + tz.getD 0⟩
  -- G10 L2 P.. X.. Y.. Z..: the work offset number P (1 to 6: G54 to G59) is set
  if g10 then
    if motion || home.isSome || g92 then fail n "G10 with a motion on the same line"
    unless lw == some 2000 do fail n "G10 is read as G10 L2 (the work offsets) only"
    let some p := pv | fail n "G10 L2 needs P, the number of the offset (1 to 6)"
    unless p % 1000 == 0 && 1 ≤ p / 1000 && p / 1000 ≤ 6 do
      fail n "G10 L2: P is 1 to 6 (G54 to G59)"
    unless moves do fail n "G10 L2 needs the coordinates of the offset (X Y Z)"
    unless st.metric do fail n "G10 before G21: the unit is not known"
    if st.shifted then fail n "G10 after G92: controllers differ on whether the shift of G92 stays"
    let num := (54 + (p / 1000).toNat - 1)
    let some o := st.table.lookup num | fail n s!"G10 L2 P{p / 1000}: the certificate gives no \
      offset G{num} to change"
    let o2 : P3 := if st.absolute then
        ⟨tx.getD o.x, ty.getD o.y, tz.getD o.z⟩
      else ⟨o.x + tx.getD 0, o.y + ty.getD 0, o.z + tz.getD 0⟩
    st := { st with table := (num, o2) :: st.table.filter (·.1 != num) }
    if st.offNum == some num then st := { st with off := some o2 }
    return (st, out)
  -- G92: the tool is where the given coordinates say, whatever the offset was
  if g92 then
    if motion || home.isSome then fail n "G92 with a motion on the same line"
    unless moves do fail n "G92 needs the coordinates that the tool has now (for example G92 X0 Y0)"
    unless st.metric do fail n "G92 before G21: the unit is not known"
    if g53 then fail n "G92 with G53"
    let o := st.off.getD ⟨0, 0, 0⟩
    st := { st with off := some ⟨tx.elim o.x (st.pos.x - ·), ty.elim o.y (st.pos.y - ·),
      tz.elim o.z (st.pos.z - ·)⟩, shifted := true, cycle := none }
    return (st, out)
  -- a return to the machine's home (G28, G30): through the point given, then to the home
  if let some g := home then
    unless moves do fail n s!"G{g} needs the axes that return home (for example G91 G28 Z0)"
    let some h := if g == 28 then cfg.home else cfg.home2
      | fail n s!"G{g}: the certificate gives no home position"
    let (off, abs) ← needs
    let mid := target off abs
    let fin : P3 := ⟨if tx.isSome then h.x else mid.x, if ty.isSome then h.y else mid.y,
      if tz.isSome then h.z else mid.z⟩
    let rpm ← rpmOf
    let r := legs n st 0 rpm st.pos [(true, false, mid), (true, false, fin)]
    st := { st with pos := r.1, cycle := none }
    return (st, out ++ r.2)
  -- a canned cycle
  if let some g := cycleCode then
    if st.plane != 0 then fail n s!"G{g}: canned cycles are read in the plane G17 only"
    unless st.absolute do fail n "canned cycles are read with absolute coordinates (G90) only"
    st := { st with cycle := some ⟨g, (st.cycle.bind (·.z)), (st.cycle.bind (·.r)),
      (st.cycle.bind (·.q)), (st.cycle.map (·.init)).getD st.pos.z⟩ }
  if let some c := st.cycle then
    let (off, _) ← needs
    let z := (tz.map (· + off.z)).orElse fun _ => c.z
    let r := (rw.map (· + off.z)).orElse fun _ => c.r
    let c := { c with z, r, q := qw.orElse fun _ => c.q }
    st := { st with cycle := some c }
    if tx.isSome || ty.isSome then
      let some zz := c.z | fail n "a canned cycle without a depth (Z)"
      let some rr := c.r | fail n "a canned cycle without a plane of return (R)"
      if c.code == 87 then
        unless rr < zz do fail n "G87: the plane R (where the tool goes down) must be below Z"
      else
        unless zz < rr do fail n "the depth Z of a canned cycle must be below its plane R"
      let mut clr := 0
      if c.code == 83 || c.code == 73 then
        match c.q with
        | some q => unless 0 < q do fail n s!"G{c.code}: Q must be positive"
        | none => fail n s!"G{c.code} needs the depth of a peck (Q)"
        match cfg.peck with
        | some k => clr := k
        | none => fail n s!"G{c.code}: the certificate gives no peck clearance (a parameter of \
            the controller)"
      let (feed, rpm) ← cutting
      let hx := tx.map (· + off.x) |>.getD st.pos.x
      let hy := ty.map (· + off.y) |>.getD st.pos.y
      if c.code == 76 || c.code == 87 then
        -- boring with a shift of the tool by `Q` in a direction that the controller chooses:
        -- while it is shifted, the tip may be anywhere in the square of side 2 Q round the axis
        let some q := c.q | fail n s!"G{c.code} needs the shift of the tool (Q)"
        unless 0 < q do fail n s!"G{c.code}: Q must be positive"
        let shifted (a b : P3) (lo hi : Int) : Move :=
          ⟨n, false, a, b, feed, st.spinning, rpm, st.tool, false, none, st.moveGrow,
            [(⟨hx - q, hy - q, lo⟩, ⟨hx + q, hy + q, hi⟩)]⟩
        if c.code == 76 then
          -- down at the feed, then shifted and out
          let back := if st.retractR then rr else max c.init rr
          let r := legs n st feed rpm st.pos (holeWaypoints st c zz rr hx hy clr).dropLast
          st := { st with pos := ⟨hx, hy, back⟩ }
          return (st, (out ++ r.2).push (shifted r.1 ⟨hx, hy, back⟩ zz back))
        else
          -- shifted down to R, back to the axis, up at the feed to Z, shifted and out
          let top := max st.pos.z zz
          let up := if st.pos.z < top then [(true, false, (⟨st.pos.x, st.pos.y, top⟩ : P3))] else []
          let r1 := legs n st feed rpm st.pos (up ++ [(true, false, ⟨hx, hy, top⟩)])
          let down := shifted ⟨hx, hy, top⟩ ⟨hx, hy, rr⟩ rr top
          let r2 := legs n st feed rpm ⟨hx, hy, rr⟩ [(false, false, ⟨hx, hy, zz⟩)]
          let out2 := ((out ++ r1.2).push down) ++ r2.2
          st := { st with pos := ⟨hx, hy, top⟩ }
          return (st, out2.push (shifted ⟨hx, hy, zz⟩ ⟨hx, hy, top⟩ zz top))
      let r := legs n st feed rpm st.pos (holeWaypoints st c zz rr hx hy clr)
      st := { st with pos := r.1 }
      return (st, out ++ r.2)
    return (st, out)
  let arcMode := st.mode == some .cw || st.mode == some .ccw
  if !arcMode && (rw.isSome || qw.isSome) then fail n "R and Q are read only in a canned cycle"
  if !arcMode && (iw.isSome || jw.isSome || kw.isSome) then
    fail n "I, J and K are read only with G2 or G3"
  if pw then fail n "P is read only with G4 or in a canned cycle"
  if moves || (arcMode && (iw.isSome || jw.isSome || kw.isSome || rw.isSome)) then
    let some mo := st.mode | fail n "a motion without G0, G1, G2 or G3"
    let (off, abs) ← needs
    let tgt := target off abs
    match mo with
    | .rapid | .line =>
      let rapid := mo == .rapid
      let (feed, rpm) ← if rapid then do pure (0, ← rpmOf) else cutting
      let mv : Move := ⟨n, rapid, st.pos, tgt, feed, st.spinning, rpm, st.tool, false, none,
        st.moveGrow, []⟩
      st := { st with pos := tgt }
      if mv.a != mv.b then return (st, out.push mv)
    | .cw | .ccw =>
      let some tol := if rw.isSome then some 0 else cfg.arcTol
        | fail n "G2 and G3: the certificate gives no radius tolerance (a parameter of the \
            controller)"
      -- the plane of the arc: its two axes (the first, the second) and the third, which a helix
      -- moves along; the offsets of the centre are those of the two axes
      let proj (p : P3) : Int × Int × Int :=
        match st.plane with
        | 0 => (p.x, p.y, p.z)
        | 1 => (p.z, p.x, p.y)
        | _ => (p.y, p.z, p.x)
      let (au, av, _) := proj st.pos
      let (bu, bv, _) := proj tgt
      let (ou, ov) : Option Int × Option Int :=
        match st.plane with
        | 0 => (iw, jw)
        | 1 => (kw, iw)
        | _ => (jw, kw)
      let bad := match st.plane with
        | 0 => if kw.isSome then some "K" else none
        | 1 => if jw.isSome then some "J" else none
        | _ => if iw.isSome then some "I" else none
      if let some w := bad then
        fail n s!"{w} in this plane of the arc (G17: I J, G18: I K, G19: J K)"
      -- the centre, and how much wider than the radii of its ends the arc is taken
      let mut cu : Int := 0
      let mut cv : Int := 0
      let mut pad : Int := 0
      if let some rr := rw then
        -- the radius form: the centre is on the bisector of the chord, rounded to a micrometre
        if ou.isSome || ov.isSome then fail n "an arc with both R and an offset of the centre"
        if rr == 0 then fail n "an arc of radius 0"
        let du := bu - au
        let dv := bv - av
        let dd := du * du + dv * dv
        if dd == 0 then fail n "an arc with R needs a different end (a whole circle needs the \
          centre)"
        if 4 * rr * rr < dd then fail n "the radius R is less than half the chord"
        let s : Int := isqrtDown ((4 * rr * rr - dd) * dd).toNat
        -- a positive radius is the shorter arc: its centre is on the left of a counter-clockwise
        -- chord and on the right of a clockwise one; a negative radius is the longer arc
        let side : Int := if (mo == .ccw) == (0 < rr) then 1 else -1
        cu := ((au + bu) * dd - side * s * dv + dd) / (2 * dd)
        cv := ((av + bv) * dd + side * s * du + dd) / (2 * dd)
        pad := rFormPad
      else
        if ou.isNone && ov.isNone then fail n "an arc without the centre (I J, I K or J K)"
        if st.centreAbs then
          -- G90.1: the centre is given in the coordinates of the program
          let some i := ou | fail n "G90.1: the centre needs both of its coordinates"
          let some j := ov | fail n "G90.1: the centre needs both of its coordinates"
          let (offU, offV) : Int × Int := match st.plane with
            | 0 => (off.x, off.y)
            | 1 => (off.z, off.x)
            | _ => (off.y, off.z)
          cu := i + offU
          cv := j + offV
        else
          cu := au + ou.getD 0
          cv := av + ov.getD 0
      let ra := (au - cu) * (au - cu) + (av - cv) * (av - cv)
      let rb := (bu - cu) * (bu - cu) + (bv - cv) * (bv - cv)
      if ra == 0 then fail n "an arc of radius 0"
      let rlo : Int := isqrtDown (min ra rb).toNat
      let rhi : Int := isqrtUp (max ra rb).toNat
      if rw.isNone && tol + 1 < rhi - rlo then
        fail n s!"the end of the arc is not on the circle of its start: the two radii differ by \
          about {rhi - rlo} micrometres, more than the tolerance"
      let (feed, rpm) ← cutting
      if st.plane == 0 then
        let mv : Move := ⟨n, false, st.pos, tgt, feed, st.spinning, rpm, st.tool, false,
          some ⟨⟨cu, cv⟩, mo == .ccw, pad⟩, st.moveGrow, []⟩
        st := { st with pos := tgt }
        return (st, out.push mv)
      -- an arc in a plane that holds `z`: boxes round the pieces of the arc
      let wlo := if st.plane == 1 then min st.pos.y tgt.y else min st.pos.x tgt.x
      let whi := if st.plane == 1 then max st.pos.y tgt.y else max st.pos.x tgt.x
      let boxes := (arcBoxesUV cu cv au av bu bv (mo == .ccw) (rhi + pad + 1)
        (rhi - rlo + pad + 1)).map fun (u0, u1, v0, v1) =>
          if st.plane == 1 then ((⟨v0, wlo, u0⟩ : P3), (⟨v1, whi, u1⟩ : P3))
          else ((⟨wlo, u0, v0⟩ : P3), (⟨whi, u1, v1⟩ : P3))
      let mv : Move := ⟨n, false, st.pos, tgt, feed, st.spinning, rpm, st.tool, false, none,
        st.moveGrow, boxes⟩
      st := { st with pos := tgt }
      return (st, out.push mv)
  return (st, out)

/-- How deep subprograms may call subprograms: a parameter of the reader, as controllers have
one too. -/
def subDepth : Nat := 8

/-- How many lines a program may run, subprograms included, before the reader gives up (a loop
that never ends is refused rather than run). -/
def maxRunLines : Nat := 2000000

/-- The state of a run: where the program is, its moves, and how many lines were run. -/
structure Run where
  /-- What is on. -/
  st : St
  /-- The moves so far. -/
  out : Array Move
  /-- The lines run so far. -/
  count : Nat
  /-- The parameters that the program set (`#1 = 5`). -/
  vars : List (Nat × Frac) := []

/-- A subprogram: its number, and its lines with their numbers in the file. -/
abbrev Sub := Nat × Array (Nat × String)

/-- The words of a line, with the number of the line in the error. -/
def lineWords (n : Nat) (raw : String) : Except String (List (Char × String)) :=
  (words raw.toList []).mapError fun e => s!"line {n}: {e}"

/-- The number `s` of a word `P` or `L`, a whole number. -/
def wholeWord (n : Nat) (c : Char) (s : String) : Except String Nat := do
  let some v := milli s | fail n s!"{c}{s} is not a number with at most 3 decimals"
  let some w := whole? v | fail n s!"{c}{s} must be a whole number"
  pure w

/-- Whether the line has the word `M` with the number `k`. -/
def hasM (ws : List (Char × String)) (k : Nat) : Bool :=
  ws.any fun (c, s) => c == 'M' && (milli s == some (k * 1000 : Int))

/-- The parameters of the controller at this moment, as values in the unit of the program. -/
def sysVars (st : St) : List (Nat × Frac) :=
  let d : Nat := if st.inch then 25400 else 1000
  let mm (v : Int) : Frac := Frac.norm v d
  let off : P3 := st.off.getD ⟨0, 0, 0⟩
  [(5001, mm (st.pos.x - off.x)), (5002, mm (st.pos.y - off.y)), (5003, mm (st.pos.z - off.z)),
   (5021, mm st.pos.x), (5022, mm st.pos.y), (5023, mm st.pos.z),
   (5201, (0, 1)), (5202, (0, 1)), (5203, (0, 1))] ++
  st.table.flatMap fun (g, o) =>
    [(5221 + 20 * (g - 54), mm o.x), (5222 + 20 * (g - 54), mm o.y), (5223 + 20 * (g - 54), mm o.z)]

/-- The line `raw` with a text error given its number. -/
def atLine {α : Type} (n : Nat) (x : Except String α) : Except String α :=
  x.mapError fun e => s!"line {n}: {e}"

/-- A line that is a statement of control: its keyword (`IF`, `WHILE`, `GOTO`, `END`, in capitals)
and the rest of the line, after an optional line number `N`. -/
def ctlHead (raw : String) : Option (String × List Char) :=
  let cs := raw.toList.dropWhile (· == ' ')
  let cs := match cs with
    | c :: r => if (c == 'N' || c == 'n') && r.head?.any Char.isDigit then
        (r.dropWhile Char.isDigit).dropWhile (· == ' ') else cs
    | [] => cs
  let (al, rest) := cs.span Char.isAlpha
  let kw := (String.ofList al).toUpper
  if kw == "IF" || kw == "WHILE" || kw == "GOTO" || kw == "END" then some (kw, rest) else none

/-- Whether a line sets a parameter (`#1 = ..`) or is a statement of control: such a line is not
split into words before its values are known. -/
def startsControl (raw : String) : Bool :=
  let cs := raw.toList.dropWhile (· == ' ')
  let cs := match cs with
    | c :: r => if (c == 'N' || c == 'n') && r.head?.any Char.isDigit then
        (r.dropWhile Char.isDigit).dropWhile (· == ' ') else cs
    | [] => cs
  cs.head? == some '#' || (ctlHead raw).isSome

/-- The number `N` of a line (`N10 G0 X1`), if it has one. -/
def labelOf (raw : String) : Option Nat :=
  match raw.toList.dropWhile (· == ' ') with
  | c :: r => if (c == 'N' || c == 'n') && r.head?.any Char.isDigit then
      (String.ofList (r.takeWhile Char.isDigit)).toNat? else none
  | [] => none

mutual
/-- A condition `[a EQ b]` (or `NE`, `GT`, `LT`, `GE`, `LE`), exact, and the rest of the line.
Conditions in brackets may be joined: `[[#1 GT 0] AND [#2 LT 5]]` (`AND`, `OR`, `XOR`). -/
partial def condition (vars : List (Nat × Frac)) (cs : List Char) :
    Except String (Bool × List Char) := do
  match cs.dropWhile (· == ' ') with
  | '[' :: r =>
    if (r.dropWhile (· == ' ')).head? == some '[' then
      let (b, r1) ← condition vars r
      condMore vars b r1 100
    else
    let (a, r1) ← expr vars r
    let (op, r2) := (r1.dropWhile (· == ' ')).span Char.isAlpha
    let (b, r3) ← expr vars r2
    match r3.dropWhile (· == ' ') with
    | ']' :: r4 =>
      let l : Int := a.1 * (b.2 : Int)
      let h : Int := b.1 * (a.2 : Int)
      let res ← match (String.ofList op).toUpper with
        | "EQ" => pure (l == h)
        | "NE" => pure (l != h)
        | "GT" => pure (h < l)
        | "LT" => pure (l < h)
        | "GE" => pure (h ≤ l)
        | "LE" => pure (l ≤ h)
        | _ => throw "a condition is [a EQ b], with NE, GT, LT, GE or LE"
      pure (res, r4)
    | _ => throw "a condition [a EQ b] is not closed by ]"
  | _ => throw "a condition is written in brackets, [#1 LT 5]"

/-- Conditions joined by `AND`, `OR`, `XOR`, after the first one, up to the closing `]`. -/
partial def condMore (vars : List (Nat × Frac)) (b : Bool) (r1 : List Char) (fuel : Nat) :
    Except String (Bool × List Char) :=
  match fuel with
  | 0 => throw "a condition is too long"
  | fuel + 1 =>
  match r1.dropWhile (· == ' ') with
  | ']' :: r4 => pure (b, r4)
  | rest =>
    let (op, r2) := rest.span Char.isAlpha
    if op.isEmpty then throw "a condition [[a EQ b] AND [c EQ d]] is not closed by ]" else
    match (String.ofList op).toUpper with
    | "AND" | "OR" | "XOR" => do
      let (b2, r3) ← condition vars r2
      let o := (String.ofList op).toUpper
      condMore vars (if o == "AND" then b && b2 else if o == "OR" then b || b2 else b != b2) r3 fuel
    | _ => throw "conditions are joined by AND, OR or XOR"
end

/-- The digits that follow the first `key` (in capitals) of a text, as a number. -/
def numberAfter (key : String) (text : String) : Option Nat :=
  let digits (s : String) : Option Nat :=
    (String.ofList ((s.toList.dropWhile (· == ' ')).takeWhile Char.isDigit)).toNat?
  if key.isEmpty then digits text
  else match text.toUpper.splitOn key with
  | _ :: rest :: _ => digits rest
  | _ => none

/-- Run the lines of a program or subprogram, in order. A call `M98 P.. L..` runs the subprogram
(`L` times, once if there is no `L`); `M99` is not part of a body. -/
partial def runLines (cfg : Cfg) (subs : List Sub) (depth : Nat) (lines : Array (Nat × String))
    (r : Run) : Except String Run := do
  let mut r := r
  let mut pc := 0
  while pc < lines.size do
    let (n, raw) := lines[pc]!
    pc := pc + 1
    if r.st.ended then break
    if raw.startsWith "%" then continue
    r := { r with count := r.count + 1 }
    if maxRunLines < r.count then fail n "the program runs more lines than the reader allows \
      (a subprogram that calls itself, or a loop that is too long)"
    let vars := if raw.contains '#' then r.vars ++ sysVars r.st else r.vars
    match assignment? vars raw with
    | .error e => fail n e
    | .ok (some (k, v)) =>
      r := { r with vars := (k, v) :: r.vars.filter (·.1 != k) }
      continue
    | .ok none => pure ()
    if let some (kw, rest) := ctlHead raw then
      let goto (cs : List Char) : Except String Nat := do
        let (v, r') ← atLine n (primary vars cs)
        unless r'.all (· == ' ') && v.2 == 1 && 0 ≤ v.1 do
          fail n "GOTO needs the number N of a line"
        let k := v.1.toNat
        match lines.findIdx? (fun l => labelOf l.2 == some k) with
        | some i => pure i
        | none => fail n s!"GOTO {k}: no line N{k} in this program or subprogram"
      match kw with
      | "GOTO" => pc ← goto rest
      | "IF" =>
        let (b, r1) ← atLine n (condition vars rest)
        let r1 := r1.dropWhile (· == ' ')
        let (w, r2) := r1.span Char.isAlpha
        match (String.ofList w).toUpper with
        | "GOTO" => if b then pc ← goto r2
        | "THEN" =>
          if b then
            match ← atLine n (assignment? vars (String.ofList r2)) with
            | some (k, v) => r := { r with vars := (k, v) :: r.vars.filter (·.1 != k) }
            | none => fail n "IF [..] THEN is followed by a parameter set, #1 = ..."
        | _ => fail n "IF [..] is followed by GOTO n or THEN #1 = ..."
      | "WHILE" =>
        let (b, r1) ← atLine n (condition vars rest)
        let some m := numberAfter "DO" (String.ofList r1) |
          fail n "WHILE [..] is followed by DO1 (DO2, DO3)"
        unless b do
          let isEnd (l : Nat × String) : Bool := match ctlHead l.2 with
            | some ("END", e) => numberAfter "" (String.ofList e) == some m
            | _ => false
          match lines.findIdx? (fun l => isEnd l) with
          | some i => pc := i + 1
          | none => fail n s!"WHILE .. DO{m} has no END{m}"
      | _ =>
        let some m := (String.ofList ((rest.dropWhile (· == ' ')).takeWhile Char.isDigit)).toNat?
          | fail n "END needs the number of its loop, END1"
        let isWhile (l : Nat × String) : Bool := match ctlHead l.2 with
          | some ("WHILE", w) => numberAfter "DO" (String.ofList w) == some m
          | _ => false
        match (List.range (pc - 1)).reverse.find? (fun i => isWhile lines[i]!) with
        | some i => pc := i
        | none => fail n s!"END{m} without its WHILE .. DO{m}"
      continue
    let raw ← match substVars vars raw.toList [] with
      | .ok cs => pure (String.ofList cs)
      | .error e => fail n e
    let ws ← lineWords n raw
    if ws.isEmpty then continue
    if hasM ws 99 then fail n "M99 outside the end of a subprogram"
    if ws.any (fun (c, s) => c == 'G' && milli s == some 65000) then
      if ws.any (fun (c, s) => c == 'M' || (c == 'G' && milli s != some 65000)) then
        fail n "G65 with another G or M code on the same line"
      let some (_, ps) := ws.find? (·.1 == 'P')
        | fail n "G65 without P (the number of the macro)"
      let p ← wholeWord n 'P' ps
      let times ← match ws.find? (·.1 == 'L') with
        | some (_, ls) => wholeWord n 'L' ls
        | none => pure 1
      let some sp := subs.lookup p
        | fail n s!"G65 P{p}: no macro with this number after the end of the program"
      if depth + 1 > subDepth then fail n "macros and subprograms call each other too deep"
      let mut args : List (Nat × Frac) := []
      for (c, s) in ws do
        if c == 'G' || c == 'P' || c == 'L' || c == 'N' then continue
        let some k := macroArg c |
          fail n s!"G65 with the word {c}{s}: the letters of the arguments \
          are A B C D E F H I J K M Q R S T U V W X Y Z"
        let some m := milli s | fail n s!"G65: {c}{s} is not a number with at most 3 decimals"
        if args.any (·.1 == k) then fail n s!"G65: the letter {c} is given twice"
        args := (k, Frac.norm m 1000) :: args
      -- the variables #1 to #33 are the local ones of a macro: a call gets its own
      let saved := r.vars.filter (·.1 ≤ 33)
      r := { r with vars := args ++ r.vars.filter (33 < ·.1) }
      for _ in [0:times] do
        r ← runLines cfg subs (depth + 1) sp r
      r := { r with vars := r.vars.filter (33 < ·.1) ++ saved }
      continue
    if hasM ws 98 then
      for (c, s) in ws do
        unless c == 'M' || c == 'P' || c == 'L' || c == 'N' do
          fail n s!"M98 with the word {c}{s}: a call has only P (the number) and L (how many times)"
      if ws.any (fun (c, s) => c == 'M' && milli s != some 98000) then
        fail n "M98 with another M code on the same line"
      let some (_, ps) := ws.find? (·.1 == 'P')
        | fail n "M98 without P (the number of the subprogram)"
      let p ← wholeWord n 'P' ps
      let times ← match ws.find? (·.1 == 'L') with
        | some (_, ls) => wholeWord n 'L' ls
        | none => pure 1
      let some sp := subs.lookup p
        | fail n s!"M98 P{p}: no subprogram with this number after the end of the program"
      if depth + 1 > subDepth then fail n "subprograms call each other too deep"
      for _ in [0:times] do
        r ← runLines cfg subs (depth + 1) sp r
      continue
    let s ← step cfg n ws r.st r.out
    r := { r with st := s.1, out := s.2 }
  return r

/-- The program split into its main part (up to the first `M2` or `M30`, included) and its
subprograms (each starts with `O` and a number, and ends at `M99`, which is not part of it). -/
def splitProgram (text : String) : Except String (Array (Nat × String) × List Sub) := do
  let mut main : Array (Nat × String) := #[]
  let mut subs : List Sub := []
  let mut inMain := true
  let mut cur : Option (Nat × Array (Nat × String)) := none
  let mut n := 0
  for raw in text.splitOn "\n" do
    n := n + 1
    if raw.startsWith "%" then continue
    if inMain then
      main := main.push (n, raw)
      if startsControl raw then continue
      let ws ← lineWords n (String.ofList (blankExprs raw.toList 0 []))
      if hasM ws 2 || hasM ws 30 then inMain := false
      continue
    if startsControl raw then
      match cur with
      | some (p, body) => cur := some (p, body.push (n, raw))
      | none => pure ()
      continue
    let ws ← match lineWords n (String.ofList (blankExprs raw.toList 0 [])) with
      | .ok ws => pure ws
      | .error e => if cur.isSome then throw e else continue
    if ws.isEmpty then continue
    if hasM ws 99 then
      if ws.any (fun (c, s) => !(c == 'M' || c == 'N') || (c == 'M' && milli s != some 99000)) then
        fail n "M99 with other words on its line"
      let some (p, body) := cur | fail n "M99 outside a subprogram"
      subs := (p, body) :: subs
      cur := none
      continue
    if let some (c, s) := ws.head? then
      if c == 'O' then
        if cur.isSome then fail n "a subprogram starts before the last one ended with M99"
        let p ← wholeWord n 'O' s
        if ws.length != 1 then fail n "a subprogram number O stands alone on its line"
        if (subs.lookup p).isSome then fail n s!"the subprogram O{p} is defined twice"
        cur := some (p, #[])
        continue
    match cur with
    | some (p, body) => cur := some (p, body.push (n, raw))
    | none => continue
  if let some (_, _) := cur then fail n "a subprogram without its M99"
  return (main, subs)

/-- The moves that a program orders, or the first line that is not in the subset. -/
def parse (cfg : Cfg) (text : String) : Except String (Array Move) := do
  let st : St :=
    { pos := cfg.start
      off := cfg.offsets.lookup 54
      table := cfg.offsets
      offNum := some 54
      absolute := true
      mode := none
      feed := none
      rpm := none
      spinning := false
      tool := 0
      pending := none
      metric := false
      ended := false }
  let (main, subs) ← splitProgram text
  let r ← runLines cfg subs 0 main ⟨st, #[], 0, []⟩
  return r.out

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

/-- How the machine moves in a rapid move (`G0`). This is a property of the controller, which the
certificate states. -/
inductive RapidMode where
  /-- Not known: the tool may follow any path in the box of the two ends. -/
  | box
  /-- A straight line. -/
  | straight
  /-- One axis after the other, in this order (0 is `x`, 1 is `y`, 2 is `z`): three straight
  pieces along the axes. The three numbers are 0, 1 and 2 in some order. -/
  | order (first second third : Nat)
  deriving Inhabited, DecidableEq, Repr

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
  /-- How it moves in a rapid move. -/
  rapid : RapidMode := .box
  deriving Inhabited

/-- The machine whose travel is smaller by `g` on each side in the plane: where the tool axis may
be programmed when cutter compensation may move it by `g` (a negative `g` counts as 0). -/
def Machine.shrink (M : Machine) (g : Int) : Machine :=
  { M with lo := { M.lo with x := M.lo.x + max 0 g, y := M.lo.y + max 0 g },
           hi := { M.hi with x := M.hi.x - max 0 g, y := M.hi.y - max 0 g } }

/-- The cylinder, wider by `g` all around (a negative `g` counts as 0). -/
def Cyl.grown (c : Cyl) (g : Int) : Cyl := { c with r := c.r + max 0 g }

/-- The cylinder lowered by `g` (a negative `g` counts as 0): its bottom is `g` lower. -/
def Cyl.lowered (c : Cyl) (g : Int) : Cyl := { c with lo := c.lo - max 0 g }

/-- The point is in the travel of the machine. -/
def P3.inside (p : P3) (M : Machine) : Bool :=
  M.lo.x ≤ p.x && p.x ≤ M.hi.x && M.lo.y ≤ p.y && p.y ≤ M.hi.y && M.lo.z ≤ p.z && p.z ≤ M.hi.z

/-- The point `p` with the coordinate of the axis `k` (0, 1 or 2) taken from `b`. -/
def P3.setAxis (p b : P3) : Nat → P3
  | 0 => { p with x := b.x }
  | 1 => { p with y := b.y }
  | _ => { p with z := b.z }

/-- A move from `a` to `b` goes straight up. -/
def P3.risesTo (a b : P3) : Bool := a.x == b.x && a.y == b.y && a.z ≤ b.z

/-- The cones that cover the sweep of the arc of a move, as pairs of directions from its centre:
counter-clockwise from the start to the end, or from the end to the start for a clockwise arc. -/
def Move.arcCones (m : Move) (arc : Arc) : List (Pt × Pt) :=
  let a : Pt := ⟨m.a.x - arc.c.x, m.a.y - arc.c.y⟩
  let b : Pt := ⟨m.b.x - arc.c.x, m.b.y - arc.c.y⟩
  if arc.ccw then sectorChain a b else sectorChain b a

/-- The smaller radius of an arc: the whole number below the smaller of the distances of its ends
from its centre. -/
def Move.arcRlo (m : Move) (arc : Arc) : Int :=
  let ra := (m.a.x - arc.c.x) * (m.a.x - arc.c.x) + (m.a.y - arc.c.y) * (m.a.y - arc.c.y)
  let rb := (m.b.x - arc.c.x) * (m.b.x - arc.c.x) + (m.b.y - arc.c.y) * (m.b.y - arc.c.y)
  max 0 ((isqrtDown (min ra rb).toNat : Int) - arc.pad)

/-- The larger radius of an arc: the whole number above the larger of the distances of its ends
from its centre. -/
def Move.arcRhi (m : Move) (arc : Arc) : Int :=
  let ra := (m.a.x - arc.c.x) * (m.a.x - arc.c.x) + (m.a.y - arc.c.y) * (m.a.y - arc.c.y)
  let rb := (m.b.x - arc.c.x) * (m.b.x - arc.c.x) + (m.b.y - arc.c.y) * (m.b.y - arc.c.y)
  (isqrtUp (max ra rb).toNat : Int) + arc.pad

/-- How many times a piece of an arc may be cut in two, where the test fails. -/
def arcCuts : Nat := 7

/-- The straight pieces of the path of a move, or `none` when the path is only known to lie in the
box of the two ends (a rapid move of a machine of unknown behaviour). An arc has none: it has
its own pieces (`Move.arcCones`). -/
def Move.legs (mode : RapidMode) (m : Move) : Option (List (P3 × P3)) :=
  if m.arc.isSome || !m.box.isEmpty then some [] else
  if !m.rapid then some [(m.a, m.b)] else
  match mode with
  | .box => none
  | .straight => some [(m.a, m.b)]
  | .order i j k =>
    let p1 := m.a.setAxis m.b i
    let p2 := p1.setAxis m.b j
    some [(m.a, p1), (p1, p2), (p2, p2.setAxis m.b k)]

/-- The box of a move in a plane that holds `z` (if it has one) is in the travel. -/
def Machine.boxInside (M : Machine) (m : Move) : Bool :=
  m.box.all fun b => b.1.inside M && b.2.inside M

/-- Every corner of the path is in the travel. -/
def Machine.legsInside (M : Machine) (m : Move) : Bool :=
  match m.legs M.rapid with
  | none => true
  | some ls => ls.all fun l => l.1.inside M && l.2.inside M

/-- The four points of the quad, times its denominator, are in the travel. -/
def Machine.quadInside (M : Machine) (q : Englib.Core.Clearance.Quad) : Bool :=
  M.lo.x * q.d ≤ min (min q.x0 q.x1) (min q.x2 q.x3) &&
  max (max q.x0 q.x1) (max q.x2 q.x3) ≤ M.hi.x * q.d &&
  M.lo.y * q.d ≤ min (min q.y0 q.y1) (min q.y2 q.y3) &&
  max (max q.y0 q.y1) (max q.y2 q.y3) ≤ M.hi.y * q.d

/-- The arc of a move, if it has one, stays in the travel: every piece of it, cut as needed, has
its quad in the travel. -/
def Machine.arcInside (M : Machine) (m : Move) : Bool :=
  match m.arc with
  | none => true
  | some arc => (m.arcCones arc).all fun uv =>
      coneAll M.quadInside arc.c (m.arcRlo arc) (m.arcRhi arc) arcCuts uv.1 uv.2

/-- The machine allows the move: both ends and every corner of its path in the travel (so the
whole move), and a cutting move with a feed and a spindle speed within the limits. -/
def Machine.allows (M : Machine) (m : Move) : Bool :=
  m.a.inside M && m.b.inside M && M.legsInside m && M.arcInside m && M.boxInside m &&
  (m.rapid || (decide (m.feed ≤ M.maxFeed) && m.spinning && decide (M.minRpm ≤ m.rpm))) &&
  decide (m.rpm ≤ M.maxRpm)

/-- The box of the two ends of a move, in the plane, as a quad (the heights are not used). -/
def Move.boxQuad (m : Move) : Englib.Core.Clearance.Quad :=
  ⟨1, min m.a.x m.b.x, min m.a.y m.b.y, max m.a.x m.b.x, min m.a.y m.b.y,
    max m.a.x m.b.x, max m.a.y m.b.y, min m.a.x m.b.x, max m.a.y m.b.y⟩

/-- The rectangle between two corners, in the plane, as a quad (the heights are not used). -/
def P3.rectQuad (lo hi : P3) : Englib.Core.Clearance.Quad :=
  ⟨1, lo.x, lo.y, hi.x, lo.y, hi.x, hi.y, lo.x, hi.y⟩

/-- The move goes straight up: a rapid move with the same place in the plane and no lower end.
The tool is already where it starts, so its cutting part only leaves the material that it cut. -/
def Move.rises (m : Move) : Bool := m.rapid && m.a.risesTo m.b

/-- The moment at which every obstacle of a milling program is there: the obstacles are born at 0,
before the first move (`Prism.born`), and the tree is looked at from moment 1. -/
def allBorn : Nat := 1

/-- One straight piece of a path, in a tree of prisms: the cylinder is at least `r` from every
prism, at the heights that it takes along the piece. The heights are taken together, for the whole
piece: exact for a vertical and for a horizontal piece, and a little strict for an oblique one. -/
def Cyl.legClear (c : Cyl) (T : Englib.Core.Clearance.Tree) (now : Nat) (a b : P3) : Bool :=
  T.clear ⟨a.x, a.y⟩ ⟨b.x, b.y⟩ c.r (min a.z b.z + c.lo) (max a.z b.z + c.hi) now

/-- The cylinder carried by the arc of a move, in a tree of prisms: every piece of the arc, cut as
needed, has its quad at least `r` from every prism, at the heights that the cylinder takes during
the move (the heights of the two ends, taken together). -/
def Move.arcClear (m : Move) (arc : Arc) (c : Cyl) (T : Englib.Core.Clearance.Tree) : Bool :=
  let z0 := min m.a.z m.b.z + c.lo
  let z1 := max m.a.z m.b.z + c.hi
  (m.arcCones arc).all fun uv =>
    coneAll (fun q => T.clearQ q c.r z0 z1 allBorn) arc.c (m.arcRlo arc) (m.arcRhi arc) arcCuts
      uv.1 uv.2

/-- The cylinder carried by the move, in a tree of prisms (`stock`: the tree is the stock, which the
cutting part may enter when the tool cuts, goes straight up, or goes down into the hole that it just
cut). Along the pieces of the path; a rapid move of unknown behaviour is the whole box. -/
def Move.clearTree (mode : RapidMode) (m : Move) (c : Cyl) (T : Englib.Core.Clearance.Tree)
    (stock : Bool) : Bool :=
  match m.box with
  | _ :: _ => (stock && c.cutting && !m.rapid) ||
      m.box.all fun b => T.clearQ (P3.rectQuad b.1 b.2) c.r (b.1.z + c.lo) (b.2.z + c.hi) allBorn
  | [] =>
  match m.arc with
  | some arc => (stock && c.cutting && !m.rapid) || m.arcClear arc c T
  | none =>
  match m.legs mode with
  | none =>
    (stock && c.cutting && (m.rises || m.inCut)) ||
      T.clearQ m.boxQuad c.r (min m.a.z m.b.z + c.lo) (max m.a.z m.b.z + c.hi) allBorn
  | some ls => ls.all fun l =>
    (stock && c.cutting && (!m.rapid || m.inCut || l.1.risesTo l.2)) || c.legClear T allBorn l.1 l.2

/-- The cylinder, carried by the move, stays clear of the scene. -/
def Cyl.clearOf (mode : RapidMode) (c : Cyl) (m : Move) (S : Scene) : Bool :=
  m.clearTree mode c S.solid false && m.clearTree mode c S.stock true

/-- The tool of a move is in the list, and none of its cylinders comes into the scene. -/
def moveClear (mode : RapidMode) (tools : List Tool) (S : Scene) (m : Move) : Bool :=
  match tools.find? (·.number == m.tool) with
  | none => false
  | some t => t.cyls.all fun c => (c.grown m.grow).clearOf mode m S

/-- No tool has a negative radius. -/
def toolsOk (tools : List Tool) : Bool := tools.all fun t => t.cyls.all fun c => 0 ≤ c.r

/-- Every move is allowed by the machine and clear of the scene. -/
def checkMoves (M : Machine) (tools : List Tool) (S : Scene) (moves : Array Move) : Bool :=
  moves.all fun m => (M.shrink m.grow).allows m && moveClear M.rapid tools S m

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
    let M := M.shrink m.grow
    unless m.a.inside M && m.b.inside M && M.legsInside m && M.arcInside m && M.boxInside m do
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
      for c0 in t.cyls do
        let c := c0.grown m.grow
        unless c.clearOf M.rapid m S do
          let hit := named.find? fun o => !c.clearOf M.rapid m o.scene
          let how := if m.rapid && M.rapid == .box then " (a rapid move is taken as the whole box \
            of its two ends: say how the machine moves, or move in steps)" else ""
          return some s!"line {m.line}: the {if c.cutting then "cutting part" else "holder"} \
            of tool {t.number} may touch \"{(hit.map (·.name)).getD "an obstacle"}\"{how}"
  return none

end Englib.Manufacturing.Cnc
