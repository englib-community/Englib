/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Cnc.Defs

/-!
# A 3D printing program: what its lines mean

The text of a program for a filament printer (FDM), read into a list of moves of the nozzle and a
list of changes of temperature. As for milling (`Englib.Manufacturing.Cnc.Defs`), this is the
**definition** of the part of G-code that Englib understands, and every code outside it is refused
with its line number.

## What is read (stage 1)

* Words: a letter and a number; comments `; ...` and `( ... )`; `N`; lines starting with `%`.
* Motion: `G0` and `G1` with `X Y Z`, the filament `E` and the feed `F`; `G90` and `G91` for the
  axes; `M82` (absolute `E`, the default) and `M83` (relative `E`); `G92 E` sets the filament
  counter; `G21` (millimetres) must come first; `G4`.
* Home: `G28` without axes, only before anything is extruded, to the machine's home.
* Temperatures: `M104` and `M109` (hotend), `M140` and `M190` (bed), with `S`; `M109` and `M190`
  wait. The fan `M106 S`, `M107`.
* No effect: `T0`, `M73 M84 M117 M201 M203 M204 M205 M900`; `M2` or `M30` end the program.

Refused: arcs (for now), `G29`, `G10 G11` (firmware retraction), `M220 M221` (they change the speed
and the flow), other tools, and everything else.

## What a number is

Lengths are whole numbers of micrometres (at most three decimals), the feed in micrometres per
minute, the filament length `E` in millionths of a millimetre (at most six decimals).

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Print

open Englib.Manufacturing.Cnc (P3 Cyl words milli scaled whole? fail)
open Englib.Core.Clearance (Pt Tri Prism Tree)

/-- One move of the nozzle. -/
structure PMove where
  /-- The line of the program, counted from 1. -/
  line : Nat
  /-- Where it starts, in the machine's coordinates. -/
  a : P3
  /-- Where it ends. -/
  b : P3
  /-- The feed, in micrometres per minute. -/
  feed : Int
  /-- The filament pushed (positive) or pulled back (negative), in millionths of a millimetre. -/
  dE : Int
  /-- The part of `dE` that leaves the nozzle: what is pushed beyond the filament that an earlier
  move pulled back (a move that only refills what was retracted pushes no plastic out). -/
  dNet : Int
  /-- The filament that is pulled back after this move, in millionths of a millimetre. -/
  ret : Int
  /-- The temperature of the nozzle that has been reached and waited for (`M109`); 0 if none. -/
  hot : Int
  deriving Inhabited, DecidableEq, Repr

/-- A change of a temperature target. -/
structure Heat where
  /-- The line of the program. -/
  line : Nat
  /-- The bed (`M140`, `M190`), or the nozzle (`M104`, `M109`). -/
  bed : Bool
  /-- The temperature asked, in degrees. -/
  value : Int
  deriving Inhabited, DecidableEq, Repr

/-- What the program is run on. -/
structure Cfg where
  /-- Where the nozzle is before the first line. -/
  start : P3
  /-- Where `G28` brings it. -/
  home : P3
  deriving Inhabited

/-- Where the program is, and what is on. -/
structure St where
  /-- The nozzle, in machine coordinates. -/
  pos : P3
  /-- Absolute (`G90`) or relative (`G91`) axes. -/
  absolute : Bool := true
  /-- Relative filament (`M83`). -/
  relE : Bool := false
  /-- The filament counter. -/
  e : Int := 0
  /-- The feed. -/
  feed : Option Int := none
  /-- Whether `G21` was given. -/
  metric : Bool := false
  /-- The temperature that the nozzle has reached and waited for. -/
  hot : Int := 0
  /-- The filament that is pulled back now. -/
  ret : Int := 0
  /-- Whether anything was extruded. -/
  extruded : Bool := false
  /-- Whether `M2` or `M30` was read. -/
  ended : Bool := false
  deriving Inhabited

/-- What one line does: the new state, the moves and the changes of temperature so far. -/
def step (cfg : Cfg) (n : Nat) (ws : List (Char × String)) (st : St) (out : Array PMove)
    (heats : Array Heat) : Except String (St × Array PMove × Array Heat) := do
  let mut st := st
  let mut heats := heats
  let mut tx : Option Int := none
  let mut ty : Option Int := none
  let mut tz : Option Int := none
  let mut ew : Option Int := none
  let mut sw : Option Int := none
  let mut motion := false
  let mut g92 := false
  let mut g28 := false
  let mut ms : List Nat := []
  for (c, s) in ws do
    match c with
    | 'N' | 'P' => pure ()
    | 'E' =>
      let some v := scaled 6 s | fail n s!"E{s} is not a number with at most 6 decimals"
      ew := some v
    | 'S' =>
      let some v := scaled 0 s | fail n s!"S{s} is not a whole number"
      sw := some v
    | _ =>
      let some v := milli s | fail n s!"{c}{s} is not a number with at most 3 decimals"
      match c with
      | 'X' => tx := some v
      | 'Y' => ty := some v
      | 'Z' => tz := some v
      | 'F' =>
        unless 0 < v do fail n "F: the feed must be positive"
        st := { st with feed := some v }
      | 'T' =>
        unless v == 0 do fail n "only the tool T0 is read"
      | 'M' =>
        let some m := whole? v | fail n s!"M{s} is not a whole number"
        ms := ms ++ [m]
      | 'G' =>
        let some g := whole? v | fail n s!"G{s} is not in the subset"
        match g with
        | 0 | 1 =>
          if motion then fail n "two motion codes on one line"
          motion := true
        | 4 => pure ()
        | 21 => st := { st with metric := true }
        | 28 => g28 := true
        | 90 => st := { st with absolute := true }
        | 91 => st := { st with absolute := false }
        | 92 => g92 := true
        | _ => fail n s!"G{g} is not in the subset (arcs, bed levelling and firmware retraction \
            are not read yet)"
      | _ => fail n s!"the word {c}{s} is not in the subset"
  -- temperatures and the like
  for m in ms do
    match m with
    | 82 => st := { st with relE := false }
    | 83 => st := { st with relE := true }
    | 104 | 109 | 140 | 190 =>
      let some v := sw | fail n s!"M{m} needs its temperature (S)"
      heats := heats.push ⟨n, m == 140 || m == 190, v⟩
      if m == 104 then st := { st with hot := min st.hot v }
      if m == 109 then st := { st with hot := v }
    | 106 | 107 | 73 | 84 | 117 | 201 | 203 | 204 | 205 | 900 => pure ()
    | 2 | 30 => st := { st with ended := true }
    | _ => fail n s!"M{m} is not in the subset (M220 and M221 change the speed and the flow)"
  if g92 then
    if tx.isSome || ty.isSome || tz.isSome then fail n "G92 is read for E only"
    let some v := ew | fail n "G92 without E"
    st := { st with e := v }
    return (st, out, heats)
  if g28 then
    if tx.isSome || ty.isSome || tz.isSome || ew.isSome then
      fail n "G28 is read without axes: it goes home on all of them"
    if st.extruded then fail n "G28 after something was extruded is not read"
    let mv : PMove := ⟨n, st.pos, cfg.home, 0, 0, 0, st.ret, st.hot⟩
    st := { st with pos := cfg.home }
    return (st, if mv.a != mv.b then out.push mv else out, heats)
  if motion then
    unless st.metric do fail n "a motion before G21: the unit is not known"
    let some feed := st.feed | fail n "a motion before any feed (F)"
    let p := st.pos
    let tgt : P3 := if st.absolute then ⟨tx.getD p.x, ty.getD p.y, tz.getD p.z⟩
      else ⟨p.x + tx.getD 0, p.y + ty.getD 0, p.z + tz.getD 0⟩
    let dE : Int := match ew with
      | none => 0
      | some v => if st.relE then v else v - st.e
    if let some v := ew then st := { st with e := if st.relE then st.e + v else v }
    let dNet := max 0 (dE - st.ret)
    let ret := if dE < 0 then st.ret - dE else max 0 (st.ret - dE)
    if 0 < dNet then st := { st with extruded := true }
    st := { st with pos := tgt, ret }
    if tgt != p || dE != 0 then
      return (st, out.push ⟨n, p, tgt, feed, dE, dNet, ret, st.hot⟩, heats)
  else if tx.isSome || ty.isSome || tz.isSome || ew.isSome then
    fail n "an axis word without G0 or G1"
  return (st, out, heats)

/-- The moves and the changes of temperature that a program orders, or the first line that is not
in the subset. -/
def parse (cfg : Cfg) (text : String) : Except String (Array PMove × Array Heat) := do
  let mut st : St := { pos := cfg.start }
  let mut out : Array PMove := #[]
  let mut heats : Array Heat := #[]
  let mut n := 0
  for raw in text.splitOn "\n" do
    n := n + 1
    if st.ended || raw.startsWith "%" then continue
    let ws ← (words raw.toList []).mapError fun e => s!"line {n}: {e}"
    if ws.isEmpty then continue
    let r ← step cfg n ws st out heats
    st := r.1
    out := r.2.1
    heats := r.2.2
  return (out, heats)

/-! ### The printer and what is checked about the moves -/

/-- What the printer can do and what its firmware allows. -/
structure PMachine where
  /-- The lowest corner of the build volume. -/
  lo : P3
  /-- The highest corner of the build volume. -/
  hi : P3
  /-- The largest feed, in micrometres per minute. -/
  maxFeed : Int
  /-- The largest value of `dE · feed / length` (the volumetric flow limit with the section of the
  filament, rounded down: `6·10⁷ · Q / A`). -/
  flowF : Int
  /-- The highest temperature of the nozzle that the program may ask, in degrees. -/
  maxHotend : Int
  /-- The highest temperature of the bed. -/
  maxBed : Int
  /-- The lowest temperature of the nozzle at which the firmware lets it extrude. -/
  minExtrude : Int
  /-- The longest filament that may be pulled back at any time, in millionths of a millimetre. -/
  maxRetract : Int
  deriving Inhabited

/-- The point is in the build volume. -/
def PMachine.inside (M : PMachine) (p : P3) : Bool :=
  M.lo.x ≤ p.x && p.x ≤ M.hi.x && M.lo.y ≤ p.y && p.y ≤ M.hi.y && M.lo.z ≤ p.z && p.z ≤ M.hi.z

/-- The square of the length of a move, in square micrometres. -/
def PMove.len2 (m : PMove) : Int :=
  (m.b.x - m.a.x) * (m.b.x - m.a.x) + (m.b.y - m.a.y) * (m.b.y - m.a.y) +
    (m.b.z - m.a.z) * (m.b.z - m.a.z)

/-- The flow of plastic out of the nozzle is within the limit, without any root: `dNet · feed ≤ F ·
length`, squared. A move without a length (the filament alone) goes at the feed of the filament.
What only refills the filament that was pulled back (`dNet = 0`) is not a flow. -/
def PMachine.flowOk (M : PMachine) (m : PMove) : Bool :=
  m.dNet ≤ 0 ||
    if m.len2 == 0 then m.feed * 1000 ≤ M.flowF
    else (m.dNet * m.feed) * (m.dNet * m.feed) ≤ M.flowF * M.flowF * m.len2

/-- The machine allows the move: both ends in the build volume, a feed (not negative) and a flow
within the limits, no move of the filament with the nozzle cold, and the filament pulled back
(`ret`) at most the limit. -/
def PMachine.allows (M : PMachine) (m : PMove) : Bool :=
  M.inside m.a && M.inside m.b && decide (0 ≤ m.feed ∧ m.feed ≤ M.maxFeed) && M.flowOk m &&
  (m.dE == 0 || decide (M.minExtrude ≤ m.hot)) && decide (m.ret ≤ M.maxRetract)

/-- Every change of temperature is within the limits. -/
def PMachine.heatOk (M : PMachine) (h : Heat) : Bool :=
  0 ≤ h.value && h.value ≤ (if h.bed then M.maxBed else M.maxHotend)

/-- Every move and every change of temperature is within the limits. -/
def checkPrint (M : PMachine) (moves : Array PMove) (heats : Array Heat) : Bool :=
  moves.all M.allows && heats.all M.heatOk

/-- What is wrong with the first move or change of temperature that fails, in words. -/
def diagnose (M : PMachine) (moves : Array PMove) (heats : Array Heat) : Option String :=
  Id.run do
    for h in heats do
      unless M.heatOk h do
        return some s!"line {h.line}: the {if h.bed then "bed" else "nozzle"} is asked {h.value} \
          degrees, above the limit {if h.bed then M.maxBed else M.maxHotend}"
    for m in moves do
      unless M.inside m.a && M.inside m.b do
        return some s!"line {m.line}: the nozzle leaves the build volume"
      unless 0 ≤ m.feed && m.feed ≤ M.maxFeed do
        return some s!"line {m.line}: the feed {m.feed / 1000} mm/min is above the limit"
      unless M.flowOk m do return some s!"line {m.line}: the flow is above the limit"
      unless m.dE == 0 || M.minExtrude ≤ m.hot do
        return some s!"line {m.line}: the filament moves before the nozzle has reached \
          {M.minExtrude} degrees (a wait, M109, is missing)"
      unless m.ret ≤ M.maxRetract do
        return some s!"line {m.line}: the filament is pulled back by more than the limit"
    return none

/-! ### The material that is printed, and the head against it -/

/-- What a bead of plastic is taken to be: a strip of this width and height. The extruded volume of
a move may not exceed the volume of the strip along its length (`Bead.fits`). -/
structure Bead where
  /-- The width of the bead, in micrometres. -/
  w : Int
  /-- The height of the bead (the layer height), in micrometres. -/
  h : Int
  /-- The section of the filament, in square micrometres, rounded up (with `π` at most 3.15). -/
  area : Int
  deriving Inhabited

/-- The printing head: the cylinders that hang around the nozzle (the tip, the heater block, the
fan duct, the gantry), their heights above the tip of the nozzle, and the distance by which a move
that does not extrude must stay above the plastic already printed (`lift`). -/
structure Head where
  /-- The cylinders of the head, around the axis of the nozzle; the radius and the heights above
  the tip. -/
  cyls : List Cyl
  /-- The lift of a move that does not extrude, in micrometres. -/
  lift : Int
  deriving Inhabited

/-- The move pushes plastic out, along a path with a length. -/
def PMove.extrudes (m : PMove) : Bool := 0 < m.dNet && m.len2 != 0

/-- The move goes sideways without pushing plastic out: it must keep above what is printed. -/
def PMove.lifts (m : PMove) : Bool := !m.extrudes && (m.a.x != m.b.x || m.a.y != m.b.y)

/-- The whole number above `n / d`, for `n ≥ 0` and `d > 0`. -/
def cdiv (n d : Int) : Int := (n + d - 1) / d

/-- The two triangles of the box of the bead of a move, born at the moment `k` (the index of the
move): the smallest box of the plane that holds the strip, widened by half its width all around, and
the heights from one bead below the lowest end to the highest end. This holds the bead (the strip
and its rounded ends) whatever the direction of the move, and so more than the bead itself. -/
def PMove.beadPrisms (bd : Bead) (k : Nat) (m : PMove) : List Prism :=
  if m.extrudes then
    let hw := (bd.w + 1) / 2
    let x0 := min m.a.x m.b.x - hw
    let x1 := max m.a.x m.b.x + hw
    let y0 := min m.a.y m.b.y - hw
    let y1 := max m.a.y m.b.y + hw
    let lo := min m.a.z m.b.z - bd.h
    let hi := max m.a.z m.b.z
    [⟨⟨⟨x0, y0⟩, ⟨x1, y0⟩, ⟨x1, y1⟩⟩, lo, hi, k⟩, ⟨⟨⟨x0, y0⟩, ⟨x1, y1⟩, ⟨x0, y1⟩⟩, lo, hi, k⟩]
  else []

/-- The prisms of the beads of all the moves, each born at the index of its move. -/
def beadPrisms (bd : Bead) (moves : Array PMove) : List Prism :=
  (List.range moves.size).flatMap fun k => (moves[k]!).beadPrisms bd k

/-- The plastic that a move pushes out fits in a bead of the stated width and height along its path:
`dNet · area ≤ 1000 · w · h · length`, squared (`dNet` in millionths of a millimetre, the section in
square micrometres, the length in micrometres), so that no square root is needed. -/
def Bead.fits (bd : Bead) (m : PMove) : Bool :=
  !m.extrudes ||
    (m.dNet * bd.area) * (m.dNet * bd.area) ≤ (1000 * bd.w * bd.h) * (1000 * bd.w * bd.h) * m.len2

/-- The head, during move number `j`, stays clear of the material printed before (the prisms of the
tree born before `j`): each cylinder, along the segment, with the heights taken together. A move
that goes sideways without extruding keeps `lift` more above the plastic. -/
def headClear (hd : Head) (T : Tree) (j : Nat) (m : PMove) : Bool :=
  hd.cyls.all fun c0 =>
    let c := c0.lowered (if m.lifts then hd.lift else 0)
    c.legClear T j m.a m.b

/-- Every bead fits, and the head is clear of the material, in every move. The tree is built from
the beads in the order of the moves, and holds exactly their prisms. -/
def checkPart (bd : Bead) (hd : Head) (moves : Array PMove) : Bool :=
  let ps := beadPrisms bd moves
  let T := Tree.ofList ps.length ps
  moves.all bd.fits && T.ok && T.prisms == ps &&
    (List.range moves.size).all fun j => headClear hd T j (moves[j]!)

/-- What is wrong with the first move that fails the check of the part, in words. -/
def diagnosePart (bd : Bead) (hd : Head) (moves : Array PMove) : Option String := Id.run do
  let ps := beadPrisms bd moves
  let T := Tree.ofList ps.length ps
  for j in [0:moves.size] do
    let m := moves[j]!
    unless bd.fits m do
      return some s!"line {m.line}: more plastic than a bead of the stated width and height holds \
        along this move"
    unless headClear hd T j m do
      return some s!"line {m.line}: the head may touch what is already printed"
  return none

/-! ### What each line rests on -/

/-- What a line may rest on, and how far it may hang over: a parameter of the process. -/
structure Rest where
  /-- The height of the top of the bed, in micrometres. -/
  bed : Int
  /-- How much a gap between the bottom of a line and the top of what it rests on may be, or a line
  and the bed, in micrometres. -/
  tol : Int
  /-- How far a line may hang over the line below it, in micrometres, measured across. -/
  overhang : Int
  deriving Inhabited

/-- A fraction `n / d` with `d > 0`, as a pair. -/
abbrev Frac := Int × Int

/-- `a ≤ b` for two fractions. -/
def Frac.le (a b : Frac) : Bool := a.1 * b.2 ≤ b.1 * a.2

/-- The fraction `a`, or `b` if it is larger. -/
def Frac.max (a b : Frac) : Frac := if a.le b then b else a

/-- The fraction `a`, or `b` if it is smaller. -/
def Frac.min (a b : Frac) : Frac := if a.le b then a else b

/-- The values of `s` between two fractions for which `α + s β ≥ 0` (with `β` a whole number),
cut from the interval `[lo, hi]`: `none` if nothing is left. -/
def clip (α β : Int) (iv : Frac × Frac) : Option (Frac × Frac) :=
  let (lo, hi) := iv
  let r : Frac × Frac :=
    if 0 < β then (Frac.max lo (-α, β), hi)
    else if β < 0 then (lo, Frac.min hi (α, -β))
    else if 0 ≤ α then (lo, hi)
    else ((1, 0), (0, 1))
  if r.1.2 == 0 then none else if r.1.le r.2 then some r else none

/-- The values of `s` in `[0, 1]` for which the point `a + s (b - a)` is in the rectangle round the
line `p q`: at most `ρ · Ld` from it across, with `Ld` a whole number whose square is at most the
squared length of `p q`, and between `p` and `q` along it. -/
def rectCover (a b p q : Pt) (ρ : Int) : Option (Frac × Frac) :=
  let dx := q.x - p.x
  let dy := q.y - p.y
  let dd := dx * dx + dy * dy
  let ld : Int := Englib.Core.Clearance.isqrtDown dd.toNat
  if dd ≤ 0 || dd < ld * ld || ρ < 0 then none else
  let c0 := dx * (a.y - p.y) - dy * (a.x - p.x)
  let c1 := dx * (b.y - a.y) - dy * (b.x - a.x)
  let e0 := (a.x - p.x) * dx + (a.y - p.y) * dy
  let e1 := (b.x - a.x) * dx + (b.y - a.y) * dy
  let w := ρ * ld
  (some ((0, 1), (1, 1))).bind fun iv => (clip (w - c0) (-c1) iv).bind fun iv =>
    (clip (w + c0) c1 iv).bind fun iv => (clip e0 e1 iv).bind fun iv => clip (dd - e0) (-e1) iv

/-- One step of the sweep over the intervals: `none` while nothing is covered from 0, then the end
of what is covered from 0. -/
def sweepStep (cur : Option Frac) (iv : Frac × Frac) : Option Frac :=
  match cur with
  | none => if iv.1.le (0, 1) then some iv.2 else none
  | some c => if iv.1.le c then some (Frac.max c iv.2) else cur

/-- Whether the intervals cover `[0, 1]`: sorted by their lower end, each starts where the cover
so far has not ended. -/
def coversUnit (ivs : List (Frac × Frac)) : Bool :=
  let sorted := ivs.mergeSort fun x y => x.1.le y.1
  match sorted.foldl sweepStep none with
  | some c => Frac.le (1, 1) c
  | none => false

/-- The segment of a move in the plane, as a degenerate triangle at the height of the top of its
bead and born at its index: what a line above may rest on. -/
def PMove.restPrism (k : Nat) (m : PMove) : List Prism :=
  if m.extrudes && (m.a.x != m.b.x || m.a.y != m.b.y) then
    let top := max m.a.z m.b.z
    [⟨⟨⟨m.a.x, m.a.y⟩, ⟨m.b.x, m.b.y⟩, ⟨m.b.x, m.b.y⟩⟩, top, top, k⟩]
  else []

/-- The segments that lines may rest on, in the order of the moves. -/
def restPrisms (moves : Array PMove) : List Prism :=
  (List.range moves.size).flatMap fun k => (moves[k]!).restPrism k

/-- The bottom of the bead of a move: one bead below its lowest end. -/
def PMove.bottom (bd : Bead) (m : PMove) : Int := min m.a.z m.b.z - bd.h

/-- The line of move number `k` rests on something: the bed, or the lines below it, which cover
the whole of it (each point of it within `overhang` across of the segment of a line that tops out
within `tol` of its bottom, and lies before it). -/
def restsOn (bd : Bead) (rs : Rest) (T : Tree) (k : Nat) (m : PMove) : Bool :=
  !(m.extrudes && (m.a.x != m.b.x || m.a.y != m.b.y)) ||
  m.bottom bd ≤ rs.bed + rs.tol ||
  let a : Pt := ⟨m.a.x, m.a.y⟩
  let b : Pt := ⟨m.b.x, m.b.y⟩
  let z := m.bottom bd
  let cands := T.collect (min a.x b.x - rs.overhang - 1) (min a.y b.y - rs.overhang - 1)
    (max a.x b.x + rs.overhang + 1) (max a.y b.y + rs.overhang + 1) (z - rs.tol) (z + rs.tol) k
  coversUnit (cands.filterMap fun s => rectCover a b s.t.a s.t.b rs.overhang)

/-- Every line rests on something. -/
def checkRest (bd : Bead) (rs : Rest) (moves : Array PMove) : Bool :=
  let ps := restPrisms moves
  let T := Tree.ofList ps.length ps
  T.ok && T.prisms == ps && (List.range moves.size).all fun k => restsOn bd rs T k (moves[k]!)

/-- The first line that rests on nothing, in words. -/
def diagnoseRest (bd : Bead) (rs : Rest) (moves : Array PMove) : Option String := Id.run do
  let ps := restPrisms moves
  let T := Tree.ofList ps.length ps
  for k in [0:moves.size] do
    unless restsOn bd rs T k (moves[k]!) do
      return some s!"line {(moves[k]!).line}: this line hangs over nothing (more than \
        {rs.overhang / 1000}.{(rs.overhang % 1000) / 100}{(rs.overhang % 100) / 10}\
        {rs.overhang % 10} mm from the lines below it, which are not there or not at its height)"
  return none

end Englib.Manufacturing.Print
