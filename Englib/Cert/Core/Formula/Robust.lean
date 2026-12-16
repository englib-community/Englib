/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Formula.Pin

/-!
# Robust check certificates (JSON)

A `robust` certificate claims that a design formula stays within limits for every value of its
inputs in their ranges: a strength between its low and high value, a load between its bounds, a
dimension within its tolerance.

```json
{ "kind": "robust", "formula": {"op": "mul", "args": [{"input": 0}, {"const": {}}]},
  "inputs": [{"name": "load", "lo": {}, "hi": {}}], "low": {}, "high": {} }
```

A formula is `{"input": i}`, `{"const": q}`, `{"op": o, "args": [...]}` with `o` one of `add`,
`sub`, `mul`, `div` (two arguments), `neg`, `sqrt`, `exp`, `log`, `sin`, `cos`, `atan` or `asin`
(one; angles in radians; `asin` needs an argument range within `[−1, 1]`), or
`{"op": "pow", "args": [a], "n": k}`, or `{"op": "pi"}`, or
`{"op": "table", "args": [a], "points": [[x, y], ...]}` (linear interpolation; the `x` must
increase and cover the range of `a`), or
`{"op": "table2", "args": [a, b], "rows": [{"at": y, "points": [[x, z], ...]}, ...]}` (a table of
two inputs: each row is read at `a`, then a straight line between rows at `b`; the `y` of the
rows must increase and cover the range of `b`, each row must cover the range of `a`), or
`{"op": "curve", "args": [a], "points": [[x, y, slope], ...]}` (a smooth curve through the points
with the given slopes), or
`{"op": "curve2", "args": [a, b], "rows": [{"at": y, "points": [[x, z, slope along x], ...],
"ySlopes": [[x, slope along y, its slope along x], ...]}, ...]}` (a table of two inputs read on
smooth curves: each row is a curve along `x`, and between rows the value follows a smooth curve
along `y` with the given slopes; at least two rows, covering the ranges as for `table2`).
`low` and `high` are optional; at least one is needed. The checker computes a range for the formula
with exact fractions. If that range is too wide (an input appears several times), the checker
cuts one input range in two (the one whose cut narrows the result most) and checks each half, up
to `split` times deep (default 12, so at most 4096 pieces).

## Main definitions

* `Cert.RobustLit`, `Cert.VerifiedRobust`, `Cert.verifyRobustJson`, `Cert.parseFormula`.

## Main statements

* `Cert.VerifiedRobust.holds`: **for every real input in its range, the formula is within the
  limits**.

## Tags

certificate, JSON, robust design, interval arithmetic, tolerance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- An input and its range. -/
structure InputLit where
  /-- Name (for messages). -/
  name : String := ""
  /-- Lowest value. -/
  lo : RatLit
  /-- Highest value. -/
  hi : RatLit
  /-- How far the value may move over the service life, either way, as a fraction of it
  (`1/50` = 2%): ageing, wear, drift. The range checked is widened by it. -/
  drift : Option RatLit := none
  deriving ToJson, Repr

instance : FromJson InputLit where
  fromJson? j := do
    pure { name := ← getOpt j "name" "", lo := ← j.getObjValAs? _ "lo"
           hi := ← j.getObjValAs? _ "hi", drift := ← getOpt j "drift" none }

/-- The range of an input over its whole service life: `lo` to `hi`, each moved outwards by
the drift (a fraction of its size). -/
def InputLit.lifeRange (inp : InputLit) : ℚ × ℚ :=
  let d := (inp.drift.map (·.toRat)).getD 0
  let lo := inp.lo.toRat
  let hi := inp.hi.toRat
  (if 0 ≤ lo then lo * (1 - d) else lo * (1 + d), if 0 ≤ hi then hi * (1 + d) else hi * (1 - d))

/-- Raw (untrusted) certificate. -/
structure RobustLit where
  /-- Must be `"robust"`. -/
  kind : String
  /-- The formula (JSON tree). -/
  formula : Json
  /-- Inputs and their ranges. -/
  inputs : Array InputLit
  /-- Lowest value allowed (optional). -/
  low : Option RatLit := none
  /-- Highest value allowed (optional). -/
  high : Option RatLit := none
  /-- How many times the ranges may be cut in two (default 12). -/
  split : Option Nat := none
  /-- Also prove the margins and the effect of each input (`RobustMargins`). -/
  margins : Option Bool := none
  deriving FromJson, ToJson

/-- Read the points `[[x, y], ...]` of a table. -/
def parsePoints (j : Json) : Except String (List (ℚ × ℚ)) := do
  let pts ← j.getObjValAs? (Array (Array RatLit)) "points"
  let mut out : List (ℚ × ℚ) := []
  for p in pts do
    unless p.size = 2 do throw "formula: each table point is [x, y]"
    for q in p do
      if q.den = 0 then throw "formula: zero denominator in a table"
    out := out ++ [(p[0]!.toRat, p[1]!.toRat)]
  return out

/-- Read the points `[x, y, slope]` of a curve table, stored under `key`. -/
def parseCurvePointsAt (key : String) (j : Json) : Except String (List (ℚ × ℚ × ℚ)) := do
  let pts ← j.getObjValAs? (Array (Array RatLit)) key
  let mut out : List (ℚ × ℚ × ℚ) := []
  for p in pts do
    unless p.size = 3 do throw "formula: each curve point is [x, y, slope]"
    for q in p do
      if q.den = 0 then throw "formula: zero denominator in a curve table"
    out := out ++ [(p[0]!.toRat, p[1]!.toRat, p[2]!.toRat)]
  return out

/-- Read a formula from its JSON tree (the result is checked by the proof, not trusted). -/
partial def parseFormula (j : Json) : Except String Formula := do
  if let .ok i := j.getObjValAs? Nat "input" then return .var i
  if let .ok q := j.getObjValAs? RatLit "const" then
    if q.den = 0 then throw "formula: zero denominator"
    return .const q.toRat
  let op ← j.getObjValAs? String "op"
  if op = "pi" then return .pi
  let args ← j.getObjValAs? (Array Json) "args"
  let arg (k : Nat) : Except String Formula := do
    match args[k]? with
    | some a => parseFormula a
    | none => throw s!"formula: {op} needs more arguments"
  match op with
  | "add" => return .add (← arg 0) (← arg 1)
  | "sub" => return .sub (← arg 0) (← arg 1)
  | "mul" => return .mul (← arg 0) (← arg 1)
  | "div" => return .div (← arg 0) (← arg 1)
  | "neg" => return .neg (← arg 0)
  | "sqrt" => return .sqrt (← arg 0)
  | "exp" => return .exp (← arg 0)
  | "log" => return .log (← arg 0)
  | "sin" => return .sin (← arg 0)
  | "cos" => return .cos (← arg 0)
  | "atan" => return .atan (← arg 0)
  | "asin" => return .asin (← arg 0)
  | "table" => return .table (← arg 0) (← parsePoints j)
  | "curve" => return .curve (← arg 0) (← parseCurvePointsAt "points" j)
  | "curve2" =>
    let rows ← j.getObjValAs? (Array Json) "rows"
    let mut out : List (ℚ × List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ)) := []
    for r in rows do
      let y ← r.getObjValAs? RatLit "at"
      if y.den = 0 then throw "formula: zero denominator in a curve table"
      out := out ++ [(y.toRat, ← parseCurvePointsAt "points" r, ← parseCurvePointsAt "ySlopes" r)]
    return .curve2 (← arg 0) (← arg 1) out
  | "table2" =>
    let rows ← j.getObjValAs? (Array Json) "rows"
    let mut out : List (ℚ × List (ℚ × ℚ)) := []
    for r in rows do
      let y ← r.getObjValAs? RatLit "at"
      if y.den = 0 then throw "formula: zero denominator in a table"
      out := out ++ [(y.toRat, ← parsePoints r)]
    return .table2 (← arg 0) (← arg 1) out
  | "pow" => return .pow (← arg 0) (← j.getObjValAs? Nat "n")
  | o => throw s!"formula: unknown operation {o}"

/-- Largest splitting depth a certificate may ask for (`2²⁰` pieces at most, to bound the time). -/
def maxSplit : ℕ := 20

/-- A verified robust check. -/
structure VerifiedRobust where
  /-- The formula. -/
  f : Formula
  /-- Ranges of the inputs. -/
  box : Array (Interval ℚ)
  /-- Lowest value allowed. -/
  low : Option ℚ
  /-- Highest value allowed. -/
  high : Option ℚ
  /-- Splitting depth used. -/
  depth : ℕ
  /-- Range of the formula on the whole box (for messages; `none` if not computable). -/
  I : Option (Interval ℚ)
  /-- **Proof** of the check: with inputs pinned at an end of their range where the slope keeps
  one sign (`Formula.checkPinned`), or with the mean-value form (`Formula.checkSplitMV`). -/
  ok : (Formula.checkPinned f low high depth box || Formula.checkSplitMV f low high depth box) =
    true

/-- **For every real input in its range, the formula is within the limits.** -/
theorem VerifiedRobust.holds (V : VerifiedRobust) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    (∀ l ∈ V.low, (l : ℝ) ≤ V.f.eval x) ∧ ∀ u ∈ V.high, V.f.eval x ≤ u := by
  rcases Bool.or_eq_true_iff.1 V.ok with h | h
  · exact Formula.holds_of_checkPinned h hx
  · exact Formula.holds_of_checkSplitMV V.depth h hx

/-- **The check behind `robust`**: with inputs pinned at an end of their range where the slope
keeps one sign, or with the mean-value form, cutting the ranges up to `depth` times. -/
def robustOk (f : Formula) (low high : Option ℚ) (depth : ℕ) (box : Array (Interval ℚ)) :
    Bool :=
  Formula.checkPinned f low high depth box || Formula.checkSplitMV f low high depth box

/-- **What `robustOk` proves**: for every real input in the box, the formula is within the
limits. -/
theorem robustOk_holds {f : Formula} {low high : Option ℚ} {depth : ℕ}
    {box : Array (Interval ℚ)} (h : robustOk f low high depth box = true) {x : ℕ → ℝ}
    (hx : Formula.InBox box x) :
    (∀ l ∈ low, (l : ℝ) ≤ f.eval x) ∧ ∀ u ∈ high, f.eval x ≤ u := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Formula.holds_of_checkPinned h hx
  · exact Formula.holds_of_checkSplitMV depth h hx

/-- Halvings in each search for a margin or a fix (the answer is found to `1/2^12` of the range
searched). -/
def marginSteps : ℕ := 12

/-- Significant digits kept in margins and fixes. -/
def niceDigits : ℕ := 3

/-- The power of ten `10^e` with `niceDigits` digits before it in `q > 0`: `q · 10^e` is
between `10^(niceDigits − 1)` and `10^niceDigits`. -/
def niceExp (q : ℚ) : ℤ := Id.run do
  let lo : ℚ := 10 ^ (niceDigits - 1)
  let mut v := q
  let mut e : ℤ := 0
  for _ in [0:64] do
    if v < lo then v := v * 10; e := e + 1
    else if (10 : ℚ) ^ niceDigits ≤ v then v := v / 10; e := e - 1
  return e

/-- `q ≥ 0` rounded down to `niceDigits` significant digits. -/
def niceDown (q : ℚ) : ℚ :=
  if q ≤ 0 then 0 else (⌊q * 10 ^ niceExp q⌋ : ℚ) / 10 ^ niceExp q

/-- `q ≥ 0` rounded up to `niceDigits` significant digits. -/
def niceUp (q : ℚ) : ℚ :=
  if q ≤ 0 then 0 else (⌈q * 10 ^ niceExp q⌉ : ℚ) / 10 ^ niceExp q

/-- `q` rounded down to `niceDigits` significant digits, for either sign. -/
def sigDown (q : ℚ) : ℚ := if q < 0 then -niceUp (-q) else niceDown q

/-- `q` rounded up to `niceDigits` significant digits, for either sign. -/
def sigUp (q : ℚ) : ℚ := if q < 0 then -niceDown (-q) else niceUp q

/-- The largest `t` in `[0, d]` found by bisection with `ok t` (`ok 0` is taken as true). -/
def bisectMax (ok : ℚ → Bool) (d : ℚ) : ℚ := Id.run do
  if ok d then return d
  let mut lo : ℚ := 0
  let mut hi := d
  for _ in [0:marginSteps] do
    let m := (lo + hi) / 2
    if ok m then lo := m else hi := m
  return lo

/-- Halvings in each search for a fix (fewer than for margins, to keep a refusal quick; the
fix is shown with `niceDigits` digits anyway). -/
def fixSteps : ℕ := 8

/-- The smallest `t` in `[0, d]` found by bisection with `ok t`; `none` if even `ok d` fails. -/
def bisectMin (ok : ℚ → Bool) (d : ℚ) : Option ℚ := Id.run do
  unless ok d do return none
  let mut lo : ℚ := 0
  let mut hi := d
  for _ in [0:fixSteps] do
    let m := (lo + hi) / 2
    if ok m then hi := m else lo := m
  return some hi

/-- The box with one end of input `i` moved: its high end up by `d` (`up`), or its low end down
by `d`. A negative `d` moves the end inwards. -/
def moveEnd (box : Array (Interval ℚ)) (i : ℕ) (up : Bool) (d : ℚ) : Array (Interval ℚ) :=
  box.modify i fun I => if up then ⟨I.lo, I.hi + d⟩ else ⟨I.lo - d, I.hi⟩

/-- How many times the ranges may be cut in two while looking for a fix (fewer than for the
check itself, to keep a refusal quick). -/
def fixDepth : ℕ := 6

/-- The corners of the box (all of them up to 10 inputs, else none) and its centre, as boxes of
one point each. -/
def testPoints (box : Array (Interval ℚ)) : List (Array (Interval ℚ)) :=
  let centre := box.map fun I => Interval.const ((I.lo + I.hi) / 2)
  let n := box.size
  let corners := if n ≤ 10 then (List.range (2 ^ n)).map fun m =>
      (box.zipIdx.map fun (I, i) => Interval.const (if m.testBit i then I.hi else I.lo))
    else []
  centre :: corners

/-- Why a `robust` check fails, and what would make it pass: a point of the box where the
formula is surely beyond a limit (its range at that point, computed exactly, is beyond), and the
smallest change of one input range that would pass. Every fix
named here passed the same check. -/
def robustFixes (f : Formula) (names : Array String) (low high : Option ℚ) (depth : ℕ)
    (box : Array (Interval ℚ)) : String := Id.run do
  -- fewer cuts while searching: a check that passes with fewer cuts is still a proof
  let pass (lo hi : Option ℚ) (b : Array (Interval ℚ)) := robustOk f lo hi (min depth fixDepth) b
  let nm (i : ℕ) := let t := names.getD i ""; if t.isEmpty then s!"input {i}" else t
  let pointText (b : Array (Interval ℚ)) := ", ".intercalate
    (b.toList.zipIdx.map fun (I, i) => s!"{nm i} = {showShort I.lo}")
  -- a point that surely breaks a limit
  let mut bad := ""
  let mut worst : ℚ := 0
  for b in testPoints box do
    if let some I := Formula.enclose b f then
      if let some u := high then
        if u < I.lo && worst < I.lo - u then
          worst := I.lo - u
          bad := s!"the result can go above the high limit {showShort u}: at {pointText b} \
            it is {showShort (sigDown I.lo)} or more"
      if let some l := low then
        if I.hi < l && worst < l - I.hi then
          worst := l - I.hi
          bad := s!"the result can go below the low limit {showShort l}: at {pointText b} it \
            is {showShort (sigUp I.hi)} or less"
  -- the smallest narrowing of one input range, as a share of its width
  -- One search per input and end, each on its own core (they are independent).
  let search (i : ℕ) (up : Bool) : Option (ℚ × String) :=
    let I := box.getD i (Interval.const 0)
    let w := I.hi - I.lo
    if 0 < w then
      match bisectMin (fun d => pass low high (moveEnd box i up (-d))) w with
      | some d =>
        let d' := min w (niceUp d)
        if pass low high (moveEnd box i up (-d')) then
          some (d' / w, if up then s!"keep {nm i} at {showShort (I.hi - d')} or less (now up \
            to {showShort I.hi})" else s!"keep {nm i} at {showShort (I.lo + d')} or more (now \
            down to {showShort I.lo})")
        else none
      | none => none
    else none
  let tasks := ((List.range box.size).flatMap fun i => [true, false].map fun up =>
    Task.spawn fun _ => search i up).toArray
  let mut best : Option (ℚ × String) := none
  for t in tasks do
    if let some (r, text) := t.get then
      if best.all (fun b => r < b.1) then best := some (r, text)
  let fixText := match best with
    | some (_, t) => s!" A fix that passes the check: {t}."
    | none => ""
  if bad.isEmpty then
    return s!"the check could not show that the result stays within the limits. No point \
      tested breaks a limit, so the design may be fine but the check is not sharp enough: allow \
      more cuts with split.{fixText}"
  return s!"{bad}.{fixText}"

/-- Margins and the effect of each input, proved for a passed `robust` check: further checks
that passed (tighter limits, wider ranges) and the slope range of each input. -/
structure RobustMargins (V : VerifiedRobust) where
  /-- Checks that passed: a box, limits, and what they mean in words. -/
  extra : List (Array (Interval ℚ) × Option ℚ × Option ℚ × String)
  /-- **Proof**: each passed. -/
  ok : ∀ e ∈ extra, robustOk V.f e.2.1 e.2.2.1 V.depth e.1 = true
  /-- The slope range of each input on the box. -/
  slopes : List (Option (Interval ℚ))
  /-- **Proof**: they are `Formula.slope`. -/
  hs : slopes = (List.range V.box.size).map fun k => Formula.slope V.box k V.f
  /-- The report, in words. -/
  text : String

/-- **Each margin holds**: for every real input in the box of a further check, the formula is
within its limits. -/
theorem RobustMargins.holds {V : VerifiedRobust} (M : RobustMargins V)
    {e : Array (Interval ℚ) × Option ℚ × Option ℚ × String} (he : e ∈ M.extra) {x : ℕ → ℝ}
    (hx : Formula.InBox e.1 x) :
    (∀ l ∈ e.2.1, (l : ℝ) ≤ V.f.eval x) ∧ ∀ u ∈ e.2.2.1, V.f.eval x ≤ u :=
  robustOk_holds (M.ok e he) hx

/-- **The effect of input `k`**: between two points of the box that differ only in input `k`,
the formula changes by `σ (t − s)` with `σ` in the slope range of input `k`. -/
theorem RobustMargins.slope {V : VerifiedRobust} (M : RobustMargins V) {k : ℕ}
    (hk : k < V.box.size) {S : Interval ℚ} (hS : M.slopes[k]? = some (some S)) {x0 : ℕ → ℝ}
    {s t : ℝ} (hs : Formula.InBox V.box (Function.update x0 k s))
    (ht : Formula.InBox V.box (Function.update x0 k t)) :
    ∃ σ, Interval.Mem σ (Formula.toR S) ∧
      V.f.eval (Function.update x0 k t) - V.f.eval (Function.update x0 k s) = σ * (t - s) := by
  rw [M.hs, List.getElem?_map, List.getElem?_range hk] at hS
  simp only [Option.map_some, Option.some.injEq] at hS
  exact Formula.slope_mem hs ht V.f hS

/-- The margins of a passed check, found by bisection and kept only when the check passes again:
how far the result stays from each limit, how far each input range can grow at each end, and
the effect of each input over its range. -/
def robustMargins (V : VerifiedRobust) (names : Array String) : RobustMargins V :=
  let pass (lo hi : Option ℚ) (b : Array (Interval ℚ)) := robustOk V.f lo hi V.depth b
  let nm (i : ℕ) := let t := names.getD i ""; if t.isEmpty then s!"input {i}" else t
  let centre := (Formula.enclose (V.box.map fun I => Interval.const ((I.lo + I.hi) / 2)) V.f)
  let reserveHigh := match V.high, centre with
    | some u, some c =>
      let r := niceDown (bisectMax (fun r => pass V.low (some (u - r)) V.box) (u - c.hi))
      if 0 < r then [(V.box, V.low, some (u - r),
        s!"the result stays at least {showShort r} below the high limit {showShort u}")] else []
    | _, _ => []
  let reserveLow := match V.low, centre with
    | some l, some c =>
      let r := niceDown (bisectMax (fun r => pass (some (l + r)) V.high V.box) (c.lo - l))
      if 0 < r then [(V.box, some (l + r), V.high,
        s!"the result stays at least {showShort r} above the low limit {showShort l}")] else []
    | _, _ => []
  let stretch := (List.range V.box.size).flatMap fun i =>
    let I := V.box.getD i (Interval.const 0)
    let D := max (I.hi - I.lo) (max |I.hi| |I.lo|)
    let D := if D = 0 then 1 else D
    [true, false].filterMap fun up =>
      let d := niceDown (bisectMax (fun d => pass V.low V.high (moveEnd V.box i up d)) D)
      if d ≤ 0 then none else
      -- an end that can move by the whole search distance does not limit the design
      if d = D then none else
      some (moveEnd V.box i up d, V.low, V.high,
        if up then s!"{nm i} up to {showShort (I.hi + d)} (now {showShort I.hi})"
        else s!"{nm i} down to {showShort (I.lo - d)} (now {showShort I.lo})")
  let extra := (reserveHigh ++ reserveLow ++ stretch).filter fun e => pass e.2.1 e.2.2.1 e.1
  let slopes := (List.range V.box.size).map fun k => Formula.slope V.box k V.f
  let effects := (slopes.zipIdx.filterMap fun (S, k) => S.map fun S =>
      let J := V.box.getD k (Interval.const 0)
      let w := J.hi - J.lo
      (max |S.lo| |S.hi| * w, k, S)).mergeSort (fun a b => b.1 ≤ a.1)
  let effectText := ", ".intercalate (effects.map fun (e, k, _) =>
    s!"{nm k} (at most {showShort (sigUp e)})")
  let reserves := (reserveHigh ++ reserveLow).filter fun e => pass e.2.1 e.2.2.1 e.1
  let grows := stretch.filter fun e => pass e.2.1 e.2.2.1 e.1
  let parts := [("", reserves.map (·.2.2.2)),
    ("each range can grow, alone, until a limit is reached: ", grows.map (·.2.2.2)),
    ("inputs by how much they can change the result over their range, biggest first: ",
      if effectText.isEmpty then [] else [effectText])]
  let text := ". ".intercalate (parts.filterMap fun (head, xs) =>
    if xs.isEmpty then none else some (head ++ "; ".intercalate xs))
  { extra, ok := fun _ he => (List.mem_filter.1 he).2, slopes, hs := rfl,
    text := s!"margins: {if text.isEmpty then "none found" else text}" }

/-- Validate a raw `robust` certificate. -/
def verifyRobust (c : RobustLit) : Except String VerifiedRobust := do
  unless c.kind = "robust" do throw s!"kind: expected \"robust\", got \"{c.kind}\""
  let f ← parseFormula c.formula
  for inp in c.inputs, k in [0:c.inputs.size] do
    checkVector s!"inputs[{k}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"input {inp.name}: lo is above hi"
    if let some d := inp.drift then
      if d.den == 0 then throw s!"input {inp.name}: zero denominator in drift"
      unless decide (0 ≤ d.toRat ∧ d.toRat < 1) do
        throw s!"input {inp.name}: the drift must be from 0 to below 1 (a fraction: 1/50 = 2%)"
  if c.low.isNone ∧ c.high.isNone then throw "low, high: give at least one limit"
  let low := c.low.map RatLit.toRat
  let high := c.high.map RatLit.toRat
  if let some l := c.low then checkVector "low" #[l] 1
  if let some u := c.high then checkVector "high" #[u] 1
  -- the ranges over the service life (with drift)
  let box : Array (Interval ℚ) := c.inputs.map fun inp => ⟨inp.lifeRange.1, inp.lifeRange.2⟩
  let depth := c.split.getD 12
  if maxSplit < depth then throw s!"split: at most {maxSplit}"
  let I := Formula.enclose box f
  if h : (Formula.checkPinned f low high depth box || Formula.checkSplitMV f low high depth box) =
      true then
    pure ⟨f, box, low, high, depth, I, h⟩
  else
    match I with
    | none => throw s!"formula: an input is missing, a divisor range contains 0, a square root {
        ""}range goes below 0, a logarithm range is not above 0, or a table is read outside its {
        ""}points (or its x do not increase)"
    | some _ =>
      let aged := c.inputs.any (·.drift.isSome)
      throw (robustFixes f (c.inputs.map (·.name)) low high depth box ++
        if aged then " (The ranges include each input's drift over the service life.)" else "")

/-- Parse a JSON string and `verifyRobust` it. -/
def verifyRobustJson (s : String) : Except String VerifiedRobust := do
  let j ← Json.parse s
  let c ← fromJson? (α := RobustLit) j
  verifyRobust c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreRobust

open Englib.Run Englib.Cert

/-- Checks `robust` certificates. -/
def checkRobust : KindCheck := .simple fun contents => do
  let V ← verifyRobustJson contents
  let lit ← (Json.parse contents >>= fromJson? (α := RobustLit))
  let margins := if lit.margins == some true then
    s!"; {(robustMargins V (lit.inputs.map (·.name))).text}" else ""
  let aged := lit.inputs.filter (·.drift.isSome)
  let life := if aged.isEmpty then "" else
    s!"; with drift over the service life for {", ".intercalate
      (aged.toList.map fun i => s!"{i.name} (±{showShort (((i.drift.map (·.toRat)).getD 0)
        * 100)}%)")}"
  pure ("within-limits-for-all-inputs",
    s!"  ({match V.I with
      | some I => s!"formula in [{showDec I.lo 4}, {showDecUp I.hi 4}] on the whole box"
      | none => "checked piece by piece"}{life}{margins}; ",
    ["the formula is the right model", "the input ranges cover the real values"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "robust", check := checkRobust }]

end Englib.Cert.Kinds.CoreRobust
