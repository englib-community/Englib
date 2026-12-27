/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Run.Json
public meta import Englib.Run.Deriving

/-!
# Certificates: shared JSON helpers

Certificates are plain JSON emitted by external, untrusted programs. This
file holds what every certificate kind shares:

* `RatLit`: an exact rational, written `"n/d"` or a JSON number such as `0.1` or `-2.5e3` (read
  exactly as written: `0.1` is `1/10`; nothing is rounded); the deprecated `{"num": n, "den": d}`
  is still read, so that older certificates stay checkable;
* shape checks with precise diagnostics (`checkMatrix`, `checkVector`) and
  entry access (`entry`, `vecEntry`);
* `invertQ?`, an untrusted Gauss–Jordan inverse: checkers use it to compute
  small inverses themselves and then **check** them, so its correctness is
  never relied upon;
* `certKind`, which reads the `kind` field used to dispatch to a checker.

The checkers live in `Englib/Cert/`, in a folder tree that mirrors the
modules they check (e.g. `Englib.Cert.Civil.Truss.Stability` checks
`Englib.Civil.Truss`).

## Tags

certificate, JSON, exact rational
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- An exact rational `num / den` (`den` must be nonzero). -/
structure RatLit where
  /-- Numerator. -/
  num : Int
  /-- Denominator (nonzero). -/
  den : Nat
  deriving ToJson, Repr, Inhabited, DecidableEq

/-- The most decimal places a number may have (`1e-100000` has 100000): its denominator `10 ^ k`
is computed, so this bounds the time and memory an untrusted number can cost. The parser bounds
positive exponents the same way. A choice of this library, not a property of JSON. -/
def maxDecimalPlaces : Nat := 100000

/-- A string of decimal digits as a natural number (`none` if empty or not all digits). -/
def natOfDigits? (s : String) : Option Nat :=
  if s.isEmpty || !s.all Char.isDigit then none
  else some (s.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)

/-- The string form of a rational: `"n/d"` or `"n"`, `n` with an optional `-`, digits only. -/
def RatLit.ofString? (s : String) : Option RatLit := do
  let (neg, body) := if s.startsWith "-" then (true, s.drop 1 |>.copy) else (false, s)
  match body.splitOn "/" with
  | [n] => let n ← natOfDigits? n; pure ⟨if neg then -(n : Int) else n, 1⟩
  | [n, d] =>
    let n ← natOfDigits? n
    let d ← natOfDigits? d
    pure ⟨if neg then -(n : Int) else n, d⟩
  | _ => none

/-- The first powers of 10, built once: the denominators of the decimal numbers of certificates. -/
def tenPowers : Array Nat := Array.ofFn (n := 32) fun i => 10 ^ i.val

/-- `10 ^ k`, looked up when `k` is small. -/
def tenPow (k : Nat) : Nat := if h : k < tenPowers.size then tenPowers[k] else 10 ^ k

/-- A rational from JSON, in any of its three forms: a number (its exact decimal value, at most
`maxDecimalPlaces` decimal places), a string `"n/d"` or `"n"`, or an object `{"num", "den"}`
(deprecated, still read for older certificates); or an element of an array from a file
(`Json.blob`), read directly. -/
def RatLit.fromJson? (j : Json) : Except String RatLit :=
  match j with
  | .num n =>
    if n.exponent > maxDecimalPlaces then
      throw s!"a number with more than {maxDecimalPlaces} decimal places"
    else pure ⟨n.mantissa, tenPow n.exponent⟩
  | .str s => match RatLit.ofString? s with
    | some r => pure r
    | none => throw s!"expected a fraction such as \"3/4\" or \"-2\", got \"{s}\""
  | .blob b => match b.value? with
    | some (n, d) => pure ⟨n, d⟩
    | none => throw "expected a fraction such as \"3/4\" or \"-2\", got an array"
  | j => do
    let num ← (j.getObjValAs? Int "num").mapError fun e => "Englib.Cert.RatLit.num: " ++ e
    let den ← (j.getObjValAs? Nat "den").mapError fun e => "Englib.Cert.RatLit.den: " ++ e
    pure ⟨num, den⟩

instance : FromJson RatLit := ⟨RatLit.fromJson?⟩

/-- An array of rationals. Large certificates are mostly these, so they have their own compiled
loop, where the other arrays share one (`Array.fromJson?`). -/
def RatLit.arrayFromJson? (j : Json) : Except String (Array RatLit) :=
  readArray RatLit.fromJson? j

instance : FromJson (Array RatLit) := ⟨RatLit.arrayFromJson?⟩

/-- Interpret a literal as a rational (`den = 0` is rejected by `verify`). -/
def RatLit.toRat (r : RatLit) : Rat := mkRat r.num r.den

/-- Refuse an empty model or list: a claim about "every" part of nothing is true and says nothing.
`field` is the field that has no entry, `what` the kind of entry expected. -/
def needSome (field what : String) (n : Nat) : Except String Unit :=
  if n = 0 then throw s!"{field}: empty, at least one {what} is needed" else pure ()

/-- Fetch an entry of a matrix-shaped array (shape is validated separately). -/
def entry (a : Array (Array RatLit)) (i k : Nat) : Rat :=
  ((a.getD i #[]).getD k default).toRat

/-- Check that `a` is a `rows × cols` array with nonzero denominators. -/
def checkMatrix (name : String) (a : Array (Array RatLit)) (rows cols : Nat) :
    Except String Unit := do
  unless a.size = rows do throw s!"{name}: expected {rows} rows, got {a.size}"
  for row in a, idx in [0:rows] do
    unless row.size = cols do throw s!"{name}[{idx}]: expected {cols} entries, got {row.size}"
    if row.any (·.den == 0) then throw s!"{name}[{idx}]: zero denominator"

/-- Check that `a` has `len` entries with nonzero denominators. -/
def checkVector (name : String) (a : Array RatLit) (len : Nat) : Except String Unit := do
  unless a.size = len do throw s!"{name}: expected {len} entries, got {a.size}"
  if a.any (·.den == 0) then throw s!"{name}: zero denominator"

/-- A rational written with `d` decimals, rounded down (for messages only). -/
def showDec (q : Rat) (d : Nat) : String :=
  let s : Nat := 10 ^ d
  let n := (q * (s : Rat)).floor
  let sign := if n < 0 then "-" else ""
  let a := n.natAbs
  let frac := toString (a % s)
  let pad := String.ofList (List.replicate (d - frac.length) '0')
  if d = 0 then s!"{sign}{a}" else s!"{sign}{a / s}.{pad}{frac}"

/-- A rational written with `d` decimals, rounded up (for smallest values asked in messages, so
that the value shown is always enough). -/
def showDecUp (q : Rat) (d : Nat) : String := showDec (-showDecNeg q d) d
where
  /-- `-q` rounded down to `d` decimals, so that its negation is `q` rounded up. -/
  showDecNeg (q : Rat) (d : Nat) : Rat := ((-q) * (10 ^ d : Nat)).floor / (10 ^ d : Nat)

/-- A number written briefly: at most 6 decimals, with trailing zeros removed. A number below
0.001 (but not 0) is written with its power of ten instead, `1.5e-7`, so that it never shows as
0. -/
def showShort (q : Rat) : String :=
  let trim (t : String) : String :=
    if t.contains '.' then
      let u := String.ofList (t.toList.reverse.dropWhile (· == '0')).reverse
      if u.endsWith "." then String.ofList u.toList.dropLast else u
    else t
  let a := if q < 0 then -q else q
  if a = 0 || 1 / 1000 ≤ a then trim (showDec q 6) else Id.run do
    let mut m := a
    let mut e : Nat := 0
    for _ in [0:400] do
      if m < 1 then m := m * 10; e := e + 1
    let sign := if q < 0 then "-" else ""
    return s!"{sign}{trim (showDec m 4)}e-{e}"

/-- `showShort` rounded up, for a value given as an upper bound ("at most 0.580278"). -/
def showShortUp (q : Rat) : String :=
  if 0 < q ∧ q < 1 / 1000 then Id.run do
    -- `showShort` keeps five digits of such a number
    let mut s : Rat := 10 ^ 7
    for _ in [0:400] do
      if q * s < 10000 then s := s * 10
    return showShort ((q * s).ceil / s)
  else showShort ((q * 1000000).ceil / 1000000)

/-- Read the field `k` of a JSON object, or `d` when it is missing or `null`. A derived
`FromJson` ignores the defaults of a structure's fields, so readers of fields that may be left
out use this. -/
def getOpt {α : Type} [FromJson α] (j : Json) (k : String) (d : α) : Except String α :=
  match j.getObjVal? k with
  | .ok .null => pure d
  | .ok v => (fromJson? v).mapError (s!"{k}: " ++ ·)
  | .error _ => pure d

/-- A value for a message: exact, followed by its short form when the exact form is long or is
not a whole number (`5780000/7 (about 825714.285714)`). -/
def exactText (q : Rat) : String :=
  let e := toString q
  if q.den = 1 && e.length ≤ 30 then e else s!"{e} (about {showShort q})"

/-! ### Inputs that are possible

A formula gives a value also for a negative mass or an efficiency of 90 (meant as 90%), and a check
of that value may pass: a theorem about the formula is then true and says nothing useful. The
checkers of such models refuse these inputs, and their verified certificates keep the proof. -/

/-- **The inputs are possible**: no amount (a mass, a length, a time, a price, …) is negative, and
every share (an efficiency, a probability, …) lies between 0 and 1, both included. Each comes with
its name in the certificate. It does not say that the values are right, or likely. -/
def Possible (amounts : List (String × Rat)) (shares : List (String × Rat) := []) : Prop :=
  (∀ x ∈ amounts, 0 ≤ x.2) ∧ ∀ x ∈ shares, 0 ≤ x.2 ∧ x.2 ≤ 1

/-- The entries of a list of amounts, all under the name of the list, for `Possible`. -/
def amountsOf (name : String) {n : Nat} (v : Fin n → Rat) : List (String × Rat) :=
  (List.ofFn v).map fun x => (name, x)

/-- Check that the inputs are possible (`Possible`), and keep the proof; the message of a refusal
names the first input that is not. -/
def possible? (amounts : List (String × Rat)) (shares : List (String × Rat) := []) :
    Except String (PLift (Possible amounts shares)) :=
  if h : (∀ x ∈ amounts, 0 ≤ x.2) ∧ ∀ x ∈ shares, 0 ≤ x.2 ∧ x.2 ≤ 1 then .ok ⟨h⟩
  else .error <| match amounts.find? (fun x => decide (x.2 < 0)) with
    | some x => s!"{x.1}: {showShort x.2} is not possible, it must not be negative"
    | none => match shares.find? fun x => decide (x.2 < 0 ∨ 1 < x.2) with
      | some x => s!"{x.1}: {showShort x.2} is not possible, it must be between 0 and 1 \
        (90% is 0.9)"
      | none => "an input is not possible"

/-- How far `v` is from `limit`, as a share of the limit: ` (9.2% too high)` or
` (3% too low)`; empty when the limit is 0 (no share can be given). -/
def beyondText (v limit : Rat) : String :=
  if limit = 0 then "" else
  let gap := if v < limit then limit - v else v - limit
  let size := if limit < 0 then -limit else limit
  let p := ((gap / size * 1000).ceil : Rat) / 10
  s!" ({showShort p}% {if limit < v then "too high" else "too low"})"

/-- Fetch an entry of a vector-shaped array (length is validated separately). -/
def vecEntry (a : Array RatLit) (i : Nat) : Rat := (a.getD i default).toRat

/-- A named parameter. -/
structure ParameterLit where
  /-- Name. -/
  name : String
  /-- Value. -/
  value : RatLit
  deriving FromJson, ToJson, Repr

/-- Named parameters, each name once. -/
def parseParameters (name : String) (a : Array ParameterLit) :
    Except String (List (String × Rat)) := do
  let names := a.toList.map (·.name)
  unless names.eraseDups.length = names.length do throw s!"{name}: a parameter is given twice"
  if a.any (·.value.den == 0) then throw s!"{name}: zero denominator"
  pure (a.toList.map fun p => (p.name, p.value.toRat))

/-- Why parameter `n` at value `v` is outside the tests, in words: the values the tests cover
for it (or that no test records it), and what to do. For refusals of validated models. -/
def outOfRange (tests : List (List (String × Rat))) (n : String) (v : Rat) : String :=
  let vals := tests.flatMap fun t => (t.filter (·.1 == n)).map (·.2)
  match vals.min?, vals.max? with
  | some lo, some hi =>
    let covered := if lo = hi then s!"only {n} = {showShort lo}" else
      s!"{n} only from {showShort lo} to {showShort hi}"
    s!"out of range: {n} = {showShort v}, but the tests cover {covered}. The model may not be \
      used there: stay inside the tests, or add a test at or beyond {showShort v}"
  | _, _ => s!"out of range: no test records {n}, so the model may not be used for \
      {n} = {showShort v}: add tests that record it"

/-- The parameters of each test. -/
def parseTests (a : Array (Array ParameterLit)) : Except String (List (List (String × Rat))) :=
  (a.toList.zip (List.range a.size)).mapM fun (t, i) => parseParameters s!"tests[{i}]" t

/-- Conditions of use: those computed from the data, and the ones the file adds. The file
may not replace a computed one. -/
def parseConditions (computed : List (String × Rat)) (a : Array ParameterLit) :
    Except String (List (String × Rat)) := do
  let extra ← parseParameters "conditions" a
  for x in extra do
    if computed.any (·.1 == x.1) then
      throw s!"conditions: {x.1} is computed from the data and may not be given"
  pure (computed ++ extra)

/-- Gauss–Jordan inverse of a square rational matrix (`none` if singular).
Untrusted: its result is only used after `inv * row = 1` is checked. -/
def invertQ? (a : Array (Array Rat)) : Option (Array (Array Rat)) := Id.run do
  let k := a.size
  let mut m : Array (Array Rat) := a.mapIdx fun i row =>
    row ++ (Array.range k).map fun j => if j = i then 1 else 0
  for col in [0:k] do
    let some p := (List.range' col (k - col)).find? (fun r => (m[r]!)[col]! ≠ 0) | return none
    let pivotRow := m[p]!
    m := (m.set! p m[col]!).set! col pivotRow
    let pv := pivotRow[col]!
    let pr := pivotRow.map (· / pv)
    m := m.set! col pr
    for r in [0:k] do
      if r ≠ col then
        let f := (m[r]!)[col]!
        if f ≠ 0 then
          m := m.set! r (m[r]!.mapIdx fun c x => x - f * pr[c]!)
  return some (m.map fun row => row.extract k (2 * k))

/-- The `kind` field of a certificate (`"truss-equilibrium"` when absent). A quick look at the
top level first (`scanTop`, no JSON tree), a full parse only when that does not read it. -/
def certKind (s : String) : Except String String := do
  if let some (k, _) := scanTop s then return k.getD "truss-equilibrium"
  let j ← Json.parse s
  match j.getObjValAs? String "kind" with
  | .ok k => pure k
  | .error _ => pure "truss-equilibrium"

/-! ### Advice: margins, sensitivity and fixes for a check against a limit

Many checks compute one value from a few inputs and compare it with a limit: a stopping
distance, a settlement, a stress. This file turns such a check into advice for the designer.

* When the check passes: how close the value is to the limit, how far each input can move
  before the limit is reached (its *margin*), and how much 1% more of each input changes the
  value (its *sensitivity*, so the inputs that matter little are easy to see).
* When it fails: the smallest change of one input that meets the limit (a *fix*).

The model is given as a function of the inputs, computed with exact fractions. Each margin and
each fix is found by bisection and then computed again at the value shown, so the value shown
really meets (or really breaks) the limit. This is advice, not a proof: it holds at the values
shown, with the other inputs unchanged, and it assumes nothing about the model between them.
The engineer decides.

-/
/-- Halvings in each search for a margin or a fix (the change is found to `1/2^40` of the range
searched). -/
def adviceSteps : Nat := 40

/-- How far an input may grow in a search: up to this many times its value (here `+1000%`). -/
def adviceGrowth : Rat := 10

/-- How far an input may shrink in a search: down to this share of its value removed (here
`−99%`, so that it never reaches 0). -/
def adviceShrink : Rat := 99 / 100

/-- The nudge used for the sensitivity: 1% of each input. -/
def adviceNudge : Rat := 1 / 100

/-- Significant digits of the values shown in advice. -/
def adviceDigits : Nat := 3

/-- The power of ten `e` with `q · 10^e` between `10^(adviceDigits − 1)` and `10^adviceDigits`,
for `q > 0`. -/
def adviceExp (q : Rat) : Int := Id.run do
  let mut v := q
  let mut e : Int := 0
  for _ in [0:400] do
    if v < 10 ^ (adviceDigits - 1) then v := v * 10; e := e + 1
    else if (10 : Rat) ^ adviceDigits ≤ v then v := v / 10; e := e - 1
  return e

/-- `q` rounded to `adviceDigits` significant digits, down (`up = false`) or up. -/
def roundSig (q : Rat) (up : Bool) : Rat :=
  if q = 0 then 0 else
  let a := if q < 0 then -q else q
  let e := adviceExp a
  let s := (10 : Rat) ^ e
  let m := a * s
  -- rounding the size up or down, then putting the sign back
  let r := (if up == (0 < q) then (m.ceil : Rat) else (m.floor : Rat)) / s
  if q < 0 then -r else r

/-- The result meets the limit: at most the limit (`upper`), or at least it. -/
def meetsLimit (upper : Bool) (r limit : Rat) : Bool := if upper then r ≤ limit else limit ≤ r

/-- The smallest `t` in `(0, T]` with `ok t`, by bisection, when `ok T` holds (`ok 0` is taken
as false); `none` otherwise. -/
def firstOk (ok : Rat → Bool) (T : Rat) : Option Rat := Id.run do
  unless ok T do return none
  let mut lo : Rat := 0
  let mut hi := T
  for _ in [0:adviceSteps] do
    let m := (lo + hi) / 2
    if ok m then hi := m else lo := m
  return some hi

/-- A change of one input in words: `+12%` or `−3.5%`. -/
def pctText (t : Rat) : String :=
  let p := roundSig (t * 100) (0 < t)
  if 0 ≤ p then s!"+{showShort p}%" else s!"{showShort p}%"

/-- The inputs with a value that is not 0 (a share of 0 cannot move it), as indices. -/
def movable (xs : Array (String × Rat)) : List Nat :=
  (List.range xs.size).filter fun i => (xs.getD i ("", 0)).2 ≠ 0

/-- **Fixes for a failed check**: for each input, the smallest change (up or down, the other
inputs unchanged) that makes the model `f` meet the limit, rounded to `adviceDigits` digits
on the side that still meets it and computed again; the two smallest changes are given,
smallest first. Empty if no single input can fix it within the search ranges. -/
def adviseFail (f : Array Rat → Rat) (xs : Array (String × Rat)) (limit : Rat) (upper : Bool) :
    String := Id.run do
  let vals := xs.map (·.2)
  let at_ (i : Nat) (v : Rat) := f (vals.set! i v)
  let mut fixes : List (Rat × String) := []
  for i in movable xs do
    let (name, x) := xs.getD i ("", 0)
    for (sgn, T) in [((1 : Rat), adviceGrowth), (-1, adviceShrink)] do
      let ok (t : Rat) := meetsLimit upper (at_ i (x * (1 + sgn * t))) limit
      if let some t := firstOk ok T then
        let v := x * (1 + sgn * t)
        -- round towards today's value first (the smaller change), keep it only if it still
        -- meets the limit; else round the other way
        let v' := [roundSig v (sgn < 0), roundSig v (0 < sgn)].find? fun w =>
          meetsLimit upper (at_ i w) limit
        let v := v'.getD v
        let word := if (0 < sgn) == (0 < x) then "at least" else "at most"
        fixes := fixes ++ [(t, s!"{name} {word} {showShort v} ({pctText (v / x - 1)})")]
  let best := (fixes.mergeSort (fun a b => a.1 ≤ b.1)).take 2
  if best.isEmpty then
    return " Changing one input alone cannot fix it (tried from -99% to +1000%): change \
      several."
  return s!" Fix (one input changed, the others as they are): \
    {" or ".intercalate (best.map (·.2))}."

/-- **Margins and sensitivity for a passed check**: how much room is left to the limit (`what`
names the value, such as "lift"); for each input, how far it can move (the other inputs
unchanged) before the model `f` breaks the limit, closest first; and how much 1% more of each
input changes the value, biggest first. -/
def adviseOk (f : Array Rat → Rat) (xs : Array (String × Rat)) (limit : Rat) (upper : Bool)
    (what : String := "value") : String := Id.run do
  let vals := xs.map (·.2)
  let r := f vals
  let at_ (i : Nat) (v : Rat) := f (vals.set! i v)
  let gap := if r < limit then limit - r else r - limit
  let size := if limit < 0 then -limit else limit
  let use := if limit = 0 then s!"{what} {showShort r}, limit 0. " else
    s!"{what} {showShort r}, limit {showShort limit} \
      ({showShort (roundSig (gap / size * 100) false)}% to spare). "
  let mut margins : List (Rat × String) := []
  let mut sens : List (Rat × String) := []
  for i in movable xs do
    let (name, x) := xs.getD i ("", 0)
    for (sgn, T) in [((1 : Rat), adviceGrowth), (-1, adviceShrink)] do
      let bad (t : Rat) := !meetsLimit upper (at_ i (x * (1 + sgn * t))) limit
      if let some t := firstOk bad T then
        -- round towards the safe side, so that the value shown still meets the limit
        let v := x * (1 + sgn * t)
        let v' := [roundSig v (sgn < 0), roundSig v (0 < sgn)].find? fun w =>
          meetsLimit upper (at_ i w) limit
        let v := v'.getD x
        margins := margins ++ [(t, s!"{name} {pctText (v / x - 1)} (to {showShort v})")]
    if r ≠ 0 then
      let e := (at_ i (x * (1 + adviceNudge)) - r) / r / adviceNudge
      let text := if e = 0 then s!"{name} none" else s!"{name} {pctText (e / 100)}"
      sens := sens ++ [(if e < 0 then -e else e, text)]
  let mText := if margins.isEmpty then "" else
    s!"Room before the limit, one input at a time: \
      {", ".intercalate ((margins.mergeSort (fun a b => a.1 ≤ b.1)).map (·.2))}. "
  let sText := if sens.isEmpty then "" else
    s!"Effect of 1% more of each input on the {what}: \
      {", ".intercalate ((sens.mergeSort (fun a b => b.1 ≤ a.1)).map (·.2))}"
  return use ++ mText ++ sText

/-- A law, by exact name and version, as written in a certificate (`{"name", "version"}`). -/
structure LawLit where
  /-- Name of the law. -/
  name : String
  /-- Version of the law. -/
  version : Nat
  deriving FromJson, ToJson, Repr, DecidableEq, Inhabited

section Kinds

/-- At most this many per-state values are written out in the one-line summary; beyond that,
the summary gives the largest and the smallest (the JSON output always lists all of them). -/
def perStateShown : Nat := 6

/-- The first element of `l` that no later element beats (`better x y`: `x` beats `y`), as
Mathlib's `List.argmax` and `List.argmin` choose it; `none` for an empty list. -/
def firstBy {α : Type} (better : α → α → Bool) (l : List α) : Option α :=
  l.foldl (fun c x => match c with | none => some x | some y => if better x y then x else y) none

/-- One value per state, briefly: `[0.5, 2, 0.25]` for a few states, otherwise the largest and
the smallest with their states. -/
def perStateText {n : Nat} (b : Fin n → Rat) : String :=
  let l := List.finRange n
  if n ≤ perStateShown then "[" ++ ", ".intercalate (l.map fun i => showShort (b i)) ++ "]"
  else
    match firstBy (fun x y => b y < b x) l, firstBy (fun x y => b x < b y) l with
    | some i, some j =>
      s!"largest {showShort (b i)} (state {i}), smallest {showShort (b j)} (state {j})"
    | _, _ => ""

/-- `π` in floating point, used only to print frequencies, never in a check. -/
def piFloat : Float := 3.141592653589793

/-- The start of the message of a refusal that means **not proved with the data given**: the
claim may hold, but the certificate's evidence (its multipliers, its split of a box, ...) does not
prove it, and better evidence may. Other refusals mean a malformed certificate or a claim found
false. The command-line checker reports the first with `"outcome": "not-proved"`, the others
with `"outcome": "refused"`. -/
def notProvedPrefix : String := "not proved: "

/-- The message `msg` of a refusal meaning "not proved with the data given"
(`notProvedPrefix`). -/
def notProved (msg : String) : String := notProvedPrefix ++ msg

/-- The outcome reported for a refusal with message `e`: `"not-proved"` if it starts with
`notProvedPrefix`, `"refused"` otherwise. -/
def refusalOutcome (e : String) : String :=
  if e.startsWith notProvedPrefix then "not-proved" else "refused"

/-- How the command-line checker reports one certificate: whether it is accepted, the fields of
its JSON line, and the text printed after the file name. Reporting `false` marks the run as
failed. -/
abbrev Report := Bool → List (String × Json) → String → IO Unit

/-- The verdict on an accepted certificate: its name, and what is wrong when the certificate is
right and proves something that its user does not hope for (`none`: nothing). A string is a verdict
by itself; `Driver.badNews` lists the names that are always bad news, so `bad` is for a verdict that
is bad news in some cases only. -/
structure Verdict where
  /-- The name, as reported. -/
  name : String
  /-- The bad news, in a few words. -/
  bad : Option String := none
  deriving BEq

instance : Coe String Verdict := ⟨fun name => { name }⟩

/-- The result of a kind reported by a verdict, a message (ending with `"; "`) and the evidence
still needed, or the reason it is refused. -/
abbrev SimpleResult := Except String (Verdict × String × List String)

/-- How a kind is checked: `simple` returns a verdict, a message and the evidence still needed
(and may serve as evidence for a requirements certificate), from the certificate's text; `json`
the same from its JSON value; `custom` reports its own JSON fields, given the kind, the file's
contents and the report function. -/
inductive KindCheck where
  /-- A verdict, a message and the evidence still needed. -/
  | simple (f : String → SimpleResult)
  /-- The same from the certificate's JSON value, read once, its arrays from files kept in their
  binary form (`Json.blob`): no text is made of them. -/
  | json (f : Json → SimpleResult)
  /-- Its own report. -/
  | custom (f : String → String → Report → IO Unit)
  /-- A certificate that points to other certificates. From its text: their files (relative to its
  own folder), and its own report given the result of checking each file (`none` if it passes, the
  reason otherwise). -/
  | referring (f : String → List String × ((String → Option String) → Report → IO Unit))

/-- One certificate kind of the command-line checker: its name, its handler and its lines in the
help text (empty for none). Each field lists its kinds in `Englib.Cert.<Field>.kinds`. -/
structure KindEntry where
  /-- The value of the certificate's `kind` field. -/
  kind : String
  /-- The handler. -/
  check : KindCheck
  /-- Its lines in the help text, each ending with a newline. -/
  help : String := ""

end Kinds

end Englib.Cert
