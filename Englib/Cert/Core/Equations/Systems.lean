/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Equations.Krawczyk
public import Englib.Cert.Core.Formula.Robust

/-!
# Certificates: systems of equations with one solution in a box

```json
{ "kind": "equations",
  "equations": [ <formula>, ... ],
  "unknowns": [ "H", "Q1", ... ],
  "parameters": [ {"name": "level", "lo": ..., "hi": ...}, ... ],
  "pieces": <piece> }
```

There are as many unknowns as equations. Unknown `i` is input `i` of the formulas, and parameter
`j` is input `n + j` (with `n` unknowns). Formulas are written as for `robust`, and equation `i`
means `formula = 0`.

A piece is either one box for all the parameter ranges it covers,
`{"box": [[lo, hi], ...], "guess": [...], "inverse": [[...], ...]}`, or a cut of one parameter
range in two, `{"parameter": j, "at": v, "below": <piece>, "above": <piece>}`. In a box, `box`
gives a range for each unknown, `guess` the program's approximate solution, and `inverse` an
approximate inverse of the slope matrix at the guess (row `i`, column `j`: how fast equation `i`
changes with unknown `j`). All of it comes from the program and is not trusted: if it is poor, the
check fails, never passes wrongly.

The checker runs the Krawczyk test (`Englib.Core.Equations.Krawczyk`) on every box. If all pass,
then for every value of the parameters in their ranges, the box of the piece that holds those values
contains exactly one solution. Cutting the parameter ranges helps when they are wide: in each
piece the solution moves less, so its box can be small.

## Main definitions

* `Cert.EquationsLit`, `Cert.Pieces`, `Cert.piecesOk`, `Cert.VerifiedEquations`,
  `Cert.verifyEquationsJson`.

## Main statements

* `Cert.piecesOk_spec`, `Cert.VerifiedEquations.existsUnique`: **for every value of the
  parameters in their ranges, the box of its piece holds exactly one solution**.

## Tags

certificate, JSON, nonlinear equations, Krawczyk, interval Newton, contraction
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EquationsLit where
  /-- Must be `"equations"`. -/
  kind : String
  /-- The equations (each `formula = 0`, JSON trees as for `robust`). -/
  equations : Array Json
  /-- Names of the unknowns (one per equation). -/
  unknowns : Array String
  /-- The parameters and their ranges. -/
  parameters : Array InputLit := #[]
  /-- The pieces (JSON tree, see above). -/
  pieces : Json
  deriving ToJson

instance : FromJson EquationsLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", equations := ← j.getObjValAs? _ "equations"
           unknowns := ← j.getObjValAs? _ "unknowns", parameters := ← getOpt j "parameters" #[]
           pieces := ← j.getObjValAs? _ "pieces" }

/-- The pieces: one box with a guess and an inverse, or a cut of parameter `k` at `a`. -/
inductive Pieces where
  /-- A box of the unknowns, a guess and an approximate inverse of the slope matrix. -/
  | box (B : Array (Interval ℚ)) (c : Array ℚ) (Y : Array (Array ℚ))
  /-- Parameter `k` cut at `a`: `below` covers values up to `a`, `above` from `a` on. -/
  | cut (k : ℕ) (a : ℚ) (below above : Pieces)

/-- The system of a box, with the parameter ranges `P`. -/
def sysOf (n : ℕ) (fs : Array Formula) (P : Array (Interval ℚ)) (B : Array (Interval ℚ))
    (c : Array ℚ) (Y : Array (Array ℚ)) : Krawczyk.System n :=
  { F := fun i => fs.getD i (.const 0)
    box := B ++ P
    c := fun i => c.getD i 0
    Y := fun i j => (Y.getD i #[]).getD j 0 }

/-- Every box passes the test, and every cut lies within its parameter range. -/
def piecesOk (n : ℕ) (fs : Array Formula) : Array (Interval ℚ) → Pieces → Bool
  | P, .box B c Y => decide (B.size = n) && (sysOf n fs P B c Y).check
  | P, .cut k a t1 t2 =>
    if h : k < P.size then
      decide (P[k].lo ≤ a ∧ a ≤ P[k].hi) && piecesOk n fs (P.set k ⟨P[k].lo, a⟩) t1 &&
        piecesOk n fs (P.set k ⟨a, P[k].hi⟩) t2
    else false

/-- The parameters (inputs `n`, `n + 1`, …) lie in the ranges `P`. -/
def InPar (n : ℕ) (P : Array (Interval ℚ)) (p : ℕ → ℝ) : Prop :=
  ∀ j (hj : j < P.size), Interval.Mem (p (n + j)) (Formula.toR P[j])

lemma inPar_set {n : ℕ} {P : Array (Interval ℚ)} {p : ℕ → ℝ} (hp : InPar n P p) {k : ℕ}
    (hk : k < P.size) {I : Interval ℚ} (hI : Interval.Mem (p (n + k)) (Formula.toR I)) :
    InPar n (P.set k I) p := by
  intro j hj
  rw [Array.getElem_set]
  split_ifs with h
  · subst h; exact hI
  · exact hp j (by simpa using hj)

/-- **For every value of the parameters in their ranges, the box of its piece holds exactly one
solution.** -/
theorem piecesOk_spec {n : ℕ} {fs : Array Formula} :
    ∀ (P : Array (Interval ℚ)) (t : Pieces), piecesOk n fs P t = true →
      ∀ {p : ℕ → ℝ}, InPar n P p → ∃ B : Array (Interval ℚ), B.size = n ∧
        ∃! x : Fin n → ℝ, (∀ i : Fin n, Interval.Mem (x i) (Formula.toR (B.getD i ⟨0, 0⟩))) ∧
          ∀ i : Fin n, (fs.getD i (.const 0)).eval (Krawczyk.System.pt x p) = 0
  | P, .box B c Y, h, p, hp => by
    simp only [piecesOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hB, hc⟩ := h
    refine ⟨B, hB, ?_⟩
    have hInP : (sysOf n fs P B c Y).InP p := by
      intro i hi hni
      have hBi : B.size ≤ i := by omega
      simp only [sysOf]
      rw [Array.getElem_append_right hBi]
      have := hp (i - B.size) (by simp only [sysOf, Array.size_append] at hi; omega)
      rwa [show n + (i - B.size) = i by omega] at this
    have hX : ∀ i : Fin n, (sysOf n fs P B c Y).X i = B.getD i ⟨0, 0⟩ := by
      intro i
      have hi : i.val < B.size := by omega
      simp only [Krawczyk.System.X, sysOf, Array.getD_eq_getD_getElem?,
        Array.getElem?_append_left hi]
    have e : ∀ x : Fin n → ℝ, (sysOf n fs P B c Y).InX x ↔
        ∀ i : Fin n, Interval.Mem (x i) (Formula.toR (B.getD i ⟨0, 0⟩)) := fun x => by
      simp only [Krawczyk.System.InX, hX]
    obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ := (sysOf n fs P B c Y).existsUnique_of_check hc hInP
    exact ⟨x, ⟨(e x).1 hx1, hx2⟩, fun y ⟨hy1, hy2⟩ => huniq y ⟨(e y).2 hy1, hy2⟩⟩
  | P, .cut k a t1 t2, h, p, hp => by
    simp only [piecesOk] at h
    split_ifs at h with hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha1, ha2⟩, h1⟩, h2⟩ := h
    obtain ⟨hlo, hhi⟩ := hp k hk
    by_cases hpa : p (n + k) ≤ a
    · exact piecesOk_spec _ t1 h1 (inPar_set hp hk ⟨hlo, hpa⟩)
    · exact piecesOk_spec _ t2 h2 (inPar_set hp hk ⟨(not_le.1 hpa).le, hhi⟩)

/-- A verified certificate. -/
structure VerifiedEquations where
  /-- Number of equations and unknowns. -/
  n : ℕ
  /-- The equations. -/
  fs : Array Formula
  /-- The parameter ranges. -/
  P : Array (Interval ℚ)
  /-- The pieces. -/
  t : Pieces
  /-- **Proof**: every piece passes. -/
  ok : piecesOk n fs P t = true
  /-- Number of boxes (for the report). -/
  boxes : ℕ
  /-- Lowest and highest value of each unknown over all boxes (for the report). -/
  hull : Array (Interval ℚ)

/-- **For every value of the parameters in their ranges, the box of its piece holds exactly one
solution.** -/
theorem VerifiedEquations.existsUnique (V : VerifiedEquations) {p : ℕ → ℝ}
    (hp : InPar V.n V.P p) : ∃ B : Array (Interval ℚ), B.size = V.n ∧
      ∃! x : Fin V.n → ℝ, (∀ i : Fin V.n, Interval.Mem (x i) (Formula.toR (B.getD i ⟨0, 0⟩))) ∧
        ∀ i : Fin V.n, (V.fs.getD i (.const 0)).eval (Krawczyk.System.pt x p) = 0 :=
  piecesOk_spec V.P V.t V.ok hp

/-- Read a range `[lo, hi]`. -/
def parseRange (name : String) (j : Json) : Except String (Interval ℚ) := do
  let a ← fromJson? (α := Array RatLit) j
  checkVector name a 2
  let lo := a[0]!.toRat
  let hi := a[1]!.toRat
  unless decide (lo ≤ hi) do throw s!"{name}: lo is above hi"
  return ⟨lo, hi⟩

/-- Read the pieces (the result is checked by the proof, not trusted). -/
partial def parsePieces (n : ℕ) (j : Json) : Except String Pieces := do
  if let .ok k := j.getObjValAs? Nat "parameter" then
    let a ← j.getObjValAs? RatLit "at"
    if a.den = 0 then throw "pieces: zero denominator"
    return .cut k a.toRat (← parsePieces n (← j.getObjVal? "below"))
      (← parsePieces n (← j.getObjVal? "above"))
  let rows ← j.getObjValAs? (Array Json) "box"
  unless rows.size = n do throw s!"box: expected {n} ranges"
  let mut B : Array (Interval ℚ) := #[]
  for r in rows, i in [0:n] do B := B.push (← parseRange s!"box[{i}]" r)
  let g ← j.getObjValAs? (Array RatLit) "guess"
  checkVector "guess" g n
  let inv ← j.getObjValAs? (Array (Array RatLit)) "inverse"
  unless inv.size = n do throw s!"inverse: expected {n} rows"
  for row in inv, i in [0:n] do checkVector s!"inverse[{i}]" row n
  return .box B (g.map RatLit.toRat) (inv.map fun row => row.map RatLit.toRat)

/-- Say why the test fails on one box, if it does. -/
def diagnose (n : ℕ) (sys : Krawczyk.System n) (names : Array String) (where_ : String) :
    Except String Unit := do
  let name (i : ℕ) : String := names.getD i s!"unknown {i}"
  let mut Sa : Array (Array (Interval ℚ)) := #[]
  for hi : i in [0:n] do
    let mut row : Array (Interval ℚ) := #[]
    for j in [0:n] do
      match Formula.slope sys.box j (sys.F ⟨i, hi.upper⟩) with
      | some I =>
        unless decide (I.lo ≤ I.hi) do
          throw s!"{where_}equation {i}: empty slope range in {name j}"
        row := row.push I
      | none => throw s!"{where_}equation {i}: no slope range in {name j} on the box (a {
          ""}divisor range contains 0, a square root or a logarithm has 0 in its range, or a {
          ""}table is read outside its points)"
    Sa := Sa.push row
  let mut Fa : Array (Interval ℚ) := #[]
  for hi : i in [0:n] do
    match Formula.encloseBest sys.cbox (Formula.combo (sys.Y ⟨i, hi.upper⟩) sys.F) with
    | some I => Fa := Fa.push I
    | none => throw s!"{where_}row {i} of Y F: no range at the guess"
  let S : Fin n → Fin n → Interval ℚ := fun i j => (Sa.getD i #[]).getD j ⟨1, 0⟩
  let Fc : Fin n → Interval ℚ := fun i => Fa.getD i ⟨1, 0⟩
  for hi : i in [0:n] do
    let ii : Fin n := ⟨i, hi.upper⟩
    unless decide (0 < sys.wd ii) do throw s!"{where_}{name i}: its range has no width"
    unless decide ((sys.X ii).lo ≤ sys.c ii ∧ sys.c ii ≤ (sys.X ii).hi) do
      throw s!"{where_}guess: {name i} = {showDec (sys.c ii) 9} is outside its range"
  let q := sys.q S
  unless decide (q < 1) do
    throw s!"{where_}the solution is not pinned down: one step of the method should bring \
      points closer together (by a factor below 1), but here the factor is {showDecUp q 4}. \
      Split the parameter ranges into smaller pieces, use smaller boxes, or send a better \
      inverse Y"
  for hi : i in [0:n] do
    let ii : Fin n := ⟨i, hi.upper⟩
    let K := sys.K S Fc ii
    unless decide ((sys.X ii).lo ≤ K.lo ∧ K.hi ≤ (sys.X ii).hi) do
      throw s!"{where_}{name i} is not shown to stay in its box: the box is \
        {showDec (sys.X ii).lo 6} to {showDecUp (sys.X ii).hi 6}, but one step of the method \
        can move it to anywhere from {showDec K.lo 6} to {showDecUp K.hi 6}. Use a wider box, \
        a better guess, or split the parameter ranges into smaller pieces"

/-- Walk the pieces: count the boxes, take the hull of the boxes, and explain the first failure. -/
def walk (n : ℕ) (fs : Array Formula) (names pnames : Array String) :
    Array (Interval ℚ) → Pieces → Except String (ℕ × Array (Interval ℚ))
  | P, .box B c Y => do
    let where_ := if P.isEmpty then "" else
      let parts := (List.range P.size).map fun j =>
        let I := P.getD j ⟨0, 0⟩
        s!"{pnames.getD j s!"parameter {j}"} from {showDec I.lo 6} to {showDecUp I.hi 6}"
      let joined := match parts.reverse with
        | [] => ""
        | [x] => x
        | x :: rest => s!"{", ".intercalate rest.reverse} and {x}"
      s!"for {joined}, "
    diagnose n (sysOf n fs P B c Y) names where_
    return (1, B)
  | P, .cut k a t1 t2 => do
    if h : k < P.size then
      unless decide (P[k].lo ≤ a ∧ a ≤ P[k].hi) do
        throw s!"pieces: cut of {pnames.getD k s!"parameter {k}"} at {showDec a 9} is outside {
          ""}its range"
      let (m1, H1) ← walk n fs names pnames (P.set k ⟨P[k].lo, a⟩) t1
      let (m2, H2) ← walk n fs names pnames (P.set k ⟨a, P[k].hi⟩) t2
      return (m1 + m2, (H1.zip H2).map fun (I, J) => ⟨min I.lo J.lo, max I.hi J.hi⟩)
    else throw s!"pieces: parameter {k} does not exist"

/-- Validate a raw `equations` certificate. -/
def verifyEquations (c : EquationsLit) : Except String VerifiedEquations := do
  unless c.kind = "equations" do throw s!"kind: expected \"equations\", got \"{c.kind}\""
  let n := c.equations.size
  if n = 0 then throw "equations: at least one equation is needed"
  unless c.unknowns.size = n do
    throw s!"unknowns: {n} equations need {n} unknowns, got {c.unknowns.size}"
  for inp in c.parameters, j in [0:c.parameters.size] do
    checkVector s!"parameters[{j}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"parameter {inp.name}: lo is above hi"
  let mut fs : Array Formula := #[]
  for e in c.equations do fs := fs.push (← parseFormula e)
  let P : Array (Interval ℚ) := c.parameters.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  let t ← parsePieces n c.pieces
  let (m, H) ← walk n fs c.unknowns (c.parameters.map (·.name)) P t
  if h : piecesOk n fs P t = true then
    return ⟨n, fs, P, t, h, m, H⟩
  else
    throw "the test failed"

/-- Parse a JSON string and `verifyEquations` it. -/
def verifyEquationsJson (s : String) : Except String VerifiedEquations := do
  let j ← Json.parse s
  let c ← fromJson? (α := EquationsLit) j
  verifyEquations c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreEquations

open Englib.Run Englib.Cert

/-- Checks `equations` certificates. -/
def checkEquations : KindCheck := .simple fun contents => do
  let V ← verifyEquationsJson contents
  let ranges := V.hull.toList.map fun I => s!"[{showDec I.lo 9}, {showDecUp I.hi 9}]"
  pure ("unique-solution-in-box",
    s!"  (for every value of the parameters, exactly one solution in the box of its piece; {
      V.boxes} box{if V.boxes = 1 then "" else "es"}; the unknowns lie in {
      ", ".intercalate ranges}; ",
    ["the equations are the right model",
      "the parameter ranges cover the real values",
      "a solution outside the boxes is not ruled out"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "equations", check := checkEquations }]

end Englib.Cert.Kinds.CoreEquations
