/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Robust
public import Englib.Core.Formula.CaseTable
public import Englib.Core.Formula.Derivative

/-!
# Formula case tables (JSON): complete, disjoint, defined, monotone, continuous

A `formula-cases` certificate gives the inputs and their ranges (the domain), and a table of
cases, each with its conditions and its formula (written as for `robust`):

```json
{ "kind": "formula-cases",
  "inputs": [{"name": "slenderness", "lo": {}, "hi": {}}],
  "cases": [{"name": "stocky", "when": [{"input": 0, "le": {}}], "formula": {},
             "low": {}, "high": {}}],
  "monotone": [{"input": 0, "direction": "decreasing"}],
  "joins": [{"between": [0, 1], "input": 0, "at": {}, "tolerance": {}}] }
```

A condition gives a range of one input, with `gt` or `ge` for its lower end and `lt` or `le`
for its upper end. The *region* of a case is the domain cut by its conditions, ends included.

## Main definitions

* `Cert.FormulaCasesLit`, `Cert.VerifiedFormulaCases`, `Cert.verifyFormulaCasesJson`.
* `Cert.caseBox`: the region of a case, as a box.

## Main statements

* `Cert.VerifiedFormulaCases.unique`: **exactly one case applies at every point of the domain**.
* `Cert.VerifiedFormulaCases.range`, `limits`: on its region, each formula has a range (no
  divisor range contains 0, no square root or logarithm of a range that goes below 0), and stays
  within the claimed limits.
* `Cert.VerifiedFormulaCases.strictMono`: each formula strictly increases (or decreases) with the
  input named, on its region.
* `Cert.VerifiedFormulaCases.join`: where two cases meet, their formulas differ by at most the
  tolerance.

## Tags

certificate, case table, design rule, formula, complete, disjoint, monotone, continuity, JSON
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open CaseTable

/-- A condition (raw): one input, at most one lower end (`gt` or `ge`) and one upper end (`lt`
or `le`). -/
structure CondLit where
  /-- The input (its number). -/
  input : Nat
  /-- Lower end, excluded. -/
  gt : Option RatLit := none
  /-- Lower end, included. -/
  ge : Option RatLit := none
  /-- Upper end, excluded. -/
  lt : Option RatLit := none
  /-- Upper end, included. -/
  le : Option RatLit := none
  deriving FromJson, ToJson

/-- A case (raw). -/
structure CaseLit where
  /-- Name, for messages. -/
  name : Option String := none
  /-- Its conditions (all must hold). -/
  «when» : Array CondLit
  /-- Its formula (JSON tree). -/
  formula : Json
  /-- Lowest value allowed on its region (optional). -/
  low : Option RatLit := none
  /-- Highest value allowed on its region (optional). -/
  high : Option RatLit := none
  deriving FromJson, ToJson

/-- A monotonicity claim (raw). -/
structure MonotoneLit where
  /-- The input. -/
  input : Nat
  /-- `"increasing"` or `"decreasing"`. -/
  direction : String
  /-- The cases it is claimed for (their numbers; default all). -/
  cases : Option (Array Nat) := none
  deriving FromJson, ToJson

/-- A join claim (raw): where cases `between` meet at `input = at`, their formulas differ by at
most `tolerance`. -/
structure JoinLit where
  /-- The two cases (their numbers). -/
  between : Array Nat
  /-- The input. -/
  input : Nat
  /-- Its value at the join. -/
  «at» : RatLit
  /-- Largest difference allowed. -/
  tolerance : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure FormulaCasesLit where
  /-- Must be `"formula-cases"`. -/
  kind : String
  /-- Inputs and their ranges. -/
  inputs : Array InputLit
  /-- The cases. -/
  cases : Array CaseLit
  /-- Monotonicity claims (optional). -/
  monotone : Option (Array MonotoneLit) := none
  /-- Join claims (optional). -/
  joins : Option (Array JoinLit) := none
  /-- How many times the ranges may be cut in two for limits and joins (default 12). -/
  split : Option Nat := none
  deriving FromJson, ToJson

/-- The lowest value of input `k` on the region of a case: the domain's, raised by its lower
ends. -/
def lowAt (box : Array (Interval ℚ)) (cs : List Cond) (k : ℕ) : ℚ :=
  ((cs.filter (·.input == k)).filterMap (·.lower)).foldl (fun m p => max m p.1)
    (box.getD k ⟨0, 0⟩).lo

/-- The highest value of input `k` on the region of a case. -/
def highAt (box : Array (Interval ℚ)) (cs : List Cond) (k : ℕ) : ℚ :=
  ((cs.filter (·.input == k)).filterMap (·.upper)).foldl (fun m p => min m p.1)
    (box.getD k ⟨0, 0⟩).hi

/-- The region of a case, ends included, as a box. -/
def caseBox (box : Array (Interval ℚ)) (cs : List Cond) : Array (Interval ℚ) :=
  Array.ofFn fun k : Fin box.size => ⟨lowAt box cs k, highAt box cs k⟩

/-- A running maximum of values at most `v` is at most `v`. -/
theorem foldl_max_le (v : ℝ) :
    ∀ (l : List (ℚ × Bool)) (m : ℚ), (m : ℝ) ≤ v → (∀ p ∈ l, (p.1 : ℝ) ≤ v) →
      ((l.foldl (fun m p => max m p.1) m : ℚ) : ℝ) ≤ v
  | [], _, hm, _ => hm
  | p :: l, m, hm, hl => by
    refine foldl_max_le v l _ ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [Rat.cast_max]; exact max_le hm (hl p List.mem_cons_self)

/-- A running minimum of values at least `v` is at least `v`. -/
theorem le_foldl_min (v : ℝ) :
    ∀ (l : List (ℚ × Bool)) (m : ℚ), v ≤ (m : ℝ) → (∀ p ∈ l, v ≤ (p.1 : ℝ)) →
      v ≤ ((l.foldl (fun m p => min m p.1) m : ℚ) : ℝ)
  | [], _, hm, _ => hm
  | p :: l, m, hm, hl => by
    refine le_foldl_min v l _ ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [Rat.cast_min]; exact le_min hm (hl p List.mem_cons_self)

/-- Above a lower end means at least its value. -/
theorem above_le {p : ℚ × Bool} {v : ℝ} (h : Above p v) : (p.1 : ℝ) ≤ v := by
  unfold Above at h; split_ifs at h; exacts [h.le, h]

/-- Below an upper end means at most its value. -/
theorem le_below {p : ℚ × Bool} {v : ℝ} (h : Below p v) : v ≤ (p.1 : ℝ) := by
  unfold Below at h; split_ifs at h; exacts [h.le, h]

/-- **Where a case applies, the inputs lie in its region.** -/
theorem inBox_caseBox {box : Array (Interval ℚ)} {cs : List Cond} {x : ℕ → ℝ}
    (hx : CaseTable.InBox box x) (ha : Applies cs x) : Formula.InBox (caseBox box cs) x := by
  intro k hk
  have hk' : k < box.size := by simpa [caseBox] using hk
  simp only [caseBox, Array.getElem_ofFn, Formula.toR, Interval.Mem]
  constructor
  · refine foldl_max_le _ _ _ (hx k hk').1 fun p hp => ?_
    simp only [List.mem_filterMap, List.mem_filter, beq_iff_eq] at hp
    obtain ⟨c, ⟨hc, rfl⟩, hpc⟩ := hp
    exact above_le ((ha c hc).1 p hpc)
  · refine le_foldl_min _ _ _ (hx k hk').2 fun p hp => ?_
    simp only [List.mem_filterMap, List.mem_filter, beq_iff_eq] at hp
    obtain ⟨c, ⟨hc, rfl⟩, hpc⟩ := hp
    exact le_below ((ha c hc).2 p hpc)

/-- One checked case. -/
structure CaseV where
  /-- Name. -/
  name : String
  /-- Conditions. -/
  cond : List Cond
  /-- Formula. -/
  f : Formula
  /-- Lowest value allowed. -/
  low : Option ℚ
  /-- Highest value allowed. -/
  high : Option ℚ
  deriving Inhabited

/-- A checked join: cases `i` and `j`, input `k` at `t`, tolerance `tol`. -/
structure JoinV where
  /-- First case. -/
  i : ℕ
  /-- Second case. -/
  j : ℕ
  /-- Input. -/
  k : ℕ
  /-- Value of the input. -/
  t : ℚ
  /-- Tolerance. -/
  tol : ℚ

/-- The face where two cases meet: both regions, with input `k` at `t`. -/
def faceBox (box : Array (Interval ℚ)) (a b : List Cond) (k : ℕ) (t : ℚ) :
    Array (Interval ℚ) :=
  ((caseBox box a).zipWith (fun I J => ⟨max I.lo J.lo, min I.hi J.hi⟩) (caseBox box b)).set! k
    ⟨t, t⟩

/-- A checked monotonicity claim: input `k`, increasing or not, for the cases numbered. -/
structure MonoV where
  /-- Input. -/
  k : ℕ
  /-- Increasing (else decreasing). -/
  incr : Bool
  /-- The cases. -/
  sel : List ℕ

/-- The slope check of a monotonicity claim on one case. -/
def monoOk (box : Array (Interval ℚ)) (k : ℕ) (incr : Bool) (c : CaseV) : Bool :=
  match Formula.enclose (caseBox box c.cond) (Formula.diff k c.f) with
  | some J => if incr then decide (0 < J.lo) else decide (J.hi < 0)
  | none => false

/-- The limits check of a case (true when it has no limits). -/
def limitsOk (box : Array (Interval ℚ)) (depth : ℕ) (c : CaseV) : Bool :=
  (c.low.isNone && c.high.isNone) || robustOk c.f c.low c.high depth (caseBox box c.cond)

/-- The check of a join. -/
def joinOk (box : Array (Interval ℚ)) (depth : ℕ) (cases : List CaseV) (jn : JoinV) : Bool :=
  match cases[jn.i]?, cases[jn.j]? with
  | some a, some b => robustOk (.sub a.f b.f) (some (-jn.tol)) (some jn.tol) depth
      (faceBox box a.cond b.cond jn.k jn.t)
  | _, _ => false

/-- A verified case table. -/
structure VerifiedFormulaCases where
  /-- The domain. -/
  box : Array (Interval ℚ)
  /-- The cases. -/
  cases : List CaseV
  /-- Monotonicity claims. -/
  monotone : List MonoV
  /-- Joins. -/
  joins : List JoinV
  /-- Splitting depth. -/
  depth : ℕ
  /-- **Checked**: exactly one case at every point of the grid. -/
  part : partitionOk box (cases.map (·.cond)) = true
  /-- **Checked**: each formula has a range on its region. -/
  defined : ∀ c ∈ cases, (Formula.enclose (caseBox box c.cond) c.f).isSome = true
  /-- **Checked**: limits. -/
  lim : ∀ c ∈ cases, limitsOk box depth c = true
  /-- **Checked**: slopes. -/
  mono : ∀ m ∈ monotone, ∀ i ∈ m.sel, ∃ c, cases[i]? = some c ∧ monoOk box m.k m.incr c = true
  /-- **Checked**: joins. -/
  join_ok : ∀ jn ∈ joins, joinOk box depth cases jn = true

namespace VerifiedFormulaCases

variable (V : VerifiedFormulaCases)

/-- **Exactly one case applies at every point of the domain.** -/
theorem unique {x : ℕ → ℝ} (hx : CaseTable.InBox V.box x) :
    ∃! i : Fin V.cases.length, Applies V.cases[i].cond x := by
  obtain ⟨i, hi, hu⟩ := existsUnique_of_partitionOk V.part hx
  refine ⟨⟨i, by simpa using i.2⟩, by simpa using hi, fun j hj => ?_⟩
  have := hu ⟨j, by simp⟩ (by simpa using hj)
  ext; simpa using congrArg Fin.val this

/-- **Each formula has a range on its region**: for every point of the domain where the case
applies, the value lies in the range computed (so no divisor is 0 and no square root or
logarithm is taken of a range that goes below 0 there). -/
theorem range {c : CaseV} (hc : c ∈ V.cases) {x : ℕ → ℝ} (hx : CaseTable.InBox V.box x)
    (ha : Applies c.cond x) : ∃ I : Interval ℚ,
      Formula.enclose (caseBox V.box c.cond) c.f = some I ∧ (I.lo : ℝ) ≤ c.f.eval x ∧
        c.f.eval x ≤ I.hi := by
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (V.defined c hc)
  exact ⟨I, hI, Formula.mem_enclose (inBox_caseBox hx ha) c.f hI⟩

/-- **Each formula stays within its claimed limits where its case applies.** -/
theorem limits {c : CaseV} (hc : c ∈ V.cases) {x : ℕ → ℝ} (hx : CaseTable.InBox V.box x)
    (ha : Applies c.cond x) : (∀ l ∈ c.low, (l : ℝ) ≤ c.f.eval x) ∧
      ∀ u ∈ c.high, c.f.eval x ≤ u := by
  have h := V.lim c hc
  unfold limitsOk at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp [h.1, h.2]
  · exact robustOk_holds h (inBox_caseBox hx ha)

/-- **Each formula strictly increases (or decreases) with the input named**, along every
segment of its region on which only that input moves. -/
theorem strictMono {m : MonoV} (hm : m ∈ V.monotone) {i : ℕ} (hi : i ∈ m.sel) :
    ∃ c, V.cases[i]? = some c ∧ ∀ {x0 : ℕ → ℝ} {a b : ℝ}, (∀ t ∈ Set.Icc a b,
      Formula.InBox (caseBox V.box c.cond) (Function.update x0 m.k t)) →
    (if m.incr then StrictMonoOn (fun t => c.f.eval (Function.update x0 m.k t)) (Set.Icc a b)
     else StrictAntiOn (fun t => c.f.eval (Function.update x0 m.k t)) (Set.Icc a b)) := by
  obtain ⟨c, hci, h⟩ := V.mono m hm i hi
  refine ⟨c, hci, fun {x0 a b} hx => ?_⟩
  have hc : c ∈ V.cases := List.mem_of_getElem? hci
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (V.defined c hc)
  unfold monoOk at h
  split at h
  · rename_i J hJ
    cases hm' : m.incr <;> rw [hm'] at h <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Formula.strictAntiOn_of_diff hx hI hJ (by simpa using h)
    · exact Formula.strictMonoOn_of_diff hx hI hJ (by simpa using h)
  · simp at h

/-- **Where two cases meet, their formulas differ by at most the tolerance.** -/
theorem join {jn : JoinV} (hj : jn ∈ V.joins) :
    ∃ a b, V.cases[jn.i]? = some a ∧ V.cases[jn.j]? = some b ∧
      ∀ x, Formula.InBox (faceBox V.box a.cond b.cond jn.k jn.t) x →
        |a.f.eval x - b.f.eval x| ≤ jn.tol := by
  have h := V.join_ok jn hj
  unfold joinOk at h
  split at h
  · rename_i a b ha hb
    refine ⟨a, b, ha, hb, fun x hx => ?_⟩
    have := robustOk_holds h hx
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Formula.eval] at this
    rw [abs_le]; push_cast at this; exact ⟨this.1, this.2⟩
  · simp at h

end VerifiedFormulaCases

/-- A point, written with the names of the inputs. -/
def pointText (names : Array String) (l : List ℚ) : String :=
  ", ".intercalate <| (List.range names.size).map fun k =>
    s!"{names.getD k s!"input {k}"} = {showShort (l.getD k 0)}"

/-- A region, written with the names of the inputs. -/
def regionText (names : Array String) (b : Array (Interval ℚ)) : String :=
  ", ".intercalate <| (List.range b.size).map fun k =>
    s!"{names.getD k s!"input {k}"} from {showShort (b.getD k ⟨0, 0⟩).lo} to \
      {showShort (b.getD k ⟨0, 0⟩).hi}"

/-- Why the table is not a partition (for messages): the first point of the grid where no case,
or more than one, applies. -/
def partitionWhy (names : Array String) (box : Array (Interval ℚ)) (cases : List CaseV) :
    String := Id.run do
  let conds := cases.map (·.cond)
  if !(conds.all fun cs => cs.all fun c => c.input < box.size) then
    return "cases: a condition names an input that does not exist"
  for l in grid box conds do
    if inBoxQ box l then
      let hit := (cases.zipIdx.filter fun (c, _) => appliesQ c.cond l)
      match hit with
      | [] => return s!"no case applies at {pointText names l}: the table has a gap"
      | [_] => pure ()
      | (a, i) :: (b, j) :: _ =>
        return s!"cases {i} ({a.name}) and {j} ({b.name}) both apply at {pointText names l}: \
          they overlap"
  return "cases: the table is not complete and disjoint"

/-- Read a condition. -/
def parseCond (where_ : String) (c : CondLit) : Except String Cond := do
  for r in [c.gt, c.ge, c.lt, c.le] do
    if let some q := r then
      if q.den = 0 then throw s!"{where_}: zero denominator"
  if c.gt.isSome ∧ c.ge.isSome then throw s!"{where_}: give gt or ge, not both"
  if c.lt.isSome ∧ c.le.isSome then throw s!"{where_}: give lt or le, not both"
  let lower := (c.gt.map fun q => (q.toRat, true)) <|> (c.ge.map fun q => (q.toRat, false))
  let upper := (c.lt.map fun q => (q.toRat, true)) <|> (c.le.map fun q => (q.toRat, false))
  if lower.isNone ∧ upper.isNone then throw s!"{where_}: give an end (gt, ge, lt or le)"
  pure ⟨c.input, lower, upper⟩

/-- Validate a raw case table. -/
def verifyFormulaCases (c : FormulaCasesLit) : Except String VerifiedFormulaCases := do
  unless c.kind = "formula-cases" do
    throw s!"kind: expected \"formula-cases\", got \"{c.kind}\""
  if c.inputs.isEmpty then throw "inputs: none given"
  for inp in c.inputs, k in [0:c.inputs.size] do
    checkVector s!"inputs[{k}]" #[inp.lo, inp.hi] 2
    unless decide (inp.lo.toRat ≤ inp.hi.toRat) do throw s!"inputs[{k}]: lo is above hi"
  let names := c.inputs.mapIdx fun k inp => if inp.name.isEmpty then s!"input {k}" else inp.name
  let box : Array (Interval ℚ) := c.inputs.map fun inp => ⟨inp.lo.toRat, inp.hi.toRat⟩
  if c.cases.isEmpty then throw "cases: none given"
  let depth := c.split.getD 12
  if maxSplit < depth then throw s!"split: at most {maxSplit}"
  let mut acc : Array CaseV := #[]
  for cl in c.cases, i in [0:c.cases.size] do
    let w := s!"cases[{i}]"
    let conds ← cl.when.toList.zipIdx.mapM fun (cd, j) => parseCond s!"{w}.when[{j}]" cd
    for cd in conds do
      unless cd.input < box.size do
        throw s!"{w}: a condition is on input {cd.input}, but there are {box.size} inputs"
    let f ← parseFormula cl.formula
    if let some l := cl.low then checkVector s!"{w}.low" #[l] 1
    if let some u := cl.high then checkVector s!"{w}.high" #[u] 1
    acc := acc.push ⟨cl.name.getD s!"case {i}", conds, f, cl.low.map RatLit.toRat,
      cl.high.map RatLit.toRat⟩
  let cases := acc.toList
  let mut mono : Array MonoV := #[]
  for m in c.monotone.getD #[], i in [0:(c.monotone.getD #[]).size] do
    unless m.input < box.size do throw s!"monotone[{i}]: no input {m.input}"
    let incr ← match m.direction with
      | "increasing" => pure true
      | "decreasing" => pure false
      | d => throw s!"monotone[{i}].direction: expected \"increasing\" or \"decreasing\", got \
          \"{d}\""
    let sel := (m.cases.map Array.toList).getD (List.range cases.length)
    for j in sel do
      unless j < cases.length do throw s!"monotone[{i}].cases: no case {j}"
    mono := mono.push ⟨m.input, incr, sel⟩
  let mut joins : Array JoinV := #[]
  for jl in c.joins.getD #[], i in [0:(c.joins.getD #[]).size] do
    let w := s!"joins[{i}]"
    checkVector w #[jl.at, jl.tolerance] 2
    unless jl.between.size = 2 do throw s!"{w}.between: give two cases"
    let a := jl.between[0]!
    let b := jl.between[1]!
    unless a < cases.length ∧ b < cases.length do throw s!"{w}.between: no such case"
    unless jl.input < box.size do throw s!"{w}: no input {jl.input}"
    unless 0 ≤ jl.tolerance.toRat do throw s!"{w}.tolerance: must not be negative"
    let F := faceBox box cases[a]!.cond cases[b]!.cond jl.input jl.at.toRat
    unless F.all fun I => decide (I.lo ≤ I.hi) do
      throw s!"{w}: cases {a} and {b} do not meet at {names[jl.input]!} = \
        {showShort jl.at.toRat} (their regions there are empty)"
    joins := joins.push ⟨a, b, jl.input, jl.at.toRat, jl.tolerance.toRat⟩
  let monoL := mono.toList
  let joinsL := joins.toList
  if hp : partitionOk box (cases.map (·.cond)) = true then
    if hd : ∀ cv ∈ cases, (Formula.enclose (caseBox box cv.cond) cv.f).isSome = true then
      if hl : ∀ cv ∈ cases, limitsOk box depth cv = true then
        if hm : ∀ m ∈ monoL, ∀ i ∈ m.sel, ∃ c, cases[i]? = some c ∧
            monoOk box m.k m.incr c = true then
          if hj : ∀ jn ∈ joinsL, joinOk box depth cases jn = true then
            return ⟨box, cases, monoL, joinsL, depth, hp, hd, hl, hm, hj⟩
          else
            let jn := (joinsL.find? fun jn => !joinOk box depth cases jn).getD ⟨0, 0, 0, 0, 0⟩
            let a := cases[jn.i]!
            let b := cases[jn.j]!
            let F := faceBox box a.cond b.cond jn.k jn.t
            let gap := match Formula.enclose F (.sub a.f b.f) with
              | some I => if I.lo = I.hi then s!"the formulas differ by {exactText I.lo}"
                  else s!"the difference ranges from about {showShort I.lo} to {showShort I.hi}"
              | none => "the difference has no range there"
            throw s!"join of {a.name} and {b.name} at {names[jn.k]!} = {showShort jn.t}: \
              {gap}, beyond the tolerance ± {showShort jn.tol}: the formulas jump there"
        else
          let okAt (m : MonoV) (i : ℕ) : Bool := match cases[i]? with
            | some c => monoOk box m.k m.incr c
            | none => false
          let m := (monoL.find? fun m => !(m.sel.all (okAt m))).getD ⟨0, true, []⟩
          let k := m.k
          let incr := m.incr
          let cv := cases[(m.sel.find? fun i => !okAt m i).getD 0]!
          let slope := match Formula.enclose (caseBox box cv.cond) (Formula.diff k cv.f) with
            | some J =>
              if incr ∧ J.hi < 0 then
                s!"it decreases instead: its slope is from about {showShort J.lo} to \
                  {showShort J.hi}"
              else if ¬incr ∧ 0 < J.lo then
                s!"it increases instead: its slope is from about {showShort J.lo} to \
                  {showShort J.hi}"
              else s!"its slope ranges from about {showShort J.lo} to {showShort J.hi}, which \
                includes 0 (split the case, or the slope may change sign)"
            | none => "its slope has no range (a table, or a divisor range that contains 0)"
          throw s!"{cv.name}: the formula is not shown {if incr then "increasing" else
            "decreasing"} with {names[k]!} on its region: {slope}"
      else
        let cv := (cases.find? fun cv => !limitsOk box depth cv).getD default
        let rng := match Formula.enclose (caseBox box cv.cond) cv.f with
          | some I => s!" (its range there is about {showShort I.lo} to {showShort I.hi})"
          | none => ""
        throw s!"{cv.name}: the formula may leave its limits on its region{rng}"
    else
      let cv := (cases.find? fun cv => !(Formula.enclose (caseBox box cv.cond) cv.f).isSome)
        |>.getD default
      throw s!"{cv.name}: the formula has no range on its region ({regionText names
        (caseBox box cv.cond)}): an input is missing, a \
        divisor range contains 0, a square root range goes below 0, a logarithm range is not \
        above 0, or a table is read outside its points"
  else throw (partitionWhy names box cases)

/-- Parse a JSON string and `verifyFormulaCases` it. -/
def verifyFormulaCasesJson (s : String) : Except String VerifiedFormulaCases := do
  let j ← Json.parse s
  let c ← fromJson? (α := FormulaCasesLit) j
  verifyFormulaCases c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreFormulaCases

open Englib.Run Englib.Cert

/-- Checks `formula-cases` certificates. -/
def checkFormulaCases : KindCheck := .simple fun contents => do
  let V ← verifyFormulaCasesJson contents
  pure ("table-exact",
    s!"  ({V.cases.length} cases: exactly one applies at every point of the domain; each \
      formula has a range on its region{if V.monotone.isEmpty then "" else
        s!"; {V.monotone.length} monotonicity claims hold"}{if V.joins.isEmpty then "" else
        s!"; {V.joins.length} joins within their tolerance"}; ",
    ["that the cases and formulas are a faithful copy of the rule cited (review by a \
        qualified person)", "that the domain covers the real cases"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "formula-cases", check := checkFormulaCases }]

end Englib.Cert.Kinds.CoreFormulaCases
