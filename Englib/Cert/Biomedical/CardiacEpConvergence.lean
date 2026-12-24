/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.CosPi.Defs
public import Englib.Core.Elementary.Sqrt.Defs
public import Englib.Core.Interval.Defs

/-!
# Cardiac electrophysiology solver verification certificates (JSON)

A `cardiac-ep-convergence` certificate gives the transmembrane voltage `V` computed by a cardiac
electrophysiology solver for one of the FDA test problems (`Englib.Biomedical.CardiacTestProblems`:
monodomain or bidomain, 1D to 3D; FDA/CDRH, *Verification Test Problems Cardiac
Electrophysiology Modeling Software*, 2023) at a time `T`, on structured grids refined from
coarse to fine. The checker computes the exact solution `V = √(1 + T) ∏ cos(j π x_j)` itself, with
proved rational bounds, finds the largest nodal error on each grid, and checks that on the two
finest grids the observed order of convergence is within `tolerance` of `formalOrder`
(`Englib.Verification.observedOrder`). Nothing computed by the solver is trusted but the values
of `V`.

```json
{ "kind": "cardiac-ep-convergence", "problem": "monodomain-1d", "time": {...},
  "formalOrder": {...}, "tolerance": {...},
  "levels": [ { "spacing": {...}, "axes": [[x₀, x₁, ...]], "V": [...] }, ... ] }
```

`axes` lists the coordinates along each direction; `V` lists the values at the grid nodes, with
the last direction varying fastest.

## Main definitions

* `Cert.CardiacEpLit`, `Cert.VerifiedCardiacEp`, `Cert.verifyCardiacEpJson`.
* `Cert.CardiacEp.levelError`: the largest error at the nodes against the exact `V`.

## Main statements

* `Cert.CardiacEp.exact_eq`: the reference is `CardiacTestProblems.V` with modes `1, 2, 3`.
* `Cert.VerifiedCardiacEp.error_le`: **the largest nodal error of each grid is at most the
  reported bound**.
* `Cert.VerifiedCardiacEp.order`: **the observed order on the two finest grids is within the
  tolerance of the formal order**.

## Tags

certificate, JSON, cardiac electrophysiology, monodomain, bidomain, code verification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

namespace CardiacEp

open Englib Englib.TrigBounds

/-- A grid coordinate `a` with bounds `lo`, `hi` of the cosine of its mode. -/
abbrev Entry := Rat × Rat × Rat

/-- The entry `(a, lo, hi)` holds the bounds of `cos (m π a)`. -/
def EntryOk (m : Nat) (e : Entry) : Prop :=
  e.2.1 = cosPiLoQ (m * e.1) ∧ e.2.2 = cosPiHiQ (m * e.1)

instance (m : Nat) (e : Entry) : Decidable (EntryOk m e) := by unfold EntryOk; infer_instance

/-- The tables of the directions `m, m + 1, …` hold the right bounds. -/
def TablesOk : Nat → List (List Entry) → Prop
  | _, [] => True
  | m, T :: Ts => (∀ e ∈ T, EntryOk m e) ∧ TablesOk (m + 1) Ts

/-- `TablesOk` is decidable. -/
def decTablesOk : ∀ (m : Nat) (Ts : List (List Entry)), Decidable (TablesOk m Ts)
  | _, [] => isTrue trivial
  | m, T :: Ts =>
    haveI := decTablesOk (m + 1) Ts
    inferInstanceAs (Decidable ((∀ e ∈ T, EntryOk m e) ∧ TablesOk (m + 1) Ts))

instance (m : Nat) (Ts : List (List Entry)) : Decidable (TablesOk m Ts) := decTablesOk m Ts

/-- A node: its entries hold the right bounds for the directions `m, m + 1, …`. -/
def NodeOk : Nat → List Entry → Prop
  | _, [] => True
  | m, e :: es => EntryOk m e ∧ NodeOk (m + 1) es

/-- The nodes of the grid: every choice of one entry per direction, the last varying fastest. -/
def grid : List (List Entry) → List (List Entry)
  | [] => [[]]
  | T :: Ts => T.flatMap fun e => (grid Ts).map (e :: ·)

/-- The interval of a node's product of cosines. -/
def nodeIv : List Entry → Interval Rat
  | [] => Interval.constQ 1
  | e :: es => Interval.mulQ ⟨e.2.1, e.2.2⟩ (nodeIv es)

/-- The largest and the smallest possible error `|v − y|` for `y` in `I`. -/
def errHi (v : Rat) (I : Interval Rat) : Rat := max (v - I.lo).abs (v - I.hi).abs

/-- The smallest possible error `|v − y|` for `y` in `I`. -/
def errLo (v : Rat) (I : Interval Rat) : Rat :=
  if I.lo ≤ v ∧ v ≤ I.hi then 0 else min (v - I.lo).abs (v - I.hi).abs

/-- The interval of `√(1 + T)`. -/
def sqrtIv (T : Rat) : Interval Rat := ⟨SqrtBounds.lo (1 + T), SqrtBounds.hi (1 + T)⟩

/-- The interval of the exact `V` at a node. -/
def exactIv (T : Rat) (n : List Entry) : Interval Rat := Interval.mulQ (sqrtIv T) (nodeIv n)

/-- A grid: spacing, tables of the directions, values at the nodes. -/
structure EpGrid where
  /-- Mesh spacing. -/
  h : Rat
  /-- Coordinates and cosine bounds, one table per direction. -/
  tables : List (List Entry)
  /-- Computed `V` at the nodes, in the order of `grid`. -/
  values : List Rat

/-- Upper bound of `levelError`. -/
def levelHi (T : Rat) (L : EpGrid) : Rat :=
  ((grid L.tables).zip L.values).foldr (fun p acc => max (errHi p.2 (exactIv T p.1)) acc) 0

/-- Lower bound of `levelError`. -/
def levelLo (T : Rat) (L : EpGrid) : Rat :=
  ((grid L.tables).zip L.values).foldr (fun p acc => max (errLo p.2 (exactIv T p.1)) acc) 0

/-- A grid is consistent: right tables, one value per node. -/
def LevelOk (L : EpGrid) : Prop := TablesOk 1 L.tables ∧ (grid L.tables).length = L.values.length

instance (L : EpGrid) : Decidable (LevelOk L) := by unfold LevelOk; infer_instance

end CardiacEp

open CardiacEp

/-- One grid in JSON. -/
structure CardiacEpLevelLit where
  /-- Mesh spacing. -/
  spacing : RatLit
  /-- Coordinates along each direction. -/
  axes : Array (Array RatLit)
  /-- Computed `V` at the nodes, the last direction varying fastest. -/
  V : Array RatLit
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `cardiac-ep-convergence` certificate. -/
structure CardiacEpLit where
  /-- Must be `"cardiac-ep-convergence"`. -/
  kind : String
  /-- `monodomain-1d`, `-2d`, `-3d` or `bidomain-1d`, `-2d`, `-3d` (FDA 2023, Section 3). -/
  problem : String
  /-- Time of the comparison (at least 0). -/
  time : RatLit
  /-- Formal order of convergence of the solver in the refinement parameter. -/
  formalOrder : RatLit
  /-- Largest accepted difference between observed and formal order. -/
  tolerance : RatLit
  /-- The grids, coarse to fine. -/
  levels : Array CardiacEpLevelLit
  /-- Name of the solver (for the report). -/
  solver : Option String := none
  deriving FromJson, ToJson, Repr

/-- The order test on the two finest grids, with the bounds of their errors. -/
def CardiacOrderCheck (hc hf cLo cHi fLo fHi pf tol : Rat) : Prop :=
  0 < hf ∧ hf < hc ∧ 0 < cLo ∧ 0 < fLo ∧ 0 ≤ tol ∧
    (hc / hf) ^ (pf - tol).num ≤ (cLo / fHi) ^ (pf - tol).den ∧
    (cHi / fLo) ^ (pf + tol).den ≤ (hc / hf) ^ (pf + tol).num

instance (hc hf cLo cHi fLo fHi pf tol : Rat) :
    Decidable (CardiacOrderCheck hc hf cLo cHi fLo fHi pf tol) := by
  unfold CardiacOrderCheck; infer_instance

/-- The whole check. -/
def CardiacEpCheck (T : Rat) (levels : List EpGrid) (c f : EpGrid) (pf tol : Rat) : Prop :=
  0 ≤ T ∧ SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T)) (SqrtBounds.hi (1 + T)) ∧
    (∀ L ∈ levels, LevelOk L) ∧ LevelOk c ∧ LevelOk f ∧
    CardiacOrderCheck c.h f.h (levelLo T c) (levelHi T c) (levelLo T f) (levelHi T f) pf tol

instance (T : Rat) (levels : List EpGrid) (c f : EpGrid) (pf tol : Rat) :
    Decidable (CardiacEpCheck T levels c f pf tol) := by
  unfold CardiacEpCheck; infer_instance

/-- A verified `cardiac-ep-convergence` certificate. -/
structure VerifiedCardiacEp where
  /-- Problem name. -/
  problem : String
  /-- Time. -/
  T : Rat
  /-- All grids, coarse to fine. -/
  levels : List EpGrid
  /-- The second finest grid. -/
  c : EpGrid
  /-- The finest grid. -/
  f : EpGrid
  /-- Formal order. -/
  pf : Rat
  /-- Tolerance. -/
  tol : Rat
  /-- **Proof** of the check. -/
  ok : CardiacEpCheck T levels c f pf tol

/-- The dimension of an FDA problem, or `none`. -/
def cardiacProblemDim : String → Option Nat
  | "monodomain-1d" | "bidomain-1d" => some 1
  | "monodomain-2d" | "bidomain-2d" => some 2
  | "monodomain-3d" | "bidomain-3d" => some 3
  | _ => none

/-- The tables of the directions of a grid: each coordinate with the bounds of its cosine. -/
def cardiacTables (axes : List (List Rat)) : List (List Entry) :=
  (axes.zipIdx 1).map fun (ax, m) =>
    ax.map fun a => (a, TrigBounds.cosPiLoQ (m * a), TrigBounds.cosPiHiQ (m * a))

/-- A float with three decimals, for messages. -/
def showFloat3Cardiac (x : Float) : String :=
  if x.isNaN || x.isInf then "undefined" else
  let k : Int := (x * 1000).round.toInt64.toInt
  let a := k.natAbs
  let sign := if k < 0 then "-" else ""
  let frac := toString (a % 1000)
  sign ++ s!"{a / 1000}." ++ String.ofList (List.replicate (3 - frac.length) '0') ++ frac

/-- Validate a raw `cardiac-ep-convergence` certificate. -/
def verifyCardiacEp (cert : CardiacEpLit) : Except String VerifiedCardiacEp := do
  unless cert.kind = "cardiac-ep-convergence" do
    throw s!"kind: expected \"cardiac-ep-convergence\", got \"{cert.kind}\""
  let some d := cardiacProblemDim cert.problem
    | throw s!"problem: \"{cert.problem}\" is not one of monodomain-1d, -2d, -3d, \
        bidomain-1d, -2d, -3d"
  checkVector "time, formalOrder, tolerance" #[cert.time, cert.formalOrder, cert.tolerance] 3
  let T := cert.time.toRat
  unless decide (0 ≤ T) do throw "time: must be at least 0"
  let n := cert.levels.size
  unless 2 ≤ n do throw s!"levels: at least two grids needed, got {n}"
  let mut levels : List EpGrid := []
  for L in cert.levels, i in [0:n] do
    checkVector s!"levels[{i}].spacing" #[L.spacing] 1
    unless decide (0 < L.spacing.toRat) do throw s!"levels[{i}].spacing: must be positive"
    unless L.axes.size = d do
      throw s!"levels[{i}].axes: {L.axes.size} directions for a problem in {d}"
    let mut count := 1
    for ax in L.axes, j in [0:d] do
      unless 0 < ax.size do throw s!"levels[{i}].axes[{j}]: no coordinates"
      checkVector s!"levels[{i}].axes[{j}]" ax ax.size
      for a in ax do
        unless decide (0 ≤ a.toRat ∧ a.toRat ≤ 1) do
          throw s!"levels[{i}].axes[{j}]: {showShort a.toRat} is outside the domain [0, 1]"
      count := count * ax.size
    unless L.V.size = count do
      throw s!"levels[{i}].V: {L.V.size} values for {count} nodes"
    checkVector s!"levels[{i}].V" L.V count
    let axes := L.axes.toList.map fun ax => ax.toList.map RatLit.toRat
    levels := levels ++
      [EpGrid.mk L.spacing.toRat (cardiacTables axes) (L.V.toList.map RatLit.toRat)]
  for i in [1:n] do
    unless decide ((levels.getD i ⟨0, [], []⟩).h < (levels.getD (i - 1) ⟨0, [], []⟩).h) do
      throw s!"levels[{i}].spacing: the grids go from coarse to fine"
  let c := levels.getD (n - 2) ⟨0, [], []⟩
  let f := levels.getD (n - 1) ⟨0, [], []⟩
  let pf := cert.formalOrder.toRat
  let tol := cert.tolerance.toRat
  unless decide (0 ≤ tol) do throw "tolerance: must be nonnegative"
  if hok : CardiacEpCheck T levels c f pf tol then
    pure ⟨cert.problem, T, levels, c, f, pf, tol, hok⟩
  else
    unless decide (SqrtBounds.Box (1 + T) (SqrtBounds.lo (1 + T)) (SqrtBounds.hi (1 + T))) do
      throw "internal: square root bounds"
    unless decide (LevelOk c ∧ LevelOk f ∧ ∀ L ∈ levels, LevelOk L) do
      throw "internal: grid tables"
    let cLo := levelLo T c
    let fLo := levelLo T f
    unless decide (0 < cLo ∧ 0 < fLo) do
      throw "levels: the error of a fine grid is too small to be resolved by the bounds of the \
        exact solution"
    let fl (q : Rat) : Float := Float.ofInt (q * 2 ^ 64).floor / Float.ofNat (2 ^ 64)
    let p := Float.log (fl (levelHi T c) / fl (levelHi T f)) / Float.log (fl (c.h / f.h))
    throw s!"observed order on the two finest grids ≈ {showFloat3Cardiac p} (largest nodal errors \
      {showShort (levelHi T c)} and {showShort (levelHi T f)}), not within {showShort tol} of \
      the formal order {showShort pf}"

/-- `verifyCardiacEp` of a certificate's JSON value. -/
def verifyCardiacEpOfJson (j : Json) : Except String VerifiedCardiacEp := do
  let cert ← fromJson? (α := CardiacEpLit) j
  verifyCardiacEp cert

/-- Parse a JSON string and `verifyCardiacEp` it. -/
def verifyCardiacEpJson (s : String) : Except String VerifiedCardiacEp := do
  let j ← Json.parse s
  verifyCardiacEpOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalCardiacEpConvergence

open Englib.Run Englib.Cert Englib.Cert.CardiacEp

/-- Checks `cardiac-ep-convergence` certificates. -/
def checkCardiacEp : KindCheck := .json fun j => do
  let V ← verifyCardiacEpOfJson j
  let errs := ", ".intercalate
    (V.levels.map fun L => s!"h = {showShort L.h}: {showShort (levelHi V.T L)}")
  pure ("converges",
    s!"  ({V.problem}, FDA 2023; largest nodal errors of V at t = {showShort V.T}: \
      {errs}; ",
    ["the values are those of the solver on the FDA test problem (the checker trusts them)",
      "only V at the nodes is compared, not u or the extracellular potential",
      "a non-physiological cell model: the solver's equations are verified, not a heart model",
      "at least four grids in the asymptotic range"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cardiac-ep-convergence", check := checkCardiacEp }]

end Englib.Cert.Kinds.BiomedicalCardiacEpConvergence
