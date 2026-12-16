/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.DimensionChain
public import Mathlib.Basic.Real.Basic

/-!
# Dimension-chain certificates (JSON)

A `dimension-chain` certificate lists the dimensions of a part or a plan along one direction,
as exported from a drawing or a CAD model (never the drawing itself). The checker proves that
every feature is placed exactly once, that the reference dimensions add up, and that the
worst-case stack-up stays within each limit.

```json
{ "kind": "dimension-chain", "unit": "mm", "direction": "x",
  "features": ["left end", "shoulder", "groove", "right end"],
  "dimensions": [{"id": "d1", "from": "left end", "to": "shoulder",
                  "nominal": {"num": 40, "den": 1}, "lower": {"num": -1, "den": 10},
                  "upper": {"num": 1, "den": 10}}],
  "references": [{"id": "L", "from": "left end", "to": "right end", "nominal": {...}}],
  "requirements": [{"id": "gap", "from": "shoulder", "to": "groove", "min": {...},
                    "max": {...}}] }
```

The first feature is the datum. A dimension from `A` to `B` with nominal `d` means: the position
of `B` minus the position of `A` is `d` (so `d` may be negative), within `d + lower` and
`d + upper`.

## Main definitions

* `Cert.DimChainLit`, `Cert.VerifiedDimChain`, `Cert.verifyDimChainJson`.

## Main statements

* `Cert.VerifiedDimChain.placed`, `Cert.VerifiedDimChain.consistent`: every feature is placed,
  and no dimension repeats another.
* `Cert.VerifiedDimChain.reference_closes`: the reference dimensions add up.
* `Cert.VerifiedDimChain.requirement_holds`: the worst-case stack-up meets each limit.

## Tags

certificate, JSON, dimensioning, tolerance stack-up, drawing check
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A toleranced dimension (untrusted). -/
structure DimLit where
  /-- A name, for messages (`"d3"`). -/
  id : String
  /-- The feature it is measured from. -/
  «from» : String
  /-- The feature it is measured to. -/
  «to» : String
  /-- The nominal value: position of `to` minus position of `from`. -/
  nominal : RatLit
  /-- The lower deviation (usually negative or zero). -/
  lower : RatLit
  /-- The upper deviation (usually positive or zero). -/
  upper : RatLit
  deriving FromJson, ToJson, Inhabited

/-- A reference dimension: shown for information, with no tolerance (untrusted). -/
structure RefDimLit where
  /-- A name, for messages. -/
  id : String
  /-- The feature it is measured from. -/
  «from» : String
  /-- The feature it is measured to. -/
  «to» : String
  /-- The value shown. -/
  nominal : RatLit
  deriving FromJson, ToJson

/-- A limit on the distance between two features (untrusted): a gap, a clearance, a wall. -/
structure DimReqLit where
  /-- A name, for messages. -/
  id : String
  /-- The feature it is measured from. -/
  «from» : String
  /-- The feature it is measured to. -/
  «to» : String
  /-- The smallest allowed value of position of `to` minus position of `from`. -/
  min : RatLit
  /-- The largest allowed value. -/
  max : RatLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure DimChainLit where
  /-- Must be `"dimension-chain"`. -/
  kind : String
  /-- The length unit, for messages only (`"mm"`). -/
  unit : Option String := none
  /-- The direction, for messages only (`"x"`). -/
  direction : Option String := none
  /-- Where the data came from (file, layer, view), for the record only. -/
  source : Option String := none
  /-- The features (faces, edges, hole centres); the first one is the datum. -/
  features : Array String
  /-- The toleranced dimensions. -/
  dimensions : Array DimLit
  /-- The reference dimensions (none if left out). -/
  references : Option (Array RefDimLit) := none
  /-- The limits to check by worst-case stack-up (none if left out). -/
  requirements : Option (Array DimReqLit) := none
  deriving FromJson, ToJson

/-- A checked certificate. Features are numbered in the order they are placed from the datum
(`names` gives each number's name). -/
structure VerifiedDimChain where
  /-- The chain, numbered from the datum. -/
  C : DimChain.Chain
  /-- The name of each feature. -/
  names : Array String
  /-- The reference dimensions: from, to, value. -/
  refs : List (ℕ × ℕ × ℚ)
  /-- The limits: from, to, smallest, largest. -/
  reqs : List (ℕ × ℕ × ℚ × ℚ)
  /-- **Proof**: the shape check. -/
  tree : C.treeOk = true
  /-- **Proof**: the reference dimensions add up. -/
  refOk : refs.all (fun r => decide (r.1 < C.n ∧ r.2.1 < C.n ∧
    C.pos (fun i => (C.dim i).nom) r.2.1 - C.pos (fun i => (C.dim i).nom) r.1 = r.2.2)) = true
  /-- **Proof**: the worst cases meet the limits. -/
  reqOk : reqs.all (fun r => decide (r.1 < C.n ∧ r.2.1 < C.n ∧
    r.2.2.1 ≤ C.lowGap r.1 r.2.1 ∧ C.highGap r.1 r.2.1 ≤ r.2.2.2)) = true

namespace VerifiedDimChain

variable (V : VerifiedDimChain)

/-- **No missing dimension**: two sets of positions (in mm, say, real numbers) that agree with
the same values of the dimensions and at the datum agree at every feature. -/
theorem placed {v q q' : ℕ → ℝ} (hq : V.C.Sat v q) (hq' : V.C.Sat v q') (h0 : q 0 = q' 0) :
    ∀ k < V.C.n, q k = q' k :=
  DimChain.Chain.placed V.tree hq hq' h0

/-- **No redundant dimension**: whatever values the dimensions take, positions of the features
agree with all of them. So two dimensions never fix the same thing twice. -/
theorem consistent (v : ℕ → ℝ) : ∃ q : ℕ → ℝ, q 0 = 0 ∧ V.C.Sat v q :=
  DimChain.Chain.consistent V.tree v

/-- **The reference dimensions add up**: with every dimension at its nominal value, each
reference dimension has the value shown. -/
theorem reference_closes {r : ℕ × ℕ × ℚ} (hr : r ∈ V.refs) {q : ℕ → ℝ}
    (hq : V.C.Sat (fun i => ((V.C.dim i).nom : ℝ)) q) : q r.2.1 - q r.1 = r.2.2 := by
  have h := of_decide_eq_true (List.all_eq_true.1 V.refOk r hr)
  exact DimChain.Chain.reference_closes V.tree h.1 h.2.1 h.2.2 hq

/-- **The worst-case stack-up meets each limit**: if every dimension is within its tolerance,
the distance from `from` to `to` lies within `[min, max]`. -/
theorem requirement_holds {r : ℕ × ℕ × ℚ × ℚ} (hr : r ∈ V.reqs) {v q : ℕ → ℝ}
    (hv : V.C.InTol v) (hq : V.C.Sat v q) :
    (r.2.2.1 : ℝ) ≤ q r.2.1 - q r.1 ∧ q r.2.1 - q r.1 ≤ r.2.2.2 := by
  have h := of_decide_eq_true (List.all_eq_true.1 V.reqOk r hr)
  have g := DimChain.Chain.gap_within V.tree hv hq h.1 h.2.1
  have l1 : (r.2.2.1 : ℝ) ≤ (V.C.lowGap r.1 r.2.1 : ℝ) := by exact_mod_cast h.2.2.1
  have l2 : (V.C.highGap r.1 r.2.1 : ℝ) ≤ r.2.2.2 := by exact_mod_cast h.2.2.2
  exact ⟨l1.trans g.1, g.2.trans l2⟩

end VerifiedDimChain

/-- A deviation with its sign: `+0.1`, `-0.1`, `+0`. -/
def showDev (q : ℚ) : String := if 0 ≤ q then s!"+{showShort q}" else showShort q

/-- What would make a requirement from feature `a` to feature `b` pass, computed exactly: the
dimensions that set this distance, and a change of the deviations of one of them (only the side
that falls short) that passes. `ids` names the dimensions in chain order, `u` is the unit text.
-/
def chainFix (C : DimChain.Chain) (ids : Array String) (u : String) (a b : ℕ) (lo hi : ℚ) :
    String := Id.run do
  let needLow := max 0 (lo - C.lowGap a b)     -- how much the shortest distance must grow
  let needHigh := max 0 (C.highGap a b - hi)   -- how much the longest distance must shrink
  let mut used : List String := []
  let mut best : Option (ℚ × String) := none
  for j in List.range (C.n - 1) do
    let c := C.coef b j - C.coef a j
    if c = 0 then continue
    let d := C.dim j
    let id := ids.getD j s!"{j}"
    let now := s!"{showShort d.nom} {showDev d.lo}/{showDev d.hi}{u}"
    used := used ++ [s!"{id} ({now})"]
    -- a longer dimension (c > 0) lengthens the distance; a shorter one (c < 0) shortens it
    let (lo', hi') := if 0 < c then (d.lo + needLow, d.hi - needHigh)
      else (d.lo + needHigh, d.hi - needLow)
    if hi' < lo' then continue
    let C' : DimChain.Chain := ⟨C.n, fun i => if i = j then { d with lo := lo', hi := hi' }
      else C.dim i⟩
    unless lo ≤ C'.lowGap a b && C'.highGap a b ≤ hi do continue
    let width := d.hi - d.lo
    if best.all (·.1 < width) then
      best := some (width, s!"make {id} {showShort d.nom} {showDev lo'}/{showDev hi'}{u} \
        (now {now})")
  let usedText := if used.isEmpty then "" else
    s!" The dimensions that set this distance: {", ".intercalate used}."
  let fixText := match best with
    | some (_, t) => s!" Fix with one dimension: {t}."
    | none => " No single dimension can fix it: tighten several, or change a nominal value."
  return usedText ++ fixText

/-- Validate a raw `dimension-chain` certificate. -/
def verifyDimChain (c : DimChainLit) : Except String VerifiedDimChain := do
  unless c.kind = "dimension-chain" do
    throw s!"kind: expected \"dimension-chain\", got \"{c.kind}\""
  let u := match c.unit with | some u => s!" {u}" | none => ""
  let n := c.features.size
  if n = 0 then throw "features: need at least one feature (the datum)"
  for f in c.features, i in [0:n] do
    if (c.features.extract 0 i).contains f then throw s!"features: \"{f}\" is listed twice"
  let idx (what nm : String) : Except String ℕ :=
    match c.features.idxOf? nm with
    | some i => pure i
    | none => throw s!"{what}: there is no feature \"{nm}\""
  let refs := c.references.getD #[]
  let reqs := c.requirements.getD #[]
  for d in c.dimensions do
    checkVector s!"dimension {d.id}" #[d.nominal, d.lower, d.upper] 3
  for d in refs do checkVector s!"reference {d.id}" #[d.nominal] 1
  for d in reqs do checkVector s!"requirement {d.id}" #[d.min, d.max] 2
  -- Ends of each dimension, as feature numbers in the certificate's order.
  let ends ← c.dimensions.mapM fun d => do
    let a ← idx s!"dimension {d.id}" d.«from»
    let b ← idx s!"dimension {d.id}" d.«to»
    if a = b then throw s!"dimension {d.id}: from and to are the same feature"
    unless decide (d.lower.toRat ≤ d.upper.toRat) do
      throw s!"dimension {d.id}: the lower deviation is above the upper one"
    pure (a, b)
  -- Place the features from the datum, one dimension at a time.
  let mut placedBy : Array (Option ℕ) := (Array.replicate n none).set! 0 (some n)
  let mut order : Array ℕ := #[0]           -- features in the order they are placed
  let mut dimOrder : Array ℕ := #[]          -- the dimension that placed each of them
  let mut used : Array Bool := Array.replicate c.dimensions.size false
  let mut changed := true
  while changed do
    changed := false
    for j in [0:c.dimensions.size] do
      if used[j]! then continue
      let (a, b) := ends[j]!
      let pa := placedBy[a]!.isSome
      let pb := placedBy[b]!.isSome
      if pa && pb then
        let d := c.dimensions[j]!
        throw s!"dimension {d.id}: redundant. \"{d.«from»}\" and \"{d.«to»}\" are both placed by \
          other dimensions already, so this one fixes something twice. Remove it, or list it \
          under references (no tolerance)"
      if pa || pb then
        let new := if pa then b else a
        placedBy := placedBy.set! new (some j)
        order := order.push new
        dimOrder := dimOrder.push j
        used := used.set! j true
        changed := true
  for f in c.features, i in [0:n] do
    if placedBy[i]!.isNone then
      throw s!"feature \"{f}\": missing dimension. No chain of dimensions places it from the \
        datum \"{c.features[0]!}\""
  for j in [0:c.dimensions.size] do
    unless used[j]! do
      throw s!"dimension {c.dimensions[j]!.id}: it joins no placed feature"
  -- Renumber: feature `order[k]` becomes `k`.
  let mut num : Array ℕ := Array.replicate n 0
  for k in [0:n] do num := num.set! order[k]! k
  let dims : Array DimChain.Dim := dimOrder.map fun j =>
    let d := c.dimensions[j]!
    let (a, b) := ends[j]!
    ⟨num[a]!, num[b]!, d.nominal.toRat, d.lower.toRat, d.upper.toRat⟩
  let C : DimChain.Chain := ⟨n, fun i => dims.getD i ⟨0, 0, 0, 0, 0⟩⟩
  let names := order.map fun k => c.features[k]!
  let dimIds : Array String := dimOrder.map fun j => c.dimensions[j]!.id
  let refL ← refs.toList.mapM fun r => do
    pure (num[← idx s!"reference {r.id}" r.«from»]!, num[← idx s!"reference {r.id}" r.«to»]!,
      r.nominal.toRat)
  let reqL ← reqs.toList.mapM fun r => do
    pure (num[← idx s!"requirement {r.id}" r.«from»]!, num[← idx s!"requirement {r.id}" r.«to»]!,
      r.min.toRat, r.max.toRat)
  let nomPos := C.pos (fun i => (C.dim i).nom)
  for r in refs, (a, b, v) in refL do
    let got := nomPos b - nomPos a
    unless decide (got = v) do
      throw s!"reference {r.id}: does not add up. The dimensions give {showShort got}{u} from \
        \"{r.«from»}\" to \"{r.«to»}\", the reference says {showShort v}{u}"
  for r in reqs, (a, b, lo, hi) in reqL do
    let gl := C.lowGap a b
    let gh := C.highGap a b
    unless decide (lo ≤ gl ∧ gh ≤ hi) do
      throw s!"requirement {r.id}: not met in the worst case. From \"{r.«from»}\" to \
        \"{r.«to»}\", the dimensions allow {showShort gl}{u} to {showShort gh}{u}; the limit is \
        {showShort lo}{u} to {showShort hi}{u}. A part with every dimension within its \
        tolerance can break it.{chainFix C dimIds u a b lo hi}"
  if h : C.treeOk = true ∧
      refL.all (fun r => decide (r.1 < C.n ∧ r.2.1 < C.n ∧
        C.pos (fun i => (C.dim i).nom) r.2.1 - C.pos (fun i => (C.dim i).nom) r.1 = r.2.2)) =
        true ∧
      reqL.all (fun r => decide (r.1 < C.n ∧ r.2.1 < C.n ∧
        r.2.2.1 ≤ C.lowGap r.1 r.2.1 ∧ C.highGap r.1 r.2.1 ≤ r.2.2.2)) = true then
    pure ⟨C, names, refL, reqL, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyDimChain` it. -/
def verifyDimChainJson (s : String) : Except String VerifiedDimChain := do
  let j ← Json.parse s
  let c ← fromJson? (α := DimChainLit) j
  verifyDimChain c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingDimensionChain

open Englib.Run Englib.Cert

/-- Checks `dimension-chain` certificates. -/
def checkDimensionChain : KindCheck := .custom fun kind contents report => do
  match verifyDimChainJson contents with
  | .ok V =>
    let evidence := ["the features and dimensions were read correctly from the drawing or \
        model (the extraction step)",
      "the limits (requirements) are the right ones for what the part must do",
      "only one direction: angles, form and position tolerances and statistical stack-up \
        are not checked",
      "the part is made within its tolerances (inspection)"]
    report true [("kind", kind), ("verdict", "dimensioned"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.C.n} features, each placed exactly once from the datum; " ++
        s!"{V.refs.length} reference dimensions add up; {V.reqs.length} limits met in the " ++
        s!"worst case; evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dimension-chain", check := checkDimensionChain }]

end Englib.Cert.Kinds.ManufacturingDimensionChain
