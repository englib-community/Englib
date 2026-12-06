/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Manufacturing.DimensionChain
import Mathlib.Basic.Real.Basic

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

open Lean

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
      throw s!"reference {r.id}: does not add up. The dimensions give {showDec got 6}{u} from \
        \"{r.«from»}\" to \"{r.«to»}\", the reference says {showDec v 6}{u}"
  for r in reqs, (a, b, lo, hi) in reqL do
    let gl := C.lowGap a b
    let gh := C.highGap a b
    unless decide (lo ≤ gl ∧ gh ≤ hi) do
      throw s!"requirement {r.id}: not met in the worst case. From \"{r.«from»}\" to \
        \"{r.«to»}\", the dimensions allow {showDec gl 6}{u} to {showDec gh 6}{u}; the limit is \
        {showDec lo 6}{u} to {showDec hi 6}{u}. A part with every dimension within its \
        tolerance can break it"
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
