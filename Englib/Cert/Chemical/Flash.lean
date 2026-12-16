/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.Flash

/-!
# Flash certificates (JSON)

A `flash` certificate claims that the share of vapour of a mixture lies in a bracket.

```json
{ "kind": "flash", "z": [{}], "k": [{}], "lo": {}, "hi": {} }
```

## Main definitions

* `Cert.FlashLit`, `Cert.VerifiedFlash`, `Cert.verifyFlashJson`.

## Main statements

* `Cert.VerifiedFlash.share_mem`, `exists_split`: what is proved.

## Implementation notes

The numbers `k` belong to one temperature and one pressure.

## Tags

certificate, JSON, separation, Rachford-Rice
-/

@[expose] public section

open Englib.Run Finset

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FlashLit where
  /-- Must be `"flash"`. -/
  kind : String
  /-- Fractions of the feed. -/
  z : Array RatLit
  /-- Equilibrium numbers. -/
  k : Array RatLit
  /-- Lower end. -/
  lo : RatLit
  /-- Upper end. -/
  hi : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified flash certificate. -/
structure VerifiedFlash where
  /-- Number of substances. -/
  n : ℕ
  /-- The feed. -/
  feed : Flash.Feed n
  /-- **Proof** of the check. -/
  ok : feed.Check

/-- **Every split lies in the bracket.** -/
theorem VerifiedFlash.share_mem (V : VerifiedFlash) {x y : Fin V.n → ℝ} {v : ℝ}
    (hs : Flash.IsSplit (fun i => (V.feed.z i : ℝ)) (fun i => (V.feed.k i : ℝ)) x y v) :
    (V.feed.lo : ℝ) ≤ v ∧ v ≤ V.feed.hi := Flash.Feed.share_mem V.ok hs

/-- **There is a split.** -/
theorem VerifiedFlash.exists_split (V : VerifiedFlash) : ∃ v x y,
    Flash.IsSplit (fun i => (V.feed.z i : ℝ)) (fun i => (V.feed.k i : ℝ)) x y v :=
  Flash.Feed.exists_split V.ok

/-- Validate a raw `flash` certificate. -/
def verifyFlash (c : FlashLit) : Except String VerifiedFlash := do
  unless c.kind = "flash" do throw s!"kind: expected \"flash\", got \"{c.kind}\""
  let n := c.z.size
  checkVector "z" c.z n
  checkVector "k" c.k n
  checkVector "bracket" #[c.lo, c.hi] 2
  let f : Flash.Feed n := ⟨fun i => vecEntry c.z i, fun i => vecEntry c.k i, c.lo.toRat,
    c.hi.toRat⟩
  if h : f.Check then pure ⟨n, f, h⟩
  else
    unless decide (∀ i, 0 ≤ f.z i ∧ 0 < f.k i) do throw "data: a value has the wrong sign"
    unless decide (∑ i, f.z i = 1) do throw "z: the fractions do not sum to one"
    unless decide (0 ≤ f.lo ∧ f.lo ≤ f.hi ∧ f.hi ≤ 1) do throw "the bracket is not within [0, 1]"
    if Flash.residual f.z f.k f.lo < 0 then throw "the share of vapour is below the bracket"
    if 0 < Flash.residual f.z f.k f.hi then throw "the share of vapour is above the bracket"
    throw "nothing separates: k is 1 for every substance that is present"

/-- Parse a JSON string and `verifyFlash` it. -/
def verifyFlashJson (s : String) : Except String VerifiedFlash := do
  let j ← Json.parse s
  let c ← fromJson? (α := FlashLit) j
  verifyFlash c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalFlash

open Englib.Run Englib.Cert

/-- Checks `flash` certificates. -/
def checkFlash : KindCheck := .custom fun kind contents report => do
  match verifyFlashJson contents with
  | .ok V =>
    let evidence := ["equilibrium numbers at this temperature and pressure"]
    report true [("kind", kind), ("verdict", "share-in-bracket"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (share of vapour in [{V.feed.lo}, {V.feed.hi}]; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "flash", check := checkFlash }]

end Englib.Cert.Kinds.ChemicalFlash
