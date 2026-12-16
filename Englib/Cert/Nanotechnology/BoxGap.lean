/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.Box

/-!
# Quantum confinement gap certificates (JSON)

A `box-gap` certificate claims that an electron confined in a box (a quantum well, a quantum dot) of
size `L` has at least a given gap between two neighbouring levels, and so does any smaller box
(`Englib.Nanotechnology.Box`): level `n` has the energy `n² c / L²` with `c = h² / (8 m)`, so the
gap above level `n` is `(2n + 1) c / L²`.

```json
{ "kind": "box-gap", "constant": {...}, "size": {...}, "level": 1, "minGap": {...} }
```

Units: one energy unit; `c` in energy times length squared.

## Main definitions

* `Cert.BoxGapLit`, `Cert.VerifiedBoxGap`, `Cert.verifyBoxGapJson`.

## Main statements

* `Cert.VerifiedBoxGap.gap_ge`: **the gap is at least the claim**, and every smaller box has a
  larger one.

## Tags

certificate, JSON, particle in a box, quantum confinement, energy gap
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BoxGapLit where
  /-- Must be `"box-gap"`. -/
  kind : String
  /-- Constant `c = h² / (8 m)`. -/
  constant : RatLit
  /-- Size of the box. -/
  size : RatLit
  /-- Lower level `n`. -/
  level : Nat
  /-- Smallest gap claimed. -/
  minGap : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the gap at least the claim. -/
def BoxGapCheck (c L : ℚ) (n : ℕ) (g : ℚ) : Prop :=
  0 ≤ c ∧ 0 < L ∧ g ≤ Box.level c L (n + 1) - Box.level c L n

instance (c L : ℚ) (n : ℕ) (g : ℚ) : Decidable (BoxGapCheck c L n g) := by
  unfold BoxGapCheck; infer_instance

/-- A verified `box-gap` certificate. -/
structure VerifiedBoxGap where
  /-- Constant `c = h² / (8 m)`. -/
  c : ℚ
  /-- Size of the box. -/
  L : ℚ
  /-- Lower level `n`. -/
  n : ℕ
  /-- Smallest gap claimed. -/
  g : ℚ
  /-- **Proof** of the check. -/
  ok : BoxGapCheck c L n g

/-- **The gap is at least the claim**, `(2n + 1) c / L²`, and every smaller box has a larger one. -/
theorem VerifiedBoxGap.gap_ge (V : VerifiedBoxGap) {L' : ℚ} (h0 : 0 < L') (h : L' ≤ V.L) :
    V.g ≤ (2 * V.n + 1) * V.c / L' ^ 2 := by
  obtain ⟨hc, hL, hg⟩ := V.ok
  rw [Box.gap] at hg
  refine hg.trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ h0.le h 2)

/-- Validate a raw `box-gap` certificate. -/
def verifyBoxGap (cert : BoxGapLit) : Except String VerifiedBoxGap := do
  unless cert.kind = "box-gap" do
    throw s!"kind: expected \"box-gap\", got \"{cert.kind}\""
  checkVector "data" #[cert.constant, cert.size, cert.minGap] 3
  let c := cert.constant.toRat
  let L := cert.size.toRat
  let n := cert.level
  let g := cert.minGap.toRat
  if hok : BoxGapCheck c L n g then
    pure ⟨c, L, n, g, hok⟩
  else
    unless decide (0 ≤ c) do throw "constant: must not be negative"
    unless decide (0 < L) do throw "size: must be positive"
    throw s!"gap: {showShort (Box.level c L (n + 1) - Box.level c L n)}, less than the \
      {showShort g} claimed. A smaller box widens it"

/-- Parse a JSON string and `verifyBoxGap` it. -/
def verifyBoxGapJson (s : String) : Except String VerifiedBoxGap := do
  let j ← Json.parse s
  let cert ← fromJson? (α := BoxGapLit) j
  verifyBoxGap cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyBoxGap

open Englib.Run Englib.Cert

/-- Checks `box-gap` certificates. -/
def checkBoxGap : KindCheck := .simple fun contents => do
  let V ← verifyBoxGapJson contents
  pure ("gap-ok",
    s!"  (gap {showShort (Box.level V.c V.L (V.n + 1) - Box.level V.c V.L V.n)}; ",
    ["an infinitely deep box: finite barriers lower the levels",
      "the effective mass of the material in c"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "box-gap", check := checkBoxGap }]

end Englib.Cert.Kinds.NanotechnologyBoxGap
