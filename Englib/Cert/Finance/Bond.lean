/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Bond

/-!
# Bond price certificates (JSON)

A `bond-price` certificate claims that a bond is worth at least a given price at a yield, and at
any lower yield (`Englib.Finance.Bond`): the coupons `c` each year and the face value `F` at the
end, discounted at the yield `y`: `Σ c / (1 + y)ᵏ + F / (1 + y)ⁿ`.

```json
{ "kind": "bond-price", "coupon": {...}, "face": {...}, "yield": {...}, "years": 1, "minPrice":
  {...} }
```

Units: one currency for the coupon, the face value and the price; the yield is a fraction a
year; the years a whole number.

## Main definitions

* `Cert.BondLit`, `Cert.VerifiedBond`, `Cert.verifyBondJson`.

## Main statements

* `Cert.VerifiedBond.price_ge`: **the bond is worth at least the price claimed**, at the
  yield and any lower one.

## Tags

certificate, JSON, bond, yield, present value
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BondLit where
  /-- Must be `"bond-price"`. -/
  kind : String
  /-- Coupon paid each year. -/
  coupon : RatLit
  /-- Face value repaid at the end. -/
  face : RatLit
  /-- Yield (a fraction a year). -/
  yield : RatLit
  /-- Years to maturity. -/
  years : Nat
  /-- Smallest price claimed. -/
  minPrice : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: coupon and face not negative, a yield above −1, and the price at least the
claim. -/
def BondCheck (cp : ℚ) (F : ℚ) (y : ℚ) (n : ℕ) (P : ℚ) : Prop :=
  0 ≤ cp ∧ 0 ≤ F ∧ 0 < 1 + y ∧ P ≤ Bond.price cp F y n

instance (cp : ℚ) (F : ℚ) (y : ℚ) (n : ℕ) (P : ℚ) : Decidable (BondCheck cp F y n P) := by
  unfold BondCheck; infer_instance

/-- A verified `bond-price` certificate. -/
structure VerifiedBond where
  /-- Coupon paid each year. -/
  cp : ℚ
  /-- Face value repaid at the end. -/
  F : ℚ
  /-- Yield (a fraction a year). -/
  y : ℚ
  /-- Years to maturity. -/
  n : ℕ
  /-- Smallest price claimed. -/
  P : ℚ
  /-- **Proof** of the check. -/
  ok : BondCheck cp F y n P

/-- **The bond is worth at least the price claimed**, at the yield and any lower one above −1. -/
theorem VerifiedBond.price_ge (V : VerifiedBond) {y' : ℚ} (hy : 0 < 1 + y') (h : y' ≤ V.y) :
    V.P ≤ Bond.price V.cp V.F y' V.n :=
  V.ok.2.2.2.trans (Bond.price_anti V.ok.1 V.ok.2.1 hy h V.n)

/-- Validate a raw `bond-price` certificate. -/
def verifyBond (c : BondLit) : Except String VerifiedBond := do
  unless c.kind = "bond-price" do
    throw s!"kind: expected \"bond-price\", got \"{c.kind}\""
  checkVector "data" #[c.coupon, c.face, c.yield, c.minPrice] 4
  let cp := c.coupon.toRat
  let F := c.face.toRat
  let y := c.yield.toRat
  let n := c.years
  let P := c.minPrice.toRat
  if h : BondCheck cp F y n P then
    pure ⟨cp, F, y, n, P, h⟩
  else
    unless decide (0 ≤ cp ∧ 0 ≤ F) do throw "coupon, face: must not be negative"
    unless decide (0 < 1 + y) do throw "yield: must be above -1"
    let got := Bond.price cp F y n
    throw s!"price: at a yield of {showShort (y * 100)}% the bond is worth {showShort got}, less \
      than the {showShort P} claimed{beyondText got P}. Higher yields give lower prices"

/-- Parse a JSON string and `verifyBond` it. -/
def verifyBondJson (s : String) : Except String VerifiedBond := do
  let j ← Json.parse s
  let c ← fromJson? (α := BondLit) j
  verifyBond c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceBond

open Englib.Run Englib.Cert

/-- Checks `bond-price` certificates. -/
def checkBond : KindCheck := .simple fun contents => do
  let V ← verifyBondJson contents
  pure ("price-ok",
    s!"  (worth {showShort (Bond.price V.cp V.F V.y V.n)} at " ++
      s!"{showShort (V.y * 100)}%; ",
    ["coupons once a year; no default, no taxes, no fees",
      "a flat yield for every maturity"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "bond-price", check := checkBond }]

end Englib.Cert.Kinds.FinanceBond
