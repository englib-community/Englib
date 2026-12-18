/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Modes.Frequencies

/-!
# Buckling certificates: where each buckling factor lies

A `buckling` certificate can carry claims on its higher buckling factors, not only the first:

```json
"modes": [ {"mode": 1, "lo": {}, "hi": {}}, {"mode": 2, "lo": {}, "hi": {}} ]
```

Claim `{"mode": k, "lo": a, "hi": b}` says: buckling factor number `k` (1 is the lowest, repeated
factors count once each) lies in `[a, b)`. Here `K` is the stiffness matrix and `KG` the
geometric stiffness of the reference load; at the load factor `μ` the stiffness is `K − μ KG`.

The checker factorises `K − a KG` and `K − b KG` as `L D Lᵀ` with exact fractions. The number of
negative entries of `D` is the number of buckling factors below `a` (and `b`):
`ModeCount.card_buckle`. It needs `K` positive definite, `KG` symmetric and `0 < a < b`.

The higher buckling factors matter when the first shape is held back (a brace, a stiffener) or to
see how far apart the first factors are: when they are close together, the structure is more
sensitive to imperfections. These claims say nothing about how the structure behaves after it
buckles.

## Main definitions

* `Cert.buckleOk`, `Cert.VerifiedBucklingModes`, `Cert.verifyBucklingModes`.

## Main statements

* `Cert.VerifiedBucklingModes.exists_shapes` (in `Meaning`): a full set of buckling shapes exists.
* `Cert.VerifiedBucklingModes.counts` (in `Meaning`): **buckling factor number `k` lies in
  `[lo, hi)`**.

## Tags

certificate, JSON, buckling, higher modes, Sylvester, inertia
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A claim holds: at most `k − 1` buckling factors below `lo`, at least `k` below `hi`. -/
def buckleOk {n : Nat} (K B : Fin n → Fin n → Rat) (k : Nat) (lo hi : Rat) : Bool :=
  decide (1 ≤ k ∧ k ≤ n ∧ 0 < lo ∧ lo < hi) &&
    (match negCount (shiftMat K B lo) with
      | some c => decide (c + 1 ≤ k)
      | none => false) &&
    (match negCount (shiftMat K B hi) with
      | some c => decide (k ≤ c)
      | none => false)

/-! ### Buckled shapes -/

/-- How far the value of a shape is inside a window `[a, b)` of `λ`:
`γ = min (μ − a) (b − μ)`, with `μ` the Rayleigh quotient `vᵀ K v / vᵀ M v`. -/
def winGamma {n : Nat} (K M : Fin n → Fin n → Rat) (a b : Rat) (v : Fin n → Rat) : Rat :=
  min (shMu K M v - a) (b - shMu K M v)

/-- A shape claim for the pair `(K, M)` and a window `[a, b)` of `λ`: exactly `k − 1` modes
below `a` and `k` below `b` (so one mode in the window), and the leftover `w` of the shape
small enough for `MAC ≥ mac`. -/
def winShapeOk {n : Nat} (K M : Fin n → Fin n → Rat) (k : Nat) (a b : Rat) (v : Fin n → Rat)
    (mac : Rat) : Bool :=
  negCount (shiftMat K M a) == some (k - 1) && negCount (shiftMat K M b) == some k &&
    decide (1 ≤ k) && decide (0 < shQ M v) && decide (0 < winGamma K M a b v) &&
    decide (mac ≤ 1) && decide (∀ i, MatQ.mulVec M (shW K M v) i = shRhs K M v i) &&
    decide (MatQ.dot (shW K M v) (MatQ.mulVec M (shW K M v)) ≤
      (1 - mac) * winGamma K M a b v ^ 2 * shQ M v)

/-- A buckled-shape claim: `0 < lo < hi`, and `winShapeOk` for the pair `(−KG, K)` and the window
`[−1/lo, −1/hi)` of `λ`, which is the window `[lo, hi)` of buckling factors. -/
def bShapeOk {n : Nat} (K B : Fin n → Fin n → Rat) (k : Nat) (lo hi : Rat) (v : Fin n → Rat)
    (mac : Rat) : Bool :=
  decide (0 < lo ∧ lo < hi) && winShapeOk (MatQ.neg B) K k (-1 / lo) (-1 / hi) v mac

/-- A checked set of claims on the buckling factors. -/
structure VerifiedBucklingModes where
  /-- Size. -/
  n : Nat
  /-- Stiffness. -/
  K : Fin n → Fin n → Rat
  /-- Geometric stiffness of the reference load. -/
  B : Fin n → Fin n → Rat
  /-- The claims `(k, lo, hi)`. -/
  claims : List (Nat × Rat × Rat)
  /-- **Proof**: `K` is positive definite. -/
  hK : ldlOk K = true
  /-- **Proof**: `KG` is symmetric. -/
  hB : MatQ.Same (MatQ.transpose B) B
  /-- **Proof**: every claim holds. -/
  hC : ∀ c ∈ claims, buckleOk K B c.1 c.2.1 c.2.2 = true
  /-- The shape claims `(k, lo, hi, v, mac)`. -/
  shapes : List (Nat × Rat × Rat × (Fin n → Rat) × Rat)
  /-- **Proof**: `K` is symmetric. -/
  hKs : MatQ.Same (MatQ.transpose K) K
  /-- **Proof**: every shape claim holds. -/
  hS : ∀ s ∈ shapes, bShapeOk K B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true

/-- Check the `modes` claims of a raw `buckling` certificate; `none` when it has none. -/
def verifyBucklingModes (c : BucklingLit) : Except String (Option VerifiedBucklingModes) := do
  let some ms := c.modes | return none
  let n := c.K.size
  if n = 0 then throw "K: empty matrix"
  checkMatrix "K" c.K n n
  checkMatrix "KG" c.KG n n
  if ms.isEmpty then throw "modes: give at least one claim, or leave modes out"
  let K : Fin n → Fin n → Rat := fun i j => entry c.K i j
  let B : Fin n → Fin n → Rat := fun i j => entry c.KG i j
  unless ldlOk K do throw "K is not positive definite"
  unless decide (MatQ.Same (MatQ.transpose B) B) do throw "KG is not symmetric"
  unless decide (MatQ.Same (MatQ.transpose K) K) do throw "K is not symmetric"
  let mut claims : List (Nat × Rat × Rat) := []
  let mut shapes : List (Nat × Rat × Rat × (Fin n → Rat) × Rat) := []
  for m in ms, i in [0:ms.size] do
    checkVector s!"modes[{i}]" #[m.lo, m.hi] 2
    let lo := m.lo.toRat
    let hi := m.hi.toRat
    let k := m.mode
    unless decide (1 ≤ k ∧ k ≤ n) do throw s!"modes[{i}]: mode must be from 1 to {n}"
    unless decide (0 < lo ∧ lo < hi) do throw s!"modes[{i}]: need 0 < lo < hi"
    match negCount (shiftMat K B lo) with
    | none => throw s!"buckling mode {k}: K − μ KG has a zero pivot at μ = {showDec lo 6}; \
        move lo a little"
    | some c => unless decide (c + 1 ≤ k) do
        throw s!"buckling mode {k}: {c} buckling factors lie below {showDec lo 6}, so factor \
          {k} is below it"
    match negCount (shiftMat K B hi) with
    | none => throw s!"buckling mode {k}: K − μ KG has a zero pivot at μ = {showDec hi 6}; \
        move hi a little"
    | some c => unless decide (k ≤ c) do
        throw s!"buckling mode {k}: only {c} buckling factors lie below {showDec hi 6}, so \
          factor {k} is above it"
    claims := claims ++ [(k, lo, hi)]
    match m.shape, m.mac with
    | none, none => pure ()
    | some sh, some mc =>
      checkVector s!"modes[{i}].shape" sh n
      checkVector s!"modes[{i}].mac" #[mc] 1
      let v : Fin n → Rat := fun j => (sh.getD j.1 ⟨0, 1⟩).toRat
      let mac := mc.toRat
      let a := -1 / lo
      let b := -1 / hi
      unless negCount (shiftMat (MatQ.neg B) K a) == some (k - 1) do
        throw s!"buckling mode {k}: for a shape, exactly {k - 1} buckling factors must lie \
          below {showDec lo 6} (mode {k} alone in the range)"
      unless negCount (shiftMat (MatQ.neg B) K b) == some k do
        throw s!"buckling mode {k}: for a shape, exactly {k} buckling factors must lie below \
          {showDec hi 6} (mode {k} alone in the range)"
      unless decide (0 < shQ K v) do throw s!"buckling mode {k}: the shape is zero"
      unless decide (0 < winGamma (MatQ.neg B) K a b v) do
        throw s!"buckling mode {k}: the shape's buckling factor (Rayleigh quotient) is outside \
          the range"
      unless bShapeOk K B k lo hi v mac do
        throw s!"buckling mode {k}: the shape is not close enough to the true one to prove \
          MAC ≥ {showDec mac 9}"
      shapes := shapes ++ [(k, lo, hi, v, mac)]
    | _, _ => throw s!"modes[{i}]: give both shape and mac, or neither"
  if h : ldlOk K = true ∧ MatQ.Same (MatQ.transpose B) B ∧
      (∀ c ∈ claims, buckleOk K B c.1 c.2.1 c.2.2 = true) ∧
      MatQ.Same (MatQ.transpose K) K ∧
      ∀ s ∈ shapes, bShapeOk K B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true then
    return some ⟨n, K, B, claims, h.1, h.2.1, h.2.2.1, shapes, h.2.2.2.1, h.2.2.2.2⟩
  else
    throw "the check failed"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreBucklingModes

open Englib.Run Englib.Cert

/-- Checks `buckling` certificates. -/
def checkBuckling : KindCheck := .simple fun contents => do
  let V ← verifyBucklingJson contents
  let lit ← (Json.parse contents >>= fromJson? (α := BucklingLit))
  let W ← verifyBucklingModes lit
  let modes := match W with
    | some W => String.join (W.claims.map fun (c : Nat × Rat × Rat) =>
        s!"; buckling factor {c.1} lies in [{showDec c.2.1 4}, {showDecUp c.2.2 4})") ++
      String.join (W.shapes.map fun (s : Nat × Rat × Rat × (Fin W.n → Rat) × Rat) =>
        s!"; buckled shape {s.1} has MAC at least {showDec s.2.2.2.2 9} with the true one")
    | none => ""
  pure ("stable-up-to-factor",
    s!"  (stable for every load factor up to {showDec V.factor 4}{modes}{
      if V.hasTrial then s!", not stable from {showDecUp (MatQ.quad V.K V.x /
        MatQ.quad V.B V.x) 4}" else ""}{
      if V.hasSecond then s!"; at factor {showDec V.level 4} the only displacement is within {
        showDec V.limit 6}" else ""}; ",
    ["K and KG are the right model of the structure",
      "loads keep their direction (no follower loads)",
      if V.hasSecond then "the load includes the imperfections; no yielding or large rotations"
      else "imperfections and plasticity are checked separately"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "buckling", check := checkBuckling }]

end Englib.Cert.Kinds.CoreBucklingModes
