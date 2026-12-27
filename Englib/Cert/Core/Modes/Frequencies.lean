/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Modes

/-!
# Certificates: where each natural frequency lies

```json
{ "kind": "mode-frequencies",
  "K": [[...]], "M": [[...]],
  "modes": [ {"mode": 1, "lo": 3.9, "hi": 4}, ... ] }
```

`K` (symmetric) is the stiffness matrix and `M` the mass matrix, in consistent units. Each entry
of `modes` claims that the natural frequency number `mode` (1 is the lowest, counted with
repeats) lies between `lo` and `hi` hertz.

The checker proves each claim with exact fractions, without computing a frequency. It factors
`K − σ M = L D Lᵀ` at `σ` just above `lo` and just below `hi` (in `λ = (2π f)²`, with `π`
bounded by `3.141592 < π < 3.141593`), and counts the negative entries of `D`. That count is the
number of frequencies below `σ` (`ModeCount.card_below`). So "at most `mode − 1` below `lo`" and
"at least `mode` below `hi`" place frequency number `mode` in `[lo, hi)`.

## Main definitions

* `Cert.ModeFrequenciesLit`, `Cert.VerifiedModeFrequencies`, `Cert.verifyModeFrequenciesJson`.

## Main statements

* `Cert.VerifiedModeFrequencies.exists_modes`: a full set of modes exists.
* `Cert.VerifiedModeFrequencies.counts`: **in every full set of modes, at most `mode − 1`
  frequencies are below `lo` and at least `mode` are below `hi`**.

## Tags

certificate, JSON, vibration, natural frequency, eigenvalue, Sylvester, inertia, LDL
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- One claim: frequency number `mode` lies in `[lo, hi)` hertz. -/
structure ModeClaimLit where
  /-- The number of the frequency, from 1 (the lowest). -/
  mode : Nat
  /-- Low end (hertz). -/
  lo : RatLit
  /-- High end (hertz). -/
  hi : RatLit
  /-- A computed mode shape for this mode (optional). -/
  shape : Option (Array RatLit) := none
  /-- The claimed lowest MAC between `shape` and the true mode (needed with `shape`). -/
  mac : Option RatLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure ModeFrequenciesLit where
  /-- Must be `"mode-frequencies"`. -/
  kind : String
  /-- Stiffness matrix (symmetric). -/
  K : Array (Array RatLit)
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- The claims. -/
  modes : Array ModeClaimLit
  deriving FromJson, ToJson

/-- The factorisation of `A` computed here, as functions. -/
def ldlOf {n : Nat} (A : Fin n → Fin n → Rat) : (Fin n → Fin n → Rat) × (Fin n → Rat) :=
  let (l, d) := ldlCompute n fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  (fun i j => (l.getD i #[]).getD j 0, fun i => d.getD i 0)

/-- `A = L D Lᵀ` exactly, `L` lower triangular with ones on its diagonal, no zero in `D`. -/
def signedOk {n : Nat} (A L : Fin n → Fin n → Rat) (D : Fin n → Rat) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (A i j = MatQ.ldl L D i j) && (!decide (i < j) || decide (L i j = 0)) &&
      (!decide (i = j) || decide (L i j = 1)) && decide (D i ≠ 0)

/-- The number of frequencies below `σ`, if `K − σ M` has an exact factorisation with no zero
pivot: the number of negative pivots. -/
def negCount {n : Nat} (A : Fin n → Fin n → Rat) : Option Nat :=
  let p := ldlOf A
  if signedOk A p.1 p.2 then some ((List.finRange n).countP fun i => decide (p.2 i < 0))
  else none

/-- The `λ` just above `lo` (hertz): `(2 piHi lo)²`. -/
def lamLo (lo : Rat) : Rat := (2 * Modes.piHi * lo) ^ 2

/-- The `λ` just below `hi` (hertz): `(2 piLo hi)²`. -/
def lamHi (hi : Rat) : Rat := (2 * Modes.piLo * hi) ^ 2

/-- A claim holds: at most `k − 1` frequencies below `lo`, at least `k` below `hi`. -/
def claimOk {n : Nat} (K M : Fin n → Fin n → Rat) (k : Nat) (lo hi : Rat) : Bool :=
  decide (1 ≤ k ∧ k ≤ n ∧ 0 ≤ lo ∧ lo < hi) &&
    (match negCount (shiftMat K M (lamLo lo)) with
      | some c => decide (c + 1 ≤ k)
      | none => false) &&
    (match negCount (shiftMat K M (lamHi hi)) with
      | some c => decide (k ≤ c)
      | none => false)

/-- Solve `L D Lᵀ w = r` by substitution, with `L` lower triangular with ones on its diagonal.
The answer is not trusted: `shapeOk` checks `M w = r` exactly. -/
def ldlSolve {n : Nat} (L : Fin n → Fin n → Rat) (D : Fin n → Rat) (r : Fin n → Rat) :
    Fin n → Rat := Id.run do
  let get := fun (i j : Nat) => if h : i < n ∧ j < n then L ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  let mut z : Array Rat := Array.replicate n 0
  for i in [0:n] do
    let mut t := if h : i < n then r ⟨i, h⟩ else 0
    for j in [0:i] do
      t := t - get i j * z[j]!
    z := z.set! i t
  let mut w : Array Rat := Array.replicate n 0
  for ii in [0:n] do
    let i := n - 1 - ii
    let d := if h : i < n then D ⟨i, h⟩ else 1
    let mut t := z[i]! / d
    for j in [i + 1:n] do
      t := t - get j i * w[j]!
    w := w.set! i t
  return fun i => w[i.1]!

/-- `q = vᵀ M v`. -/
def shQ {n : Nat} (M : Fin n → Fin n → Rat) (v : Fin n → Rat) : Rat :=
  MatQ.dot v (MatQ.mulVec M v)

/-- The value of the shape, `μ = vᵀ K v / vᵀ M v` (the Rayleigh quotient). -/
def shMu {n : Nat} (K M : Fin n → Fin n → Rat) (v : Fin n → Rat) : Rat :=
  MatQ.dot v (MatQ.mulVec K v) / shQ M v

/-- The right-hand side `K v − μ M v` of the leftover's equation. -/
def shRhs {n : Nat} (K M : Fin n → Fin n → Rat) (v : Fin n → Rat) : Fin n → Rat :=
  fun i => MatQ.mulVec K v i - shMu K M v * MatQ.mulVec M v i

/-- The leftover `w`, meant to solve `M w = K v − μ M v` (checked by `shapeOk`). -/
def shW {n : Nat} (K M : Fin n → Fin n → Rat) (v : Fin n → Rat) : Fin n → Rat :=
  ldlSolve (ldlOf M).1 (ldlOf M).2 (shRhs K M v)

/-- How far `μ` is inside the window `[a, b)`: `γ = min (μ − a) (b − μ)`. -/
def shGamma {n : Nat} (K M : Fin n → Fin n → Rat) (lo hi : Rat) (v : Fin n → Rat) : Rat :=
  min (shMu K M v - lamLo lo) (lamHi hi - shMu K M v)

/-- A shape claim holds: exactly `k − 1` modes below the window and `k` below its top (so mode `k`
is alone in it), and the leftover is small enough for `MAC ≥ mac`. -/
def shapeOk {n : Nat} (K M : Fin n → Fin n → Rat) (k : Nat) (lo hi : Rat) (v : Fin n → Rat)
    (mac : Rat) : Bool :=
  negCount (shiftMat K M (lamLo lo)) == some (k - 1) &&
    negCount (shiftMat K M (lamHi hi)) == some k &&
    decide (1 ≤ k) && decide (0 < shQ M v) && decide (0 < shGamma K M lo hi v) &&
    decide (mac ≤ 1) && decide (∀ i, MatQ.mulVec M (shW K M v) i = shRhs K M v i) &&
    decide (MatQ.dot (shW K M v) (MatQ.mulVec M (shW K M v)) ≤
      (1 - mac) * shGamma K M lo hi v ^ 2 * shQ M v)

/-- A checked certificate. -/
structure VerifiedModeFrequencies where
  /-- Size. -/
  n : Nat
  /-- Stiffness. -/
  K : Fin n → Fin n → Rat
  /-- Mass. -/
  M : Fin n → Fin n → Rat
  /-- The claims `(mode, lo, hi)`. -/
  claims : List (Nat × Rat × Rat)
  /-- **Proof**: `K` is symmetric. -/
  hK : MatQ.Same (MatQ.transpose K) K
  /-- **Proof**: `M` is positive definite (exact factorisation). -/
  hM : ldlOk M = true
  /-- **Proof**: every claim holds. -/
  hC : ∀ c ∈ claims, claimOk K M c.1 c.2.1 c.2.2 = true
  /-- The shape claims `(mode, lo, hi, shape, mac)`. -/
  shapes : List (Nat × Rat × Rat × (Fin n → Rat) × Rat)
  /-- **Proof**: `M` is symmetric. -/
  hMs : MatQ.Same (MatQ.transpose M) M
  /-- **Proof**: every shape claim holds. -/
  hS : ∀ s ∈ shapes, shapeOk K M s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true
  /-- **Proof** that no mode is unstable (`steadyOk`), when no claim is about mode 1: a claim about
  mode 1 already shows it. -/
  hSteady : (claims.any fun c => c.1 == 1) = false → steadyOk K M = true

/-- Validate a raw `mode-frequencies` certificate. -/
def verifyModeFrequencies (c : ModeFrequenciesLit) : Except String VerifiedModeFrequencies := do
  unless c.kind = "mode-frequencies" do
    throw s!"kind: expected \"mode-frequencies\", got \"{c.kind}\""
  let n := c.K.size
  if n = 0 then throw "K: empty matrix"
  checkMatrix "K" c.K n n
  checkMatrix "M" c.M n n
  let K : Fin n → Fin n → Rat := fun i j => entry c.K i j
  let M : Fin n → Fin n → Rat := fun i j => entry c.M i j
  unless decide (MatQ.Same (MatQ.transpose K) K) do throw "K is not symmetric"
  unless ldlOk M do throw "M is not positive definite (every mass matrix must be)"
  if c.modes.isEmpty then throw "modes: give at least one claim"
  unless decide (MatQ.Same (MatQ.transpose M) M) do throw "M is not symmetric"
  let mut claims : List (Nat × Rat × Rat) := []
  let mut shapes : List (Nat × Rat × Rat × (Fin n → Rat) × Rat) := []
  for m in c.modes, i in [0:c.modes.size] do
    checkVector s!"modes[{i}]" #[m.lo, m.hi] 2
    let lo := m.lo.toRat
    let hi := m.hi.toRat
    let k := m.mode
    unless decide (1 ≤ k ∧ k ≤ n) do throw s!"modes[{i}]: mode must be from 1 to {n}"
    unless decide (0 ≤ lo ∧ lo < hi) do throw s!"modes[{i}]: need 0 ≤ lo < hi"
    match negCount (shiftMat K M (lamLo lo)) with
    | none => throw s!"mode {k}: K − σM has a zero pivot near {showDec lo 6} Hz; move lo a little"
    | some c => unless decide (c + 1 ≤ k) do
        throw s!"mode {k}: {c} frequencies lie below {showDec lo 6} Hz, so frequency {k} is \
          below it"
    match negCount (shiftMat K M (lamHi hi)) with
    | none => throw s!"mode {k}: K − σM has a zero pivot near {showDec hi 6} Hz; move hi a little"
    | some c => unless decide (k ≤ c) do
        throw s!"mode {k}: only {c} frequencies lie below {showDecUp hi 6} Hz, so frequency {k} \
          is above it"
    claims := claims ++ [(k, lo, hi)]
    match m.shape, m.mac with
    | none, none => pure ()
    | some sh, some mc =>
      checkVector s!"modes[{i}].shape" sh n
      checkVector s!"modes[{i}].mac" #[mc] 1
      let v : Fin n → Rat := fun j => (sh.getD j.1 ⟨0, 1⟩).toRat
      let mac := mc.toRat
      unless negCount (shiftMat K M (lamLo lo)) == some (k - 1) do
        throw s!"mode {k}: for a shape, exactly {k - 1} frequencies must lie below \
          {showDec lo 6} Hz (mode {k} alone in the range)"
      unless negCount (shiftMat K M (lamHi hi)) == some k do
        throw s!"mode {k}: for a shape, exactly {k} frequencies must lie below \
          {showDecUp hi 6} Hz (mode {k} alone in the range)"
      unless decide (0 < shQ M v) do throw s!"mode {k}: the shape is zero"
      unless decide (0 < shGamma K M lo hi v) do
        throw s!"mode {k}: the shape's frequency (Rayleigh quotient) is outside the range"
      unless shapeOk K M k lo hi v mac do
        throw s!"mode {k}: the shape is not close enough to the true mode to prove MAC ≥ \
          {showDec mac 9}"
      shapes := shapes ++ [(k, lo, hi, v, mac)]
    | _, _ => throw s!"modes[{i}]: give both shape and mac, or neither"
  if h : MatQ.Same (MatQ.transpose K) K ∧ ldlOk M = true ∧
      (∀ c ∈ claims, claimOk K M c.1 c.2.1 c.2.2 = true) ∧
      MatQ.Same (MatQ.transpose M) M ∧
      ∀ s ∈ shapes, shapeOk K M s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true then
    if hst : (claims.any fun c => c.1 == 1) = false → steadyOk K M = true then
      return ⟨n, K, M, claims, h.1, h.2.1, h.2.2.1, shapes, h.2.2.2.1, h.2.2.2.2, hst⟩
    else throw unsteady
  else
    throw "the check failed"

/-- `verifyModeFrequencies` of a certificate's JSON value. -/
def verifyModeFrequenciesOfJson (j : Json) : Except String VerifiedModeFrequencies := do
  let c ← fromJson? (α := ModeFrequenciesLit) j
  verifyModeFrequencies c

/-- Parse a JSON string and `verifyModeFrequencies` it. -/
def verifyModeFrequenciesJson (s : String) : Except String VerifiedModeFrequencies := do
  let j ← Json.parse s
  verifyModeFrequenciesOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreModeFrequencies

open Englib.Run Englib.Cert

/-- Checks `mode-frequencies` certificates. -/
def checkModeFrequencies : KindCheck := .json fun j => do
  let V ← verifyModeFrequenciesOfJson j
  let claims := V.claims.map fun (k, lo, hi) =>
    s!"frequency {k} in [{showDec lo 6}, {showDecUp hi 6}) Hz"
  let shapes := V.shapes.map fun (k, _, _, _, mac) =>
    s!"shape of mode {k}: MAC ≥ {showDec mac 9}"
  let claims := claims ++ shapes
  pure ("frequencies-located",
    s!"  ({"; ".intercalate claims}; counted from the lowest, with repeats); ",
    ["K and M are the right model of the structure (stiffness, mass, supports)",
      "damping and nonlinear effects are not included",
      "a MAC here weighs each point by its mass (vᵀMφ)² / (vᵀMv · φᵀMφ)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "mode-frequencies", check := checkModeFrequencies }]

end Englib.Cert.Kinds.CoreModeFrequencies
