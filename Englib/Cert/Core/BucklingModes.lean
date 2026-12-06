/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.ModeFrequencies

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

* `Cert.VerifiedBucklingModes.exists_shapes`: a full set of buckling shapes exists.
* `Cert.VerifiedBucklingModes.counts`: **buckling factor number `k` lies in `[lo, hi)`**.

## Tags

certificate, JSON, buckling, higher modes, Sylvester, inertia
-/

open Lean Matrix

namespace Englib.Cert

/-- A claim holds: at most `k − 1` buckling factors below `lo`, at least `k` below `hi`. -/
def buckleOk {n : ℕ} (K B : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (lo hi : ℚ) : Bool :=
  decide (1 ≤ k ∧ k ≤ n ∧ 0 < lo ∧ lo < hi) &&
    (match negCount (K - lo • B) with
      | some c => decide (c + 1 ≤ k)
      | none => false) &&
    (match negCount (K - hi • B) with
      | some c => decide (k ≤ c)
      | none => false)

/-- A checked set of claims on the buckling factors. -/
structure VerifiedBucklingModes where
  /-- Size. -/
  n : ℕ
  /-- Stiffness. -/
  K : Matrix (Fin n) (Fin n) ℚ
  /-- Geometric stiffness of the reference load. -/
  B : Matrix (Fin n) (Fin n) ℚ
  /-- The claims `(k, lo, hi)`. -/
  claims : List (ℕ × ℚ × ℚ)
  /-- **Proof**: `K` is positive definite. -/
  hK : ldlOk K = true
  /-- **Proof**: `KG` is symmetric. -/
  hB : Bᵀ = B
  /-- **Proof**: every claim holds. -/
  hC : ∀ c ∈ claims, buckleOk K B c.1 c.2.1 c.2.2 = true

/-- The stiffness matrix with real entries. -/
noncomputable def VerifiedBucklingModes.Kr (V : VerifiedBucklingModes) :
    Matrix (Fin V.n) (Fin V.n) ℝ := V.K.map (Rat.castHom ℝ)

/-- The geometric stiffness with real entries. -/
noncomputable def VerifiedBucklingModes.Br (V : VerifiedBucklingModes) :
    Matrix (Fin V.n) (Fin V.n) ℝ := V.B.map (Rat.castHom ℝ)

/-- **A full set of buckling shapes exists**: `−KG φᵢ = λᵢ K φᵢ` for `n` shapes; shape `i`
buckles at the load factor `1 / (−λᵢ)` when `λᵢ < 0` (`ModeCount.card_buckle`). -/
theorem VerifiedBucklingModes.exists_shapes (V : VerifiedBucklingModes) :
    Nonempty (ModeCount.ModeBasis (-V.Br) V.Kr) := by
  have hK := V.hK
  simp only [ldlOk, decide_eq_true_eq] at hK
  refine ModeCount.exists_modeBasis ?_ (Modes.LDLCert.cast hK)
  rw [VerifiedBucklingModes.Br, Matrix.transpose_neg, ← Matrix.transpose_map, V.hB]

/-- The number of shapes that buckle below `s > 0` is the count of negative pivots. -/
lemma card_buckle_of {n : ℕ} {K B : Matrix (Fin n) (Fin n) ℚ}
    (S : ModeCount.ModeBasis (-B.map (Rat.castHom ℝ)) (K.map (Rat.castHom ℝ))) {s : ℚ}
    (hs : 0 < s) {c : ℕ} (h : negCount (K - s • B) = some c) :
    (Finset.univ.filter fun i => S.lam i < 0 ∧ 1 / (-S.lam i) < (s : ℝ)).card = c := by
  obtain ⟨L, D, hA, hD, hc⟩ := negCount_spec h
  rw [map_shift] at hA
  rw [ModeCount.card_buckle S (by exact_mod_cast hs) hA hD, hc]

/-- **Buckling factor number `k` lies in `[lo, hi)`**: in every full set of buckling shapes, at
most `k − 1` buckle at a load factor below `lo`, and at least `k` below `hi`. -/
theorem VerifiedBucklingModes.counts (V : VerifiedBucklingModes)
    (S : ModeCount.ModeBasis (-V.Br) V.Kr) {k : ℕ} {lo hi : ℚ} (hc : (k, lo, hi) ∈ V.claims) :
    (Finset.univ.filter fun i => S.lam i < 0 ∧ 1 / (-S.lam i) < (lo : ℝ)).card + 1 ≤ k ∧
      k ≤ (Finset.univ.filter fun i => S.lam i < 0 ∧ 1 / (-S.lam i) < (hi : ℝ)).card := by
  have h := V.hC _ hc
  simp only [buckleOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -, hlo, hlohi⟩, h1⟩, h2⟩ := h
  constructor
  · revert h1
    split
    · next c hc1 =>
      intro h1
      rw [card_buckle_of S hlo hc1]
      simpa using h1
    · intro h1; simp at h1
  · revert h2
    split
    · next c hc2 =>
      intro h2
      rw [card_buckle_of S (hlo.trans hlohi) hc2]
      simpa using h2
    · intro h2; simp at h2

/-- Check the `modes` claims of a raw `buckling` certificate; `none` when it has none. -/
def verifyBucklingModes (c : BucklingLit) : Except String (Option VerifiedBucklingModes) := do
  let some ms := c.modes | return none
  let n := c.K.size
  if n = 0 then throw "K: empty matrix"
  checkMatrix "K" c.K n n
  checkMatrix "KG" c.KG n n
  if ms.isEmpty then throw "modes: give at least one claim, or leave modes out"
  let K : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.K i j
  let B : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.KG i j
  unless ldlOk K do throw "K is not positive definite"
  unless decide (Bᵀ = B) do throw "KG is not symmetric"
  let mut claims : List (ℕ × ℚ × ℚ) := []
  for m in ms, i in [0:ms.size] do
    checkVector s!"modes[{i}]" #[m.lo, m.hi] 2
    let lo := m.lo.toRat
    let hi := m.hi.toRat
    let k := m.mode
    unless decide (1 ≤ k ∧ k ≤ n) do throw s!"modes[{i}]: mode must be from 1 to {n}"
    unless decide (0 < lo ∧ lo < hi) do throw s!"modes[{i}]: need 0 < lo < hi"
    match negCount (K - lo • B) with
    | none => throw s!"buckling mode {k}: K − μ KG has a zero pivot at μ = {showDec lo 6}; \
        move lo a little"
    | some c => unless decide (c + 1 ≤ k) do
        throw s!"buckling mode {k}: {c} buckling factors lie below {showDec lo 6}, so factor \
          {k} is below it"
    match negCount (K - hi • B) with
    | none => throw s!"buckling mode {k}: K − μ KG has a zero pivot at μ = {showDec hi 6}; \
        move hi a little"
    | some c => unless decide (k ≤ c) do
        throw s!"buckling mode {k}: only {c} buckling factors lie below {showDec hi 6}, so \
          factor {k} is above it"
    claims := claims ++ [(k, lo, hi)]
  if h : ldlOk K = true ∧ Bᵀ = B ∧ ∀ c ∈ claims, buckleOk K B c.1 c.2.1 c.2.2 = true then
    return some ⟨n, K, B, claims, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

end Englib.Cert
