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

* `Cert.VerifiedBucklingModes.exists_shapes`: a full set of buckling shapes exists.
* `Cert.VerifiedBucklingModes.counts`: **buckling factor number `k` lies in `[lo, hi)`**.

## Tags

certificate, JSON, buckling, higher modes, Sylvester, inertia
-/

@[expose] public section

open Englib.Run Matrix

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

/-! ### Buckled shapes -/

/-- How far the value of a shape is inside a window `[a, b)` of `λ`:
`γ = min (μ − a) (b − μ)`, with `μ` the Rayleigh quotient `vᵀ K v / vᵀ M v`. -/
def winGamma {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (a b : ℚ) (v : Fin n → ℚ) : ℚ :=
  min (shMu K M v - a) (b - shMu K M v)

/-- A shape claim for the pair `(K, M)` and a window `[a, b)` of `λ`: exactly `k − 1` modes
below `a` and `k` below `b` (so one mode in the window), and the leftover `w` of the shape
small enough for `MAC ≥ mac`. -/
def winShapeOk {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (a b : ℚ) (v : Fin n → ℚ)
    (mac : ℚ) : Bool :=
  negCount (K - a • M) == some (k - 1) && negCount (K - b • M) == some k &&
    decide (1 ≤ k) && decide (0 < shQ M v) && decide (0 < winGamma K M a b v) &&
    decide (mac ≤ 1) && decide (M *ᵥ shW K M v = K *ᵥ v - shMu K M v • (M *ᵥ v)) &&
    decide (shW K M v ⬝ᵥ (M *ᵥ shW K M v) ≤ (1 - mac) * winGamma K M a b v ^ 2 * shQ M v)

/-- **A computed shape is close to the true one** (any pair `(K, M)`, any window `[a, b)` of
`λ`). If `winShapeOk` holds, then in every full set of modes exactly one has `λ` in `[a, b)`,
exactly `k − 1` lie below `a`, and the MAC between `v` and that mode is at least `mac`:
`mac · vᵀMv ≤ (φᵀ M v)²`, with `φ` scaled so that `φᵀ M φ = 1`. -/
theorem win_shape {n : ℕ} {K M : Matrix (Fin n) (Fin n) ℚ} (hK : Kᵀ = K) (hM : Mᵀ = M)
    {Kr Mr : Matrix (Fin n) (Fin n) ℝ} (eK : Kr = K.map (Rat.castHom ℝ))
    (eM : Mr = M.map (Rat.castHom ℝ)) (B : ModeCount.ModeBasis Kr Mr) {k : ℕ} {a b mac : ℚ}
    {v : Fin n → ℚ} (h : winShapeOk K M k a b v mac = true) :
    ∃ i, ((a : ℝ) ≤ B.lam i ∧ B.lam i < b) ∧
      (∀ j, ((a : ℝ) ≤ B.lam j ∧ B.lam j < b) → j = i) ∧
      (Finset.univ.filter fun j => B.lam j < (a : ℝ)).card = k - 1 ∧
      (mac : ℝ) * ((fun j => (v j : ℝ)) ⬝ᵥ (Mr *ᵥ fun j => (v j : ℝ))) ≤
        ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2 := by
  subst eK eM
  simp only [winShapeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hk⟩, hq⟩, hγ⟩, -⟩, hw⟩, hρ⟩ := h
  have ca := card_below_of B ha
  have cb := card_below_of B hb
  have g1 := min_le_left (shMu K M v - a) (b - shMu K M v)
  have g2 := min_le_right (shMu K M v - a) (b - shMu K M v)
  rw [← winGamma] at g1 g2
  have hab : (a : ℝ) ≤ b := by exact_mod_cast (by linarith : a ≤ b)
  have cw := ModeShape.card_window B hab
  rw [ca, cb] at cw
  have c1 : (Finset.univ.filter fun i => (a : ℝ) ≤ B.lam i ∧ B.lam i < b).card = 1 := by
    omega
  obtain ⟨i, hI⟩ := Finset.card_eq_one.1 c1
  have memi : ∀ j, ((a : ℝ) ≤ B.lam j ∧ B.lam j < b) ↔ j = i := by
    intro j
    have := congrArg (j ∈ ·) hI
    simpa using this
  refine ⟨i, (memi i).2 rfl, fun j hj => (memi j).1 hj, ca, ?_⟩
  have hKr : (K.map (Rat.castHom ℝ))ᵀ = K.map (Rat.castHom ℝ) := by
    rw [← Matrix.transpose_map, hK]
  have hMr : (M.map (Rat.castHom ℝ))ᵀ = M.map (Rat.castHom ℝ) := by
    rw [← Matrix.transpose_map, hM]
  have hwr : M.map (Rat.castHom ℝ) *ᵥ (fun j => (shW K M v j : ℝ)) =
      K.map (Rat.castHom ℝ) *ᵥ (fun j => (v j : ℝ)) -
        (shMu K M v : ℝ) • (M.map (Rat.castHom ℝ) *ᵥ fun j => (v j : ℝ)) := by
    rw [← cast_mulVec, ← cast_mulVec, ← cast_mulVec, hw]
    ext j; simp
  have hγr : (0 : ℝ) ≤ winGamma K M a b v := by exact_mod_cast hγ.le
  have hout := ModeShape.outside_le B hKr hMr hwr (a := a) (b := b) hγr
    (by exact_mod_cast (by linarith : a + winGamma K M a b v ≤ shMu K M v))
    (by exact_mod_cast (by linarith : shMu K M v + winGamma K M a b v ≤ b))
  have hρr : (fun j => (shW K M v j : ℝ)) ⬝ᵥ
      (M.map (Rat.castHom ℝ) *ᵥ fun j => (shW K M v j : ℝ)) ≤
      (1 - (mac : ℝ)) * (winGamma K M a b v : ℝ) ^ 2 * (shQ M v : ℝ) := by
    rw [← cast_mulVec, ← cast_dot]
    exact_mod_cast hρ
  have hqr : ((shQ M v : ℚ) : ℝ) =
      (fun j => (v j : ℝ)) ⬝ᵥ (M.map (Rat.castHom ℝ) *ᵥ fun j => (v j : ℝ)) := by
    rw [← cast_mulVec, ← cast_dot, shQ]
  have hsum := ModeShape.sum_coef_sq B (fun j => (v j : ℝ))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => (a : ℝ) ≤ B.lam j ∧ B.lam j < b), hI, Finset.sum_singleton] at hsum
  have hγpos : (0 : ℝ) < winGamma K M a b v := by exact_mod_cast hγ
  rw [← hqr] at hsum ⊢
  have key : (winGamma K M a b v : ℝ) ^ 2 *
      ((shQ M v : ℝ) - ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2) ≤
      (winGamma K M a b v : ℝ) ^ 2 * ((1 - (mac : ℝ)) * (shQ M v : ℝ)) := by
    nlinarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

/-- For `s > 0`: `λ < −1/s` exactly when shape `λ` buckles (`λ < 0`) at a factor `1/(−λ)` below
`s`. -/
lemma lt_neg_inv_iff {lam s : ℝ} (hs : 0 < s) : lam < -1 / s ↔ lam < 0 ∧ 1 / (-lam) < s := by
  constructor
  · intro h
    have h0 : lam < 0 := h.trans (div_neg_of_neg_of_pos (by norm_num) hs)
    refine ⟨h0, ?_⟩
    rw [div_lt_iff₀ (neg_pos.2 h0)]
    have : 1 / s < -lam := by rw [neg_div] at h; linarith
    rw [div_lt_iff₀ hs] at this
    linarith
  · rintro ⟨h0, h1⟩
    rw [div_lt_iff₀ (neg_pos.2 h0)] at h1
    have : 1 / s < -lam := by rw [div_lt_iff₀ hs]; linarith
    rw [neg_div]
    linarith

/-- A buckled-shape claim: `0 < lo < hi`, and `winShapeOk` for the pair `(−KG, K)` and the window
`[−1/lo, −1/hi)` of `λ`, which is the window `[lo, hi)` of buckling factors. -/
def bShapeOk {n : ℕ} (K B : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (lo hi : ℚ) (v : Fin n → ℚ)
    (mac : ℚ) : Bool :=
  decide (0 < lo ∧ lo < hi) && winShapeOk (-B) K k (-1 / lo) (-1 / hi) v mac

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
  /-- The shape claims `(k, lo, hi, v, mac)`. -/
  shapes : List (ℕ × ℚ × ℚ × (Fin n → ℚ) × ℚ)
  /-- **Proof**: `K` is symmetric. -/
  hKs : Kᵀ = K
  /-- **Proof**: every shape claim holds. -/
  hS : ∀ s ∈ shapes, bShapeOk K B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true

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

/-- **A computed buckled shape is close to the true one.** For a shape claim
`(k, lo, hi, v, mac)` and every full set of buckling shapes (`−KG φᵢ = λᵢ K φᵢ`), exactly one
shape buckles at a factor `1/(−λᵢ)` in `[lo, hi)`, exactly `k − 1` buckle below `lo`, and the MAC
between `v` and that shape is at least `mac`. The MAC here weighs by the stiffness `K`:
`mac · vᵀKv ≤ (φᵀ K v)²`, with `φᵀ K φ = 1`. -/
theorem VerifiedBucklingModes.shape (V : VerifiedBucklingModes)
    (S : ModeCount.ModeBasis (-V.Br) V.Kr) {k : ℕ} {lo hi mac : ℚ} {v : Fin V.n → ℚ}
    (hs : (k, lo, hi, v, mac) ∈ V.shapes) :
    ∃ i, (S.lam i < 0 ∧ (lo : ℝ) ≤ 1 / (-S.lam i) ∧ 1 / (-S.lam i) < hi) ∧
      (∀ j, (S.lam j < 0 ∧ (lo : ℝ) ≤ 1 / (-S.lam j) ∧ 1 / (-S.lam j) < hi) → j = i) ∧
      (Finset.univ.filter fun j => S.lam j < 0 ∧ 1 / (-S.lam j) < (lo : ℝ)).card = k - 1 ∧
      (mac : ℝ) * ((fun j => (v j : ℝ)) ⬝ᵥ (V.Kr *ᵥ fun j => (v j : ℝ))) ≤
        ModeShape.coef S (fun j => (v j : ℝ)) i ^ 2 := by
  have h := V.hS _ hs
  simp only [bShapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hlohi⟩, h⟩ := h
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hlo.trans hlohi
  have hBs : (-V.B)ᵀ = -V.B := by rw [Matrix.transpose_neg, V.hB]
  obtain ⟨i, hwin, huniq, hcount, hmac⟩ := win_shape hBs V.hKs
    (by ext a b; simp [VerifiedBucklingModes.Br]) rfl S h
  -- The window `[−1/lo, −1/hi)` of `λ` is the window `[lo, hi)` of buckling factors.
  have win : ∀ j, ((((-1 / lo : ℚ)) : ℝ) ≤ S.lam j ∧ S.lam j < ((-1 / hi : ℚ) : ℝ)) ↔
      (S.lam j < 0 ∧ (lo : ℝ) ≤ 1 / (-S.lam j) ∧ 1 / (-S.lam j) < hi) := by
    intro j
    push_cast
    rw [lt_neg_inv_iff hhiR, ← not_lt, lt_neg_inv_iff hloR]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, not_lt.1 fun h => h1 ⟨h2, h⟩, h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨fun h => absurd h.2 (not_lt.2 h1), h2, h3⟩
  refine ⟨i, (win i).1 hwin, fun j hj => huniq j ((win j).2 hj), ?_, hmac⟩
  rw [← hcount]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast
  exact (lt_neg_inv_iff hloR).symm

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
  unless decide (Kᵀ = K) do throw "K is not symmetric"
  let mut claims : List (ℕ × ℚ × ℚ) := []
  let mut shapes : List (ℕ × ℚ × ℚ × (Fin n → ℚ) × ℚ) := []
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
    match m.shape, m.mac with
    | none, none => pure ()
    | some sh, some mc =>
      checkVector s!"modes[{i}].shape" sh n
      checkVector s!"modes[{i}].mac" #[mc] 1
      let v : Fin n → ℚ := fun j => (sh.getD j.1 ⟨0, 1⟩).toRat
      let mac := mc.toRat
      let a := -1 / lo
      let b := -1 / hi
      unless negCount (-B - a • K) == some (k - 1) do
        throw s!"buckling mode {k}: for a shape, exactly {k - 1} buckling factors must lie \
          below {showDec lo 6} (mode {k} alone in the range)"
      unless negCount (-B - b • K) == some k do
        throw s!"buckling mode {k}: for a shape, exactly {k} buckling factors must lie below \
          {showDec hi 6} (mode {k} alone in the range)"
      unless decide (0 < shQ K v) do throw s!"buckling mode {k}: the shape is zero"
      unless decide (0 < winGamma (-B) K a b v) do
        throw s!"buckling mode {k}: the shape's buckling factor (Rayleigh quotient) is outside \
          the range"
      unless bShapeOk K B k lo hi v mac do
        throw s!"buckling mode {k}: the shape is not close enough to the true one to prove \
          MAC ≥ {showDec mac 9}"
      shapes := shapes ++ [(k, lo, hi, v, mac)]
    | _, _ => throw s!"modes[{i}]: give both shape and mac, or neither"
  if h : ldlOk K = true ∧ Bᵀ = B ∧ (∀ c ∈ claims, buckleOk K B c.1 c.2.1 c.2.2 = true) ∧
      Kᵀ = K ∧ ∀ s ∈ shapes, bShapeOk K B s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true then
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
    | some W => String.join (W.claims.map fun (c : ℕ × ℚ × ℚ) =>
        s!"; buckling factor {c.1} lies in [{showDec c.2.1 4}, {showDecUp c.2.2 4})") ++
      String.join (W.shapes.map fun (s : ℕ × ℚ × ℚ × (Fin W.n → ℚ) × ℚ) =>
        s!"; buckled shape {s.1} has MAC at least {showDec s.2.2.2.2 9} with the true one")
    | none => ""
  pure ("stable-up-to-factor",
    s!"  (stable for every load factor up to {showDec V.factor 4}{modes}{
      if V.hasTrial then s!", not stable from {showDecUp (Englib.quadForm V.K V.x /
        Englib.quadForm V.B V.x) 4}" else ""}{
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
