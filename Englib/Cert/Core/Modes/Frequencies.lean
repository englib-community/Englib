/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes.Basis
public import Englib.Core.Modes.Shape
public import Englib.Cert.Core.Modes

/-!
# Certificates: where each natural frequency lies

```json
{ "kind": "mode-frequencies",
  "K": [[...]], "M": [[...]],
  "modes": [ {"mode": 1, "lo": {"num": 39, "den": 10}, "hi": {"num": 4, "den": 1}}, ... ] }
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

open Englib.Run Matrix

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

/-- The factorisation of `A` computed here, as matrices. -/
def ldlOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ) :=
  let (l, d) := ldlCompute n fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  (Matrix.of fun i j => (l.getD i #[]).getD j 0, fun i => d.getD i 0)

/-- `A = L D Lᵀ` exactly, `L` lower triangular with ones on its diagonal, no zero in `D`. -/
def signedOk {n : ℕ} (A L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (A i j = (L * diagonal D * Lᵀ) i j) && (!decide (i < j) || decide (L i j = 0)) &&
      (!decide (i = j) || decide (L i j = 1)) && decide (D i ≠ 0)

lemma signedOk_spec {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℚ} {D : Fin n → ℚ}
    (h : signedOk A L D = true) :
    A = L * diagonal D * Lᵀ ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i, L i i = 1) ∧ ∀ i, D i ≠ 0 := by
  simp only [signedOk, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  refine ⟨Matrix.ext fun i j => (h i j).1.1.1, fun i j hij => ?_, fun i => ?_, fun i => (h i i).2⟩
  · exact ((h i j).1.1.2).resolve_left (not_not.2 hij)
  · exact ((h i i).1.2).resolve_left (not_not.2 rfl)

/-- The number of frequencies below `σ`, if `K − σ M` has an exact factorisation with no zero
pivot: the number of negative pivots. -/
def negCount {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Option ℕ :=
  if signedOk A (ldlOf A).1 (ldlOf A).2 then
    some (Finset.univ.filter ((ldlOf A).2 · < 0)).card
  else none

/-- What `negCount` gives, over the reals. -/
lemma negCount_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {m : ℕ} (h : negCount A = some m) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → ℝ),
      ModeCount.LDLSigned (A.map (Rat.castHom ℝ)) L D ∧ (∀ i, D i ≠ 0) ∧
        (Finset.univ.filter (D · < 0)).card = m := by
  unfold negCount at h
  split_ifs at h with hc
  obtain ⟨he, hL, h1, hD⟩ := signedOk_spec hc
  refine ⟨(ldlOf A).1.map (Rat.castHom ℝ), fun i => ((ldlOf A).2 i : ℝ), ⟨?_, fun i j hij => ?_,
    fun i => ?_⟩, fun i => by simpa using hD i, ?_⟩
  · conv_lhs => rw [he]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero _)]
    rfl
  · simp [hL i j hij]
  · simp [h1 i]
  · rw [← Option.some_inj.1 h]
    congr 1
    ext i
    simp

/-- The `λ` just above `lo` (hertz): `(2 piHi lo)²`. -/
def lamLo (lo : ℚ) : ℚ := (2 * Modes.piHi * lo) ^ 2

/-- The `λ` just below `hi` (hertz): `(2 piLo hi)²`. -/
def lamHi (hi : ℚ) : ℚ := (2 * Modes.piLo * hi) ^ 2

/-- A claim holds: at most `k − 1` frequencies below `lo`, at least `k` below `hi`. -/
def claimOk {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (lo hi : ℚ) : Bool :=
  decide (1 ≤ k ∧ k ≤ n ∧ 0 ≤ lo ∧ lo < hi) &&
    (match negCount (K - lamLo lo • M) with
      | some c => decide (c + 1 ≤ k)
      | none => false) &&
    (match negCount (K - lamHi hi • M) with
      | some c => decide (k ≤ c)
      | none => false)

/-- Solve `L D Lᵀ w = r` by substitution, with `L` lower triangular with ones on its diagonal.
The answer is not trusted: `shapeOk` checks `M w = r` exactly. -/
def ldlSolve {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) (r : Fin n → ℚ) :
    Fin n → ℚ := Id.run do
  let get := fun (i j : ℕ) => if h : i < n ∧ j < n then L ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  let mut z : Array ℚ := Array.replicate n 0
  for i in [0:n] do
    let mut t := if h : i < n then r ⟨i, h⟩ else 0
    for j in [0:i] do
      t := t - get i j * z[j]!
    z := z.set! i t
  let mut w : Array ℚ := Array.replicate n 0
  for ii in [0:n] do
    let i := n - 1 - ii
    let d := if h : i < n then D ⟨i, h⟩ else 1
    let mut t := z[i]! / d
    for j in [i + 1:n] do
      t := t - get j i * w[j]!
    w := w.set! i t
  return fun i => w[i.1]!

/-- `q = vᵀ M v`. -/
def shQ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℚ := v ⬝ᵥ (M *ᵥ v)

/-- The value of the shape, `μ = vᵀ K v / vᵀ M v` (the Rayleigh quotient). -/
def shMu {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℚ :=
  v ⬝ᵥ (K *ᵥ v) / shQ M v

/-- The leftover `w`, meant to solve `M w = K v − μ M v` (checked by `shapeOk`). -/
def shW {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : Fin n → ℚ :=
  ldlSolve (ldlOf M).1 (ldlOf M).2 (K *ᵥ v - shMu K M v • (M *ᵥ v))

/-- How far `μ` is inside the window `[a, b)`: `γ = min (μ − a) (b − μ)`. -/
def shGamma {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (lo hi : ℚ) (v : Fin n → ℚ) : ℚ :=
  min (shMu K M v - lamLo lo) (lamHi hi - shMu K M v)

/-- A shape claim holds: exactly `k − 1` modes below the window and `k` below its top (so mode `k`
is alone in it), and the leftover is small enough for `MAC ≥ mac`. -/
def shapeOk {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (lo hi : ℚ) (v : Fin n → ℚ)
    (mac : ℚ) : Bool :=
  negCount (K - lamLo lo • M) == some (k - 1) && negCount (K - lamHi hi • M) == some k &&
    decide (1 ≤ k) && decide (0 < shQ M v) && decide (0 < shGamma K M lo hi v) &&
    decide (mac ≤ 1) && decide (M *ᵥ shW K M v = K *ᵥ v - shMu K M v • (M *ᵥ v)) &&
    decide (shW K M v ⬝ᵥ (M *ᵥ shW K M v) ≤ (1 - mac) * shGamma K M lo hi v ^ 2 * shQ M v)

/-- A checked certificate. -/
structure VerifiedModeFrequencies where
  /-- Size. -/
  n : ℕ
  /-- Stiffness. -/
  K : Matrix (Fin n) (Fin n) ℚ
  /-- Mass. -/
  M : Matrix (Fin n) (Fin n) ℚ
  /-- The claims `(mode, lo, hi)`. -/
  claims : List (ℕ × ℚ × ℚ)
  /-- **Proof**: `K` is symmetric. -/
  hK : Kᵀ = K
  /-- **Proof**: `M` is positive definite (exact factorisation). -/
  hM : ldlOk M = true
  /-- **Proof**: every claim holds. -/
  hC : ∀ c ∈ claims, claimOk K M c.1 c.2.1 c.2.2 = true
  /-- The shape claims `(mode, lo, hi, shape, mac)`. -/
  shapes : List (ℕ × ℚ × ℚ × (Fin n → ℚ) × ℚ)
  /-- **Proof**: `M` is symmetric. -/
  hMs : Mᵀ = M
  /-- **Proof**: every shape claim holds. -/
  hS : ∀ s ∈ shapes, shapeOk K M s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true

/-- The stiffness matrix with real entries. -/
noncomputable def VerifiedModeFrequencies.Kr (V : VerifiedModeFrequencies) :
    Matrix (Fin V.n) (Fin V.n) ℝ := V.K.map (Rat.castHom ℝ)

/-- The mass matrix with real entries. -/
noncomputable def VerifiedModeFrequencies.Mr (V : VerifiedModeFrequencies) :
    Matrix (Fin V.n) (Fin V.n) ℝ := V.M.map (Rat.castHom ℝ)

/-- **A full set of modes exists.** -/
theorem VerifiedModeFrequencies.exists_modes (V : VerifiedModeFrequencies) :
    Nonempty (ModeCount.ModeBasis V.Kr V.Mr) := by
  have hM := V.hM
  simp only [ldlOk, decide_eq_true_eq] at hM
  refine ModeCount.exists_modeBasis ?_ (Modes.LDLCert.cast hM)
  rw [VerifiedModeFrequencies.Kr, ← Matrix.transpose_map, V.hK]

/-- The number of modes with `λ < σ` is the count of negative pivots. -/
lemma card_below_of {n : ℕ} {K M : Matrix (Fin n) (Fin n) ℚ}
    (B : ModeCount.ModeBasis (K.map (Rat.castHom ℝ)) (M.map (Rat.castHom ℝ))) {σ : ℚ} {c : ℕ}
    (h : negCount (K - σ • M) = some c) :
    (Finset.univ.filter (B.lam · < σ)).card = c := by
  obtain ⟨L, D, hA, hD, hc⟩ := negCount_spec h
  rw [map_shift] at hA
  rw [ModeCount.card_below B hA hD, hc]

/-- A mode with frequency below `lo` has `λ < (2 piHi lo)²`. -/
lemma lam_lt_of_freq_lt {lam lo : ℝ} (hlo : 0 ≤ lo) (h : Modes.freq lam < lo) :
    lam < (2 * Modes.piHi * lo) ^ 2 := by
  rcases lt_or_ge lam 0 with h0 | h0
  · exact h0.trans_le (sq_nonneg _)
  · rw [Modes.lam_eq lam h0]
    have hf : 0 ≤ Modes.freq lam := by simp only [Modes.freq]; positivity
    have : 2 * Real.pi * Modes.freq lam < 2 * Modes.piHi * lo := by
      have := Modes.lt_piHi
      nlinarith [Real.pi_pos]
    exact pow_lt_pow_left₀ this (by positivity) two_ne_zero

/-- A mode with `λ < (2 piLo hi)²` has frequency below `hi`. -/
lemma freq_lt_of_lam_lt {lam hi : ℝ} (hhi : 0 < hi) (h : lam < (2 * Modes.piLo * hi) ^ 2) :
    Modes.freq lam < hi := by
  rcases lt_or_ge lam 0 with h0 | h0
  · simp only [Modes.freq, Real.sqrt_eq_zero'.2 h0.le, zero_div]; exact hhi
  · rw [Modes.lam_eq lam h0] at h
    have hf : 0 ≤ Modes.freq lam := by simp only [Modes.freq]; positivity
    have hp : (0 : ℝ) < Modes.piLo := by
      have := Modes.piLo_lt; simp only [Modes.piLo]; norm_num
    have := (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h
    have := Modes.piLo_lt
    nlinarith [Real.pi_pos]

/-- **In every full set of modes, at most `mode − 1` frequencies are below `lo` and at least
`mode` are below `hi`**: frequency number `mode` (counted from the lowest, with repeats) lies in
`[lo, hi)`. -/
theorem VerifiedModeFrequencies.counts (V : VerifiedModeFrequencies)
    (B : ModeCount.ModeBasis V.Kr V.Mr) {k : ℕ} {lo hi : ℚ} (hc : (k, lo, hi) ∈ V.claims) :
    (Finset.univ.filter fun i => Modes.freq (B.lam i) < lo).card + 1 ≤ k ∧
      k ≤ (Finset.univ.filter fun i => Modes.freq (B.lam i) < hi).card := by
  have h := V.hC _ hc
  simp only [claimOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, -, hlo, hlohi⟩, h1⟩, h2⟩ := h
  have hhi : (0 : ℝ) < hi := by exact_mod_cast hlo.trans_lt hlohi
  constructor
  · revert h1
    split
    · next c hc1 =>
      intro h1
      have e := card_below_of B hc1
      have sub : (Finset.univ.filter fun i => Modes.freq (B.lam i) < lo) ⊆
          Finset.univ.filter (B.lam · < ((lamLo lo : ℚ) : ℝ)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have := lam_lt_of_freq_lt (by exact_mod_cast hlo) hi
        simpa [lamLo] using this
      have := Finset.card_le_card sub
      simp only [decide_eq_true_eq] at h1
      omega
    · intro h1; simp at h1
  · revert h2
    split
    · next c hc2 =>
      intro h2
      have e := card_below_of B hc2
      have sub : Finset.univ.filter (B.lam · < ((lamHi hi : ℚ) : ℝ)) ⊆
          (Finset.univ.filter fun i => Modes.freq (B.lam i) < hi) := by
        intro i hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        exact freq_lt_of_lam_lt hhi (by simpa [lamHi] using hi')
      have := Finset.card_le_card sub
      simp only [decide_eq_true_eq] at h2
      omega
    · intro h2; simp at h2

lemma cast_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    (fun i => ((A *ᵥ v) i : ℝ)) = A.map (Rat.castHom ℝ) *ᵥ fun i => (v i : ℝ) := by
  ext i
  exact RingHom.map_mulVec (Rat.castHom ℝ) A v i

lemma cast_dot {n : ℕ} (v w : Fin n → ℚ) :
    ((v ⬝ᵥ w : ℚ) : ℝ) = (fun i => (v i : ℝ)) ⬝ᵥ fun i => (w i : ℝ) :=
  RingHom.map_dotProduct (Rat.castHom ℝ) v w

/-- **A computed mode shape is close to the true one.** For a shape claim `(k, lo, hi, v, mac)`
and every full set of modes, exactly one mode has `λ` in the window `[a, b)` (with
`a = (2 piHi lo)²`, `b = (2 piLo hi)²`), exactly `k − 1` modes lie below it, and the MAC between
`v` and that mode is at least `mac`: `mac · vᵀMv ≤ (φᵀ M v)²`, where `φ` is the mode (scaled so
that `φᵀ M φ = 1`). -/
theorem VerifiedModeFrequencies.shape (V : VerifiedModeFrequencies)
    (B : ModeCount.ModeBasis V.Kr V.Mr) {k : ℕ} {lo hi mac : ℚ} {v : Fin V.n → ℚ}
    (hs : (k, lo, hi, v, mac) ∈ V.shapes) :
    ∃ i, ((lamLo lo : ℝ) ≤ B.lam i ∧ B.lam i < lamHi hi) ∧
      (∀ j, ((lamLo lo : ℝ) ≤ B.lam j ∧ B.lam j < lamHi hi) → j = i) ∧
      (Finset.univ.filter fun j => B.lam j < (lamLo lo : ℝ)).card = k - 1 ∧
      (mac : ℝ) * ((fun j => (v j : ℝ)) ⬝ᵥ (V.Mr *ᵥ fun j => (v j : ℝ))) ≤
        ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2 := by
  have h := V.hS _ hs
  simp only [shapeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hk⟩, hq⟩, hγ⟩, -⟩, hw⟩, hρ⟩ := h
  -- The counts: `k − 1` modes below `a`, `k` below `b`, so one in the window.
  have ca := card_below_of B ha
  have cb := card_below_of B hb
  have g1 := min_le_left (shMu V.K V.M v - lamLo lo) (lamHi hi - shMu V.K V.M v)
  have g2 := min_le_right (shMu V.K V.M v - lamLo lo) (lamHi hi - shMu V.K V.M v)
  rw [← shGamma] at g1 g2
  have hab : (lamLo lo : ℝ) ≤ lamHi hi := by exact_mod_cast (by linarith : lamLo lo ≤ lamHi hi)
  have cw := ModeShape.card_window B hab
  rw [ca, cb] at cw
  have c1 : (Finset.univ.filter fun i =>
      (lamLo lo : ℝ) ≤ B.lam i ∧ B.lam i < lamHi hi).card = 1 := by omega
  obtain ⟨i, hI⟩ := Finset.card_eq_one.1 c1
  have memi : ∀ j, ((lamLo lo : ℝ) ≤ B.lam j ∧ B.lam j < lamHi hi) ↔ j = i := by
    intro j
    have := congrArg (j ∈ ·) hI
    simpa using this
  refine ⟨i, (memi i).2 rfl, fun j hj => (memi j).1 hj, ca, ?_⟩
  -- The leftover bound, over the reals.
  have hKr : V.Krᵀ = V.Kr := by rw [VerifiedModeFrequencies.Kr, ← Matrix.transpose_map, V.hK]
  have hMr : V.Mrᵀ = V.Mr := by rw [VerifiedModeFrequencies.Mr, ← Matrix.transpose_map, V.hMs]
  have hwr : V.Mr *ᵥ (fun j => (shW V.K V.M v j : ℝ)) =
      V.Kr *ᵥ (fun j => (v j : ℝ)) - (shMu V.K V.M v : ℝ) • (V.Mr *ᵥ fun j => (v j : ℝ)) := by
    rw [VerifiedModeFrequencies.Mr, VerifiedModeFrequencies.Kr, ← cast_mulVec, ← cast_mulVec,
      ← cast_mulVec, hw]
    ext j; simp
  have hγr : (0 : ℝ) ≤ shGamma V.K V.M lo hi v := by exact_mod_cast hγ.le
  have hout := ModeShape.outside_le B hKr hMr hwr (a := lamLo lo) (b := lamHi hi) hγr
    (by exact_mod_cast (by linarith : lamLo lo + shGamma V.K V.M lo hi v ≤ shMu V.K V.M v))
    (by exact_mod_cast (by linarith : shMu V.K V.M v + shGamma V.K V.M lo hi v ≤ lamHi hi))
  have hρr : (fun j => (shW V.K V.M v j : ℝ)) ⬝ᵥ (V.Mr *ᵥ fun j => (shW V.K V.M v j : ℝ)) ≤
      (1 - (mac : ℝ)) * (shGamma V.K V.M lo hi v : ℝ) ^ 2 * (shQ V.M v : ℝ) := by
    rw [VerifiedModeFrequencies.Mr, ← cast_mulVec, ← cast_dot]
    exact_mod_cast hρ
  have hqr : ((shQ V.M v : ℚ) : ℝ) = (fun j => (v j : ℝ)) ⬝ᵥ (V.Mr *ᵥ fun j => (v j : ℝ)) := by
    rw [VerifiedModeFrequencies.Mr, ← cast_mulVec, ← cast_dot, shQ]
  have hsum := ModeShape.sum_coef_sq B (fun j => (v j : ℝ))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => (lamLo lo : ℝ) ≤ B.lam j ∧ B.lam j < lamHi hi), hI, Finset.sum_singleton] at hsum
  have hγpos : (0 : ℝ) < shGamma V.K V.M lo hi v := by exact_mod_cast hγ
  rw [← hqr] at hsum ⊢
  -- `γ² (q − cᵢ²) ≤ (1 − mac) γ² q`, so `mac q ≤ cᵢ²`.
  have key : (shGamma V.K V.M lo hi v : ℝ) ^ 2 *
      ((shQ V.M v : ℝ) - ModeShape.coef B (fun j => (v j : ℝ)) i ^ 2) ≤
      (shGamma V.K V.M lo hi v : ℝ) ^ 2 * ((1 - (mac : ℝ)) * (shQ V.M v : ℝ)) := by
    nlinarith
  have := le_of_mul_le_mul_left key (by positivity)
  linarith

/-- Validate a raw `mode-frequencies` certificate. -/
def verifyModeFrequencies (c : ModeFrequenciesLit) : Except String VerifiedModeFrequencies := do
  unless c.kind = "mode-frequencies" do
    throw s!"kind: expected \"mode-frequencies\", got \"{c.kind}\""
  let n := c.K.size
  if n = 0 then throw "K: empty matrix"
  checkMatrix "K" c.K n n
  checkMatrix "M" c.M n n
  let K : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.K i j
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.M i j
  unless decide (Kᵀ = K) do throw "K is not symmetric"
  unless ldlOk M do throw "M is not positive definite (every mass matrix must be)"
  if c.modes.isEmpty then throw "modes: give at least one claim"
  unless decide (Mᵀ = M) do throw "M is not symmetric"
  let mut claims : List (ℕ × ℚ × ℚ) := []
  let mut shapes : List (ℕ × ℚ × ℚ × (Fin n → ℚ) × ℚ) := []
  for m in c.modes, i in [0:c.modes.size] do
    checkVector s!"modes[{i}]" #[m.lo, m.hi] 2
    let lo := m.lo.toRat
    let hi := m.hi.toRat
    let k := m.mode
    unless decide (1 ≤ k ∧ k ≤ n) do throw s!"modes[{i}]: mode must be from 1 to {n}"
    unless decide (0 ≤ lo ∧ lo < hi) do throw s!"modes[{i}]: need 0 ≤ lo < hi"
    match negCount (K - lamLo lo • M) with
    | none => throw s!"mode {k}: K − σM has a zero pivot near {showDec lo 6} Hz; move lo a little"
    | some c => unless decide (c + 1 ≤ k) do
        throw s!"mode {k}: {c} frequencies lie below {showDec lo 6} Hz, so frequency {k} is \
          below it"
    match negCount (K - lamHi hi • M) with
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
      let v : Fin n → ℚ := fun j => (sh.getD j.1 ⟨0, 1⟩).toRat
      let mac := mc.toRat
      unless negCount (K - lamLo lo • M) == some (k - 1) do
        throw s!"mode {k}: for a shape, exactly {k - 1} frequencies must lie below \
          {showDec lo 6} Hz (mode {k} alone in the range)"
      unless negCount (K - lamHi hi • M) == some k do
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
  if h : Kᵀ = K ∧ ldlOk M = true ∧ (∀ c ∈ claims, claimOk K M c.1 c.2.1 c.2.2 = true) ∧
      Mᵀ = M ∧ ∀ s ∈ shapes, shapeOk K M s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 = true then
    return ⟨n, K, M, claims, h.1, h.2.1, h.2.2.1, shapes, h.2.2.2.1, h.2.2.2.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyModeFrequencies` it. -/
def verifyModeFrequenciesJson (s : String) : Except String VerifiedModeFrequencies := do
  let j ← Json.parse s
  let c ← fromJson? (α := ModeFrequenciesLit) j
  verifyModeFrequencies c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreModeFrequencies

open Englib.Run Englib.Cert

/-- Checks `mode-frequencies` certificates. -/
def checkModeFrequencies : KindCheck := .simple fun contents => do
  let V ← verifyModeFrequenciesJson contents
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
