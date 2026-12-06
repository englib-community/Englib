/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Core.ModeBasis
import Englib.Cert.Core.Modes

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

open Lean Matrix

namespace Englib.Cert

/-- One claim: frequency number `mode` lies in `[lo, hi)` hertz. -/
structure ModeClaimLit where
  /-- The number of the frequency, from 1 (the lowest). -/
  mode : Nat
  /-- Low end (hertz). -/
  lo : RatLit
  /-- High end (hertz). -/
  hi : RatLit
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
  let mut claims : List (ℕ × ℚ × ℚ) := []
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
  if h : Kᵀ = K ∧ ldlOk M = true ∧ ∀ c ∈ claims, claimOk K M c.1 c.2.1 c.2.2 = true then
    return ⟨n, K, M, claims, h.1, h.2.1, h.2.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyModeFrequencies` it. -/
def verifyModeFrequenciesJson (s : String) : Except String VerifiedModeFrequencies := do
  let j ← Json.parse s
  let c ← fromJson? (α := ModeFrequenciesLit) j
  verifyModeFrequencies c

end Englib.Cert
