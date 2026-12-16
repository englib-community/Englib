/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Modes
public import Englib.Cert.Core.Structure.Buckling

/-!
# Certificates: natural frequencies kept out of bands

```json
{ "kind": "frequency-bands",
  "K": [[...]], "M": [[...]],
  "above": {"num": 5, "den": 1},
  "bands": [ [{"num": 24, "den": 1}, {"num": 26, "den": 1}], ... ] }
```

`K` is the stiffness matrix and `M` the mass matrix (consistent units, for example N/m and kg).
`above` (optional) and `bands` (optional) are frequencies in hertz. The checker proves, with exact
fractions, that every natural frequency of `K φ = λ M φ` is above `above` and lies in none of the
bands (`Englib.Core.Modes`). Nothing else is needed from the program: the checker computes the
inverse of `M` and the `LDLᵀ` factorisations itself, and checks them exactly.

## Main definitions

* `Cert.FrequencyBandsLit`, `Cert.VerifiedFrequencyBands`, `Cert.verifyFrequencyBandsJson`.

## Main statements

* `Cert.VerifiedFrequencyBands.out_of_bands`: **no real mode has its frequency in a band**.
* `Cert.VerifiedFrequencyBands.above`: **every real mode has its frequency above `above`**.

## Tags

certificate, JSON, vibration, natural frequency, resonance, eigenvalue, LDL
-/

@[expose] public section

open Englib.Run Matrix

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FrequencyBandsLit where
  /-- Must be `"frequency-bands"`. -/
  kind : String
  /-- Stiffness matrix. -/
  K : Array (Array RatLit)
  /-- Mass matrix. -/
  M : Array (Array RatLit)
  /-- Every frequency must be above this (hertz, optional). -/
  above : Option RatLit := none
  /-- Bands `[low, high]` (hertz) that must hold no frequency. -/
  bands : Array (Array RatLit) := #[]
  deriving ToJson

instance : FromJson FrequencyBandsLit where
  fromJson? j := do
    pure { kind := ← j.getObjValAs? _ "kind", K := ← j.getObjValAs? _ "K"
           M := ← j.getObjValAs? _ "M", above := ← getOpt j "above" none
           bands := ← getOpt j "bands" #[] }

/-- The matrix `A` has an exact `LDLᵀ` factorisation with positive pivots (computed here). -/
def ldlOk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  let (l, d) := ldlCompute n fun i j => if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  decide (Stability.LDLCert A (Matrix.of fun i j => (l.getD i #[]).getD j 0)
    fun i => d.getD i 0)

lemma posDef_of_ldlOk {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (h : ldlOk A = true) :
    Stability.PosDef (A.map (Rat.castHom ℝ)) := by
  simp only [ldlOk, decide_eq_true_eq] at h
  exact (Modes.LDLCert.cast h).posDef

/-- `Z M = I`, checked entry by entry. -/
def invOk {n : ℕ} (Z M : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide ((Z * M) i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j)

lemma eq_of_invOk {n : ℕ} {Z M : Matrix (Fin n) (Fin n) ℚ} (h : invOk Z M = true) :
    Z * M = 1 := by
  simp only [invOk, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_const] at h
  ext i j
  exact h i j

/-- The band matrix `K Z K − (a + b) K + a b M`. -/
def bandMat {n : ℕ} (K M Z : Matrix (Fin n) (Fin n) ℚ) (a b : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  K * Z * K - (a + b) • K + (a * b) • M

/-- `λ` bounds of a band `[fa, fb]` in hertz: `(2 piLo fa)²` and `(2 piHi fb)²`. -/
def bandLam (fa fb : ℚ) : ℚ × ℚ := ((2 * Modes.piLo * fa) ^ 2, (2 * Modes.piHi * fb) ^ 2)

/-- A verified certificate. -/
structure VerifiedFrequencyBands where
  /-- Size. -/
  n : ℕ
  /-- Stiffness. -/
  K : Matrix (Fin n) (Fin n) ℚ
  /-- Mass. -/
  M : Matrix (Fin n) (Fin n) ℚ
  /-- Exact inverse of the mass matrix. -/
  Z : Matrix (Fin n) (Fin n) ℚ
  /-- Lowest frequency claimed (hertz), if any. -/
  above : Option ℚ
  /-- Bands (hertz). -/
  bands : List (ℚ × ℚ)
  /-- **Proof**: `Z M = I`. -/
  hZ : invOk Z M = true
  /-- **Proof**: `M` is positive definite. -/
  hM : ldlOk M = true
  /-- **Proof**: `K − σ M` is positive definite, with `σ = (2 piHi f₀)²`. -/
  hA : ∀ f0, above = some f0 → ldlOk (K - ((2 * Modes.piHi * f0) ^ 2) • M) = true
  /-- **Proof**: every band matrix is positive definite, and the bands are in order. -/
  hB : ∀ fab ∈ bands, 0 ≤ fab.1 ∧ fab.1 ≤ fab.2 ∧
    ldlOk (bandMat K M Z (bandLam fab.1 fab.2).1 (bandLam fab.1 fab.2).2) = true

/-- The stiffness matrix with real entries. -/
noncomputable def VerifiedFrequencyBands.Kr (V : VerifiedFrequencyBands) :
    Matrix (Fin V.n) (Fin V.n) ℝ := V.K.map (Rat.castHom ℝ)

/-- The mass matrix with real entries. -/
noncomputable def VerifiedFrequencyBands.Mr (V : VerifiedFrequencyBands) :
    Matrix (Fin V.n) (Fin V.n) ℝ := V.M.map (Rat.castHom ℝ)

lemma map_bandMat {n : ℕ} (K M Z : Matrix (Fin n) (Fin n) ℚ) (a b : ℚ) :
    (bandMat K M Z a b).map (Rat.castHom ℝ) =
      K.map (Rat.castHom ℝ) * Z.map (Rat.castHom ℝ) * K.map (Rat.castHom ℝ) -
        ((a : ℝ) + b) • K.map (Rat.castHom ℝ) + ((a : ℝ) * b) • M.map (Rat.castHom ℝ) := by
  have hs : ∀ (c : ℚ) (A : Matrix (Fin n) (Fin n) ℚ),
      (c • A).map (Rat.castHom ℝ) = (c : ℝ) • A.map (Rat.castHom ℝ) := by
    intro c A; ext i j; simp
  change (Rat.castHom ℝ).mapMatrix (bandMat K M Z a b) = _
  simp only [bandMat, map_add, map_sub, map_mul, RingHom.mapMatrix_apply, hs]
  push_cast
  rfl

lemma map_shift {n : ℕ} (K M : Matrix (Fin n) (Fin n) ℚ) (σ : ℚ) :
    (K - σ • M).map (Rat.castHom ℝ) = K.map (Rat.castHom ℝ) - (σ : ℝ) • M.map (Rat.castHom ℝ) := by
  ext i j; simp

/-- **No real mode has its frequency in a band**: for every band `[fa, fb]` of the certificate and
every `φ ≠ 0` with `K φ = λ M φ` and `λ ≥ 0`, the frequency `√λ / 2π` is not in `[fa, fb]`. -/
theorem VerifiedFrequencyBands.out_of_bands (V : VerifiedFrequencyBands) {fa fb : ℚ}
    (hb : (fa, fb) ∈ V.bands) {lam : ℝ} {φ : Fin V.n → ℝ} (hφ : φ ≠ 0)
    (he : V.Kr *ᵥ φ = lam • (V.Mr *ᵥ φ)) (h0 : 0 ≤ lam) :
    ¬ ((fa : ℝ) ≤ Modes.freq lam ∧ Modes.freq lam ≤ fb) := by
  obtain ⟨hfa, -, hok⟩ := V.hB _ hb
  have hZ : V.Z.map (Rat.castHom ℝ) * V.Mr = 1 := by
    rw [VerifiedFrequencyBands.Mr, ← Matrix.map_mul, eq_of_invOk V.hZ,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hB := posDef_of_ldlOk hok
  rw [map_bandMat] at hB
  have := Modes.out_of_band hZ (posDef_of_ldlOk V.hM) hB hφ he
  refine Modes.freq_out_of_band (by exact_mod_cast hfa) h0 ?_
  simpa [bandLam] using this

/-- **Every real mode has its frequency above `above`.** -/
theorem VerifiedFrequencyBands.above_ok (V : VerifiedFrequencyBands) {f0 : ℚ}
    (ha : V.above = some f0) {lam : ℝ} {φ : Fin V.n → ℝ} (hφ : φ ≠ 0)
    (he : V.Kr *ᵥ φ = lam • (V.Mr *ᵥ φ)) : (f0 : ℝ) < Modes.freq lam := by
  have hS := posDef_of_ldlOk (V.hA f0 ha)
  rw [map_shift] at hS
  have := Modes.above (posDef_of_ldlOk V.hM) hS hφ he
  exact Modes.freq_above (by simpa using this)

/-- Validate a raw `frequency-bands` certificate. -/
def verifyFrequencyBands (c : FrequencyBandsLit) : Except String VerifiedFrequencyBands := do
  unless c.kind = "frequency-bands" do
    throw s!"kind: expected \"frequency-bands\", got \"{c.kind}\""
  let n := c.K.size
  if n = 0 then throw "K: empty matrix"
  checkMatrix "K" c.K n n
  checkMatrix "M" c.M n n
  let K : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.K i j
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => entry c.M i j
  unless ldlOk M do throw "M is not positive definite (every mass matrix must be)"
  let zA ← match invertQ? ((Array.range n).map fun i => (Array.range n).map fun j => entry c.M i j)
    with
    | some z => pure z
    | none => throw "M has no inverse"
  let Z : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => (zA.getD i #[]).getD j 0
  unless invOk Z M do throw "the inverse of M is not exact"
  let above ← match c.above with
    | some f => do
      checkVector "above" #[f] 1
      unless decide (0 ≤ f.toRat) do throw "above: must be at least 0"
      unless ldlOk (K - ((2 * Modes.piHi * f.toRat) ^ 2) • M) do
        throw s!"some natural frequency may be at or below {showDec f.toRat 6} Hz"
      pure (some f.toRat)
    | none => pure none
  let mut bands : List (ℚ × ℚ) := []
  for b in c.bands, i in [0:c.bands.size] do
    checkVector s!"bands[{i}]" b 2
    let fa := b[0]!.toRat
    let fb := b[1]!.toRat
    unless decide (0 ≤ fa ∧ fa ≤ fb) do throw s!"bands[{i}]: need 0 ≤ low ≤ high"
    unless ldlOk (bandMat K M Z (bandLam fa fb).1 (bandLam fa fb).2) do
      throw s!"some natural frequency may lie in the band [{showDec fa 6}, {showDecUp fb 6}] Hz"
    bands := bands ++ [(fa, fb)]
  if h : invOk Z M = true ∧ ldlOk M = true ∧
      (∀ f0, above = some f0 → ldlOk (K - ((2 * Modes.piHi * f0) ^ 2) • M) = true) ∧
      (∀ fab ∈ bands, 0 ≤ fab.1 ∧ fab.1 ≤ fab.2 ∧
        ldlOk (bandMat K M Z (bandLam fab.1 fab.2).1 (bandLam fab.1 fab.2).2) = true) then
    return ⟨n, K, M, Z, above, bands, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyFrequencyBands` it. -/
def verifyFrequencyBandsJson (s : String) : Except String VerifiedFrequencyBands := do
  let j ← Json.parse s
  let c ← fromJson? (α := FrequencyBandsLit) j
  verifyFrequencyBands c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreModes

open Englib.Run Englib.Cert

/-- Checks `frequency-bands` certificates. -/
def checkFrequencyBands : KindCheck := .simple fun contents => do
  let V ← verifyFrequencyBandsJson contents
  let above := match V.above with
    | some f => s!"every natural frequency is above {showDec f 6} Hz"
    | none => "no lower limit asked"
  let bands := V.bands.map fun (a, b) => s!"[{showDec a 6}, {showDecUp b 6}]"
  pure ("frequencies-out-of-bands",
    s!"  ({above}{if bands.isEmpty then "" else
      s!"; none lies in {", ".intercalate bands} Hz"}; ",
    ["K and M are the right model of the structure (stiffness, mass, supports)",
      "the bands cover every exciting frequency, with margins",
      "damping and nonlinear effects are not included"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "frequency-bands", check := checkFrequencyBands }]

end Englib.Cert.Kinds.CoreModes
