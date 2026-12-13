/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Switched systems and jitter

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Switched systems and jitter -/

/-- Two modes, `x ← x/2` and `x ← −x/2`, switched at will: `V(x) = x²` shrinks by `1/4` at
every step, whatever the mode. -/
def halfModes : Fin 2 → Matrix (Fin 1) (Fin 1) ℚ := ![!![1/2], !![-1/2]]

/-- The common certificate: `P = 1`, `ε = 1`, `ρ = 1/4`. -/
def halfSwitched : StateSpace.SwitchedLyapunovCert (Fin 2) (Fin 1) ℚ where
  P := 1
  eps := 1
  rho := 1/4
  L₁ := 1
  D₁ := ![0]
  L₂ := fun _ => 1
  D₂ := fun _ => ![0]

/-- Kernel-checked validity for both modes. -/
theorem halfSwitched_valid : halfSwitched.Valid halfModes := by decide +kernel

open Matrix in
/-- Hence every trajectory goes to zero, for every switching sequence. -/
example {s : ℕ → Fin 2} {x : ℕ → Fin 1 → ℚ} (hx : ∀ k, x (k + 1) = halfModes (s k) *ᵥ x k) :
    Filter.Tendsto (fun k => x k 0) Filter.atTop (nhds 0) :=
  halfSwitched_valid.tendsto_zero hx 0

/-- With a faster claimed rate, `ρ = 1/8`, it is refused. -/
example : ¬ ({ halfSwitched with rho := 1/8, D₂ := fun _ => ![-1/8] } :
    StateSpace.SwitchedLyapunovCert (Fin 2) (Fin 1) ℚ).Valid halfModes := by decide +kernel

open Matrix in
/-- Bounded uncertain parameters: the same certificate covers `x[k+1] = a[k] x[k]` for any gain
`a[k]` between `−1/2` and `1/2`, changing at every step (each is in the hull of the modes). -/
example {a : ℕ → ℚ} (ha : ∀ k, a k ∈ Set.Icc (-1/2 : ℚ) (1/2)) {x : ℕ → Fin 1 → ℚ}
    (hx : ∀ k, x (k + 1) = !![a k] *ᵥ x k) (k : ℕ) :
    x k 0 ^ 2 ≤ (1/4) ^ k * quadForm 1 (x 0) / 1 := by
  refine halfSwitched_valid.sq_le_of_mem_convexHull (fun k => ?_) hx k 0
  have hseg : segment ℚ (halfModes 1) (halfModes 0) ⊆ convexHull ℚ (Set.range halfModes) :=
    segment_subset_convexHull ⟨1, rfl⟩ ⟨0, rfl⟩
  apply hseg
  obtain ⟨h1, h2⟩ := ha k
  refine ⟨1/2 - a k, 1/2 + a k, by linarith, by linarith, by ring, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [halfModes]
  ring

end Englib.Tests
