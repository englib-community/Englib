/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Poly.Multi.Defs
public import Englib.Core.MatQ.Defs

/-!
# Polynomial Lyapunov functions by sums of squares: definitions

The definitions of `Englib.Core.Dynamics.Lyapunov.SOS` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace MvPoly

/-- The exponents of `xᵢ^k`. -/
def unitExp (i k : Nat) : List Nat := List.replicate i 0 ++ [k]

/-- `|x|² = x₀² + ⋯ + x_{n−1}²`. -/
def sqNorm (n : Nat) : MvPoly := (List.finRange n).map fun i => (1, unitExp i.val 2)

/-- The Lie derivative `∇V · f = Σᵢ (∂V/∂xᵢ) fᵢ`. -/
def lie {n : Nat} (V : MvPoly) (f : Fin n → MvPoly) : MvPoly :=
  (List.finRange n).flatMap fun i => mul (pd i.val V) (f i)

end MvPoly

open MvPoly

/-- An SOS Lyapunov certificate over `Rat` (Gram factors as functions): the model's
`SOSLyapunovCert` (`SOSLyapunovCertQ.toCert`); written by hand. -/
structure SOSLyapunovCertQ (n m₁ m₂ : Nat) where
  /-- The Lyapunov function, a polynomial. -/
  V : MvPoly
  /-- Lower bound: `V(x) ≥ ε |x|²`. -/
  eps : Rat
  /-- Decay rate: `V̇ ≤ −2α V` (`α = 0` allowed). -/
  alpha : Rat
  /-- Monomials of the first Gram form. -/
  z₁ : Fin m₁ → List Nat
  /-- Factor of `Q₁`. -/
  L₁ : Fin m₁ → Fin m₁ → Rat
  /-- Diagonal of `Q₁ = L₁ diag(D₁) L₁ᵀ`. -/
  D₁ : Fin m₁ → Rat
  /-- Monomials of the second Gram form. -/
  z₂ : Fin m₂ → List Nat
  /-- Factor of `Q₂`. -/
  L₂ : Fin m₂ → Fin m₂ → Rat
  /-- Diagonal of `Q₂ = L₂ diag(D₂) L₂ᵀ`. -/
  D₂ : Fin m₂ → Rat

namespace SOSLyapunovCertQ

variable {n m₁ m₂ : Nat}

/-- The polynomial `V − ε |x|²`. -/
def lowerPoly (c : SOSLyapunovCertQ n m₁ m₂) : MvPoly := add c.V (smul (-c.eps) (sqNorm n))

/-- The polynomial `−∇V · f − 2α V`. -/
def decayPoly (f : Fin n → MvPoly) (c : SOSLyapunovCertQ n m₁ m₂) : MvPoly :=
  add (smul (-1) (lie c.V f)) (smul (-2 * c.alpha) c.V)

/-- Validity of an SOS Lyapunov certificate for `ẋ = f(x)`: the model's
`SOSLyapunovCert.Valid` (`SOSLyapunovCertQ.valid_iff`); written by hand. -/
def Valid (f : Fin n → MvPoly) (c : SOSLyapunovCertQ n m₁ m₂) : Prop :=
  0 < c.eps ∧ 0 ≤ c.alpha ∧ (∀ i, 0 ≤ c.D₁ i) ∧ (∀ i, 0 ≤ c.D₂ i) ∧
    eqv c.lowerPoly (gramQ c.z₁ (MatQ.ldl c.L₁ c.D₁)) = true ∧
    eqv (c.decayPoly f) (gramQ c.z₂ (MatQ.ldl c.L₂ c.D₂)) = true

instance (f : Fin n → MvPoly) (c : SOSLyapunovCertQ n m₁ m₂) : Decidable (c.Valid f) := by
  unfold Valid; infer_instance

end SOSLyapunovCertQ

/-- A region-of-attraction SOS certificate over `Rat`: the model's `SOSRegionCert`
(`SOSRegionCertQ.toCert`); written by hand. -/
structure SOSRegionCertQ (n m₁ m₂ m₃ : Nat) where
  /-- The Lyapunov function, a polynomial. -/
  V : MvPoly
  /-- Lower bound: `V(x) ≥ ε |x|²`. -/
  eps : Rat
  /-- Decay rate inside the region: `V̇ ≤ −2α V` (`α = 0` allowed). -/
  alpha : Rat
  /-- The level `c`: the region is `V(x) < c`. -/
  level : Rat
  /-- Monomials of the first Gram form. -/
  z₁ : Fin m₁ → List Nat
  /-- Factor of `Q₁`. -/
  L₁ : Fin m₁ → Fin m₁ → Rat
  /-- Diagonal of `Q₁`. -/
  D₁ : Fin m₁ → Rat
  /-- Monomials of the second Gram form. -/
  z₂ : Fin m₂ → List Nat
  /-- Factor of `Q₂`. -/
  L₂ : Fin m₂ → Fin m₂ → Rat
  /-- Diagonal of `Q₂`. -/
  D₂ : Fin m₂ → Rat
  /-- Monomials of the multiplier. -/
  z₃ : Fin m₃ → List Nat
  /-- Factor of `Q₃`. -/
  L₃ : Fin m₃ → Fin m₃ → Rat
  /-- Diagonal of `Q₃`. -/
  D₃ : Fin m₃ → Rat

namespace SOSRegionCertQ

variable {n m₁ m₂ m₃ : Nat}

/-- The multiplier `s = z₃ᵀ Q₃ z₃`. -/
def mult (c : SOSRegionCertQ n m₁ m₂ m₃) : MvPoly := gramQ c.z₃ (MatQ.ldl c.L₃ c.D₃)

/-- The polynomial `V − ε |x|²`. -/
def lowerPoly (c : SOSRegionCertQ n m₁ m₂ m₃) : MvPoly := add c.V (smul (-c.eps) (sqNorm n))

/-- The polynomial `−∇V·f − 2αV − s·(c − V)`. -/
def regionPoly (f : Fin n → MvPoly) (c : SOSRegionCertQ n m₁ m₂ m₃) : MvPoly :=
  add (add (smul (-1) (lie c.V f)) (smul (-2 * c.alpha) c.V))
    (smul (-1) (mul c.mult (add (const c.level) (smul (-1) c.V))))

/-- Validity of a region-of-attraction certificate for `ẋ = f(x)`: the model's
`SOSRegionCert.Valid` (`SOSRegionCertQ.valid_iff`); written by hand. -/
def Valid (f : Fin n → MvPoly) (c : SOSRegionCertQ n m₁ m₂ m₃) : Prop :=
  0 < c.eps ∧ 0 ≤ c.alpha ∧ (∀ i, 0 ≤ c.D₁ i) ∧ (∀ i, 0 ≤ c.D₂ i) ∧ (∀ i, 0 ≤ c.D₃ i) ∧
    eqv c.lowerPoly (gramQ c.z₁ (MatQ.ldl c.L₁ c.D₁)) = true ∧
    eqv (c.regionPoly f) (gramQ c.z₂ (MatQ.ldl c.L₂ c.D₂)) = true

instance (f : Fin n → MvPoly) (c : SOSRegionCertQ n m₁ m₂ m₃) : Decidable (c.Valid f) := by
  unfold Valid; infer_instance

end SOSRegionCertQ

end Englib
