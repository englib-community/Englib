/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.SOS.Defs

/-!
# Polynomial Lyapunov functions in discrete time: definitions

The definitions of `Englib.Core.Dynamics.Lyapunov.SOSDiscrete` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace MvPoly

/-- The map `f` as a family of polynomials indexed by `Nat` (the zero polynomial beyond `n`). -/
def fext {n : Nat} (f : Fin n → MvPoly) (i : Nat) : MvPoly := if h : i < n then f ⟨i, h⟩ else []

end MvPoly

open MvPoly

/-- A discrete-time SOS certificate over `Rat`: the model's `DTSOSCert` (`DTSOSCertQ.toCert`);
written by hand. -/
structure DTSOSCertQ (n m₁ m₂ m₃ : Nat) where
  /-- The Lyapunov function, a polynomial. -/
  V : MvPoly
  /-- Lower bound: `V(x) ≥ ε |x|²`. -/
  eps : Rat
  /-- Decay factor per step: `V(f(x)) ≤ ρ V(x)`. -/
  rho : Rat
  /-- The level `c` of the region `V(x) ≤ c` (unused without multiplier). -/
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
  /-- Monomials of the multiplier (none for a global certificate). -/
  z₃ : Fin m₃ → List Nat
  /-- Factor of `Q₃`. -/
  L₃ : Fin m₃ → Fin m₃ → Rat
  /-- Diagonal of `Q₃`. -/
  D₃ : Fin m₃ → Rat

namespace DTSOSCertQ

variable {n m₁ m₂ m₃ : Nat}

/-- The multiplier `s = z₃ᵀ Q₃ z₃`. -/
def mult (c : DTSOSCertQ n m₁ m₂ m₃) : MvPoly := gramQ c.z₃ (MatQ.ldl c.L₃ c.D₃)

/-- The polynomial `V − ε |x|²`. -/
def lowerPoly (c : DTSOSCertQ n m₁ m₂ m₃) : MvPoly := add c.V (smul (-c.eps) (sqNorm n))

/-- The polynomial `ρ V − V∘f − s·(c − V)`. -/
def stepPoly (f : Fin n → MvPoly) (c : DTSOSCertQ n m₁ m₂ m₃) : MvPoly :=
  add (add (smul c.rho c.V) (smul (-1) (comp c.V (fext f))))
    (smul (-1) (mul c.mult (add (const c.level) (smul (-1) c.V))))

/-- Validity of a discrete SOS certificate for `x[k+1] = f(x[k])`: the model's
`DTSOSCert.Valid` (`DTSOSCertQ.valid_iff`); written by hand. -/
def Valid (f : Fin n → MvPoly) (c : DTSOSCertQ n m₁ m₂ m₃) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho ≤ 1 ∧ (∀ i, 0 ≤ c.D₁ i) ∧ (∀ i, 0 ≤ c.D₂ i) ∧
    (∀ i, 0 ≤ c.D₃ i) ∧
    eqv c.lowerPoly (gramQ c.z₁ (MatQ.ldl c.L₁ c.D₁)) = true ∧
    eqv (c.stepPoly f) (gramQ c.z₂ (MatQ.ldl c.L₂ c.D₂)) = true

instance (f : Fin n → MvPoly) (c : DTSOSCertQ n m₁ m₂ m₃) : Decidable (c.Valid f) := by
  unfold Valid; infer_instance

end DTSOSCertQ

end Englib
