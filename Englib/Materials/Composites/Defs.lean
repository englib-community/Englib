/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Composites: the Voigt and Reuss bounds: definitions

The definitions of `Englib.Materials.Composites` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401602`
-/

@[expose] public section

namespace Englib

namespace Composite

/-- Voigt (equal strain) estimate `Σ φᵢ Eᵢ` of `n` phases. Over `Rat`, the model's `voigt`
(`voigtQ_eq`); written by hand. -/
def voigtQ {n : Nat} (φ E : Fin n → Rat) : Rat := (List.ofFn fun i => φ i * E i).sum

/-- Reuss (equal stress) estimate `(Σ φᵢ / Eᵢ)⁻¹` of `n` phases. Over `Rat`, the model's `reuss`
(`reussQ_eq`); written by hand. -/
def reussQ {n : Nat} (φ E : Fin n → Rat) : Rat := ((List.ofFn fun i => φ i / E i).sum)⁻¹

end Composite

end Englib
