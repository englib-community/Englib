/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Beams and frames

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Beams and frames -/

/-- Invented timber beam (N, mm): accepted at 10 N/mm², refused at 5 N/mm². -/
example :
    let beam (stress : ℚ) : Beam.Design :=
      ⟨.simple, 4000, 2, 1000, 11000, 200000000 / 3, 100, stress, 16⟩
    (beam 10).Check ∧ ¬ (beam 5).Check := by
  decide +kernel

/-- The check is about beams that exist, and bounds their deflection. -/
example (d : Beam.Design) (h : d.Check) (hs : d.support = .cantilever) :
    ∃ v s M V : ℝ → ℝ,
      Beam.Cantilever (d.modulus * d.inertia) d.span d.uniform d.point v s M V ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ d.span → v x ≤ d.deflection := by
  obtain ⟨v, s, M, V, hb⟩ := Beam.exists_cantilever (d.modulus * d.inertia) d.span d.uniform d.point
  have hf : (0 : ℝ) < d.fibre := by exact_mod_cast h.1.2.2.2.2.2
  exact ⟨v, s, M, V, hb, fun x h0 hx =>
    (Beam.Design.cantilever_ok h hs hb h0 hx (y := 0) (by simpa using hf.le)).2⟩

/-- A cantilever of length 10 with the load 8 at its end: the fixing moment is 80. -/
example :
    let F : Frame 2 1 := ⟨![0, 10], ![0, 0], ![0], ![1]⟩
    let s (m : ℚ) : Frame.State 2 1 := ⟨![0], ![8], ![m], ![0], ![0, 0], ![8, -8], ![m, 0]⟩
    F.Equilibrium (s 80) ∧ ¬ F.Equilibrium (s 79) ∧
      F.StrengthOK (s 80) ⟨![1], ![8], ![80], ![0]⟩ ∧
      ¬ F.StrengthOK (s 80) ⟨![1], ![8], ![79], ![0]⟩ := by
  decide +kernel
