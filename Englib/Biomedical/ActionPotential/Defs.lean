/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Activation time, action potential duration and conduction velocity (definitions)

The quantities that cardiac simulations and experiments compare, read off sampled voltage
traces, over `Rat`, so that the checker runs them without Mathlib. The theorems are in
`Englib.Biomedical.ActionPotential`.

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

namespace Englib.ActionPotential

/-- A sample of a voltage trace: time and voltage (any units, the same for the whole trace). -/
abbrev Sample := Rat × Rat

/-- The times of a trace increase strictly. -/
def Increasing : List Sample → Prop
  | p :: q :: rest => p.1 < q.1 ∧ Increasing (q :: rest)
  | _ => True

/-- `Increasing` is decidable. -/
def decIncreasing : (s : List Sample) → Decidable (Increasing s)
  | p :: q :: rest =>
    haveI := decIncreasing (q :: rest)
    inferInstanceAs (Decidable (p.1 < q.1 ∧ Increasing (q :: rest)))
  | [] => isTrue trivial
  | [_] => isTrue trivial

instance (s : List Sample) : Decidable (Increasing s) := decIncreasing s

/-- The first crossing of `θ` from below: the first two consecutive samples `p`, `q` with
`p.2 < θ ≤ q.2`, when every sample before `q` is below `θ`; `none` when the trace starts at or
above `θ` or never reaches it. -/
def crossUp (θ : Rat) : List Sample → Option (Sample × Sample)
  | p :: q :: rest =>
    if p.2 < θ then (if θ ≤ q.2 then some (p, q) else crossUp θ (q :: rest)) else none
  | _ => none

/-- The first crossing of `θ` from above: the first two consecutive samples `p`, `q` with
`q.2 ≤ θ < p.2`, when every sample before `q` is above `θ`. -/
def crossDown (θ : Rat) : List Sample → Option (Sample × Sample)
  | p :: q :: rest =>
    if θ < p.2 then (if q.2 ≤ θ then some (p, q) else crossDown θ (q :: rest)) else none
  | _ => none

/-- The time at which the straight line from `p` to `q` takes the value `θ`. -/
def lerpTime (θ : Rat) (p q : Sample) : Rat := p.1 + (θ - p.2) * (q.1 - p.1) / (q.2 - p.2)

/-- **Activation time**: the first time the trace, linearly interpolated between samples,
reaches `θ` from below (Niederer et al., Phil. Trans. R. Soc. A 369 (2011) 4331–4351,
Section 3(f): the time the membrane potential passes through 0 mV upon first activation, so
`θ = 0` mV there). -/
def activation (θ : Rat) (s : List Sample) : Option Rat :=
  (crossUp θ s).map fun c => lerpTime θ c.1 c.2

/-- The largest voltage of a trace (`0` for an empty one). -/
def peak : List Sample → Rat
  | [] => 0
  | p :: rest => rest.foldl (fun m q => max m q.2) p.2

/-- The trace from its first sample at the peak on. -/
def fromPeak (s : List Sample) : List Sample := s.dropWhile fun p => decide (p.2 < peak s)

/-- The level of repolarization `x` (`9/10` for APD90): `peak − x (peak − rest)`, the resting
value being the voltage of the first sample. -/
def repLevel (x : Rat) (s : List Sample) : Rat := peak s - x * (peak s - (s.headD (0, 0)).2)

/-- **Repolarization time** at `x`: the first time after the peak the interpolated trace reaches
the level `repLevel x` from above. -/
def repolarization (x : Rat) (s : List Sample) : Option Rat :=
  (crossDown (repLevel x s) (fromPeak s)).map fun c => lerpTime (repLevel x s) c.1 c.2

/-- **Action potential duration** `APD_x`: repolarization time at `x` minus activation time at
`θ`. Conventions differ between studies (activation at a threshold or at the steepest upstroke,
rest taken before the stimulus or at the end); this one is stated here and nowhere else. -/
def apd (θ x : Rat) (s : List Sample) : Option Rat :=
  match activation θ s, repolarization x s with
  | some a, some r => some (r - a)
  | _, _ => none

/-- The squared distance between two points. -/
def dist2 (a b : List Rat) : Rat := (List.zipWith (fun x y => (x - y) ^ 2) a b).sum

/-- **The conduction velocity check**, decided with squares: `Δt > 0`, `0 ≤ c − tol`, and
`(c − tol)² Δt² ≤ d² ≤ (c + tol)² Δt²`, so that `|c − d / Δt| ≤ tol` with `d = √d²`
(`ActionPotential.velocityOk_sound`). -/
def VelocityOk (d2 dt c tol : Rat) : Prop :=
  0 < dt ∧ 0 ≤ tol ∧ 0 ≤ c - tol ∧ (c - tol) ^ 2 * dt ^ 2 ≤ d2 ∧ d2 ≤ (c + tol) ^ 2 * dt ^ 2

instance (d2 dt c tol : Rat) : Decidable (VelocityOk d2 dt c tol) := by
  unfold VelocityOk; infer_instance

end Englib.ActionPotential
