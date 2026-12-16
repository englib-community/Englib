/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Machine.Fasteners.Defs
public import Englib.Core.Elementary.Trig

/-!
# Metric screws and bolts: sizes, strength classes, and the pull a bolt takes

Metric screws are named by their diameter: `M10` is 10 mm across, with the usual ("coarse")
thread pitch of 1.5 mm; `M10x1.25` is the same diameter with a fine pitch. Their strength is
named by a *property class* such as `8.8`: the first number times 100 is the tensile strength
in MPa (800), and the product of the two numbers times 10 is the yield strength (640).

A bolt pulled along its axis breaks through the threaded part. Its *stress area* is
`π/4 (d − 0.9382 P)²`, with `d` the diameter and `P` the pitch.

## Main definitions

* `Fasteners.Thread`, `Fasteners.threads`: the catalog of metric threads, M1 to M64, coarse
  and fine.
* `Fasteners.PropertyClass`, `Fasteners.classes`: the property classes 4.6 to 12.9.
* `Fasteners.stressAreaLo`: a fraction at most the stress area (using a fraction below π).
* `Fasteners.tensionCapacity`: what `n` bolts take in tension, at yield, divided by a safety
  factor.

## Main statements

* `Fasteners.stressAreaLo_le`: **the fraction is at most the true stress area.**

## Sources

Thread sizes and pitches: ISO 261/262 (1998) as listed on
https://en.wikipedia.org/wiki/ISO_metric_screw_thread (read 2026-12-09). The stress-area
formula and the reading of the class names are common, consolidated engineering knowledge
(ISO 898-1): the class name gives *nominal* strengths, and the standard's minimum values differ
slightly for some sizes (for example 8.8 above M16). Both catalogs are `secondary`: still to be
checked against the standards.

## Tags

screw, bolt, metric thread, ISO 261, property class, ISO 898-1, catalog

## Summary

- Contents: metric threads M1–M64 and bolt classes 4.6–12.9 (catalogs)
- Results: **the stress area used is at most the true one**

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib.Fasteners

/-- **The fraction is at most the true stress area.** -/
theorem stressAreaLo_le (t : Thread) :
    (stressAreaLo t : ℝ) ≤ Real.pi / 4 * ((t.d : ℝ) - stressPitchFactor * t.pitch) ^ 2 := by
  have h := TrigBounds.piLo_lt
  have hsq : (0 : ℝ) ≤ ((t.d : ℝ) - stressPitchFactor * t.pitch) ^ 2 := sq_nonneg _
  simp only [stressAreaLo]
  push_cast
  nlinarith

end Englib.Fasteners
