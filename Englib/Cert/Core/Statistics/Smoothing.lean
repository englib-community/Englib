/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Statistics.Binomial.Defs
public import Englib.Core.Statistics.Smoothing.Defs

/-!
# Randomized smoothing: a radius from noisy samples (JSON)

A `smoothing-radius` certificate is about a classifier of any kind and size, asked `samples` times
about an input with Gaussian noise added, which answered the same class `hits` times:

```json
{ "kind": "smoothing-radius", "samples": 10000, "hits": 9700, "sigma": 0.5, "radius": 0.8,
  "bound": 0.05, "risk": 0.001 }
```

The claim: at confidence `1 − risk`, that class stays the most frequent answer to noisy copies of
**every** input within `radius` (Euclidean distance) of the given one. `bound` is a bound of how
often the classifier gives another answer. The checker verifies that the samples show it
(`Englib.Core.Statistics.Binomial`), and that it is small enough for the radius
(`Englib.Core.Statistics.Smoothing`).

## Main definitions

* `Cert.VerifiedSmoothing`, `Cert.verifySmoothingJson`.

## Main statements

* `Cert.VerifiedSmoothing.rejects` (in `Englib.Cert.Core.Statistics.Smoothing.Meaning`): **if some
  input within the radius lost the class, so many hits had a probability at most `risk`**.

## Tags

certificate, JSON, randomized smoothing, robustness, confidence bound
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) `smoothing-radius` certificate. -/
structure SmoothingLit where
  /-- Must be `"smoothing-radius"`. -/
  kind : String
  /-- The number of noisy copies of the input that were classified. -/
  samples : Nat
  /-- How many of them got the class. -/
  hits : Nat
  /-- The standard deviation of the noise added to each coordinate. -/
  sigma : RatLit
  /-- The claimed radius, in Euclidean distance. -/
  radius : RatLit
  /-- A bound of the probability of another answer. -/
  bound : RatLit
  /-- The risk: the confidence is `1 − risk`. -/
  risk : RatLit
  /-- The cells of the computation of the normal distribution function (default 200). -/
  cells : Option Nat := none
  /-- A name for the classifier or the input (optional). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- The bound of the other answers is small enough for the radius: `Φ(radius / sigma)` is at most
`1 − bound`. -/
def radiusOk (cells : Nat) (sigma radius bound : Rat) : Bool :=
  match Smoothing.PhiUp cells (radius / sigma) with
  | some q => decide (q ≤ 1 - bound)
  | none => false

/-- A verified `smoothing-radius` certificate. -/
structure VerifiedSmoothing where
  /-- The number of samples. -/
  samples : Nat
  /-- The number of hits. -/
  hits : Nat
  /-- The standard deviation of the noise. -/
  sigma : Rat
  /-- The radius. -/
  radius : Rat
  /-- The bound of the other answers. -/
  bound : Rat
  /-- The risk. -/
  risk : Rat
  /-- The cells. -/
  cells : Nat
  /-- **Proof**: there is noise, and the bound is not negative. -/
  pos : 0 < sigma ∧ 0 ≤ bound
  /-- **Proof**: the samples show the bound. -/
  tail : Statistics.tailOk samples (samples - hits) bound risk = true
  /-- **Proof**: the bound gives the radius. -/
  radius_ok : radiusOk cells sigma radius bound = true

/-- Validate a raw `smoothing-radius` certificate. -/
def verifySmoothing (c : SmoothingLit) : Except String VerifiedSmoothing := do
  unless c.kind = "smoothing-radius" do
    throw s!"kind: expected \"smoothing-radius\", got \"{c.kind}\""
  checkVector "sigma, radius, bound, risk" #[c.sigma, c.radius, c.bound, c.risk] 4
  let sigma := c.sigma.toRat
  let radius := c.radius.toRat
  let bound := c.bound.toRat
  let risk := c.risk.toRat
  let cells := c.cells.getD 200
  unless 0 < c.samples do throw "samples: at least one"
  unless c.hits ≤ c.samples do throw s!"hits: {c.hits} hits in {c.samples} samples"
  unless decide (0 < radius) do throw s!"radius: {showShort radius} must be above 0"
  unless decide (0 < risk ∧ risk < 1) do
    throw s!"risk: {showShort risk} must be between 0 and 1 (the confidence is 1 − risk)"
  unless decide (bound < 1 / 2) do
    throw s!"bound: {showShort bound} must be below 1/2 (the class must win)"
  if hp : 0 < sigma ∧ 0 ≤ bound then
    if ht : Statistics.tailOk c.samples (c.samples - c.hits) bound risk = true then
      if hr : radiusOk cells sigma radius bound = true then
        return ⟨c.samples, c.hits, sigma, radius, bound, risk, cells, hp, ht, hr⟩
      else
        match Smoothing.PhiUp cells (radius / sigma) with
        | none => throw s!"cells: {cells} are too few for radius / sigma = \
            {showShort (radius / sigma)}"
        | some q => throw s!"radius: it needs the class with probability {showShort q}, and \
            the bound shows {showShort (1 - bound)}"
    else
      throw s!"bound: if another answer came with probability {showShort bound}, at most \
        {c.samples - c.hits} of {c.samples} would have probability \
        {showShort (Statistics.binomCdfUp c.samples (c.samples - c.hits) bound)}, above the risk \
        {showShort risk}: give a larger bound, or more samples"
  else throw "sigma, bound: sigma must be above 0, and bound at least 0"

/-- `verifySmoothing` of a certificate's JSON value. -/
def verifySmoothingOfJson (j : Json) : Except String VerifiedSmoothing := do
  let cert ← fromJson? (α := SmoothingLit) j
  verifySmoothing cert

/-- Parse a JSON string and `verifySmoothing` it. -/
def verifySmoothingJson (s : String) : Except String VerifiedSmoothing := do
  let j ← Json.parse s
  verifySmoothingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreStatisticsSmoothing

open Englib.Run Englib.Cert

/-- Checks `smoothing-radius` certificates. -/
def checkSmoothing : KindCheck := .json fun j => do
  let V ← verifySmoothingOfJson j
  pure ("robust",
    s!"  (at confidence {showShort (1 - V.risk)}, the class stays the most frequent answer to \
      noisy copies of every input within {showShort V.radius}: {V.hits} hits in \
      {V.samples} samples; ",
    ["the samples are independent, with Gaussian noise of standard deviation sigma on each \
        coordinate (a random generator that is good enough)",
      "the class was chosen before these samples, or from others",
      "the answers were counted as they came, one certificate from these samples",
      "the claim is about the smoothed classifier (the most frequent answer to noisy copies), \
        which is the one to deploy",
      "a distance within the radius means that the input means the same"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "smoothing-radius", check := checkSmoothing,
    help := "  kind = smoothing-radius: the most frequent answer of a classifier of any size\n" ++
      "    to noisy inputs stays the same within a radius, at a confidence\n" }]

end Englib.Cert.Kinds.CoreStatisticsSmoothing
