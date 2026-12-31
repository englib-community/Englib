/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# The fields that the range of validity of a kind must cover

Generated from `docs/validation.json` by `scripts/validation.py`; do not edit.

-/

@[expose] public section

namespace Englib.Cert.Range

/-- For each kind with a range of validity: the fields of its certificate whose values
the tests must cover. A kind that is not here accepts no `validity` block. -/
def required : List (String × List String) := [
  ("aeration", ["kla", "saturation", "uptake"]),
  ("ald", ["growth"]),
  ("bearing", ["rating"]),
  ("biogas", ["methaneYield", "heatingValue"]),
  ("braking", ["slowing", "speed", "reaction"]),
  ("casting-riser", ["factor"]),
  ("cornering", ["grip", "speed"]),
  ("crack", ["shape", "toughness", "stress"]),
  ("crack-growth", ["toughness"]),
  ("creep-strain", ["modulus", "timeConstant", "stress", "time"]),
  ("dc-motor-speed", ["constant", "torque"]),
  ("drag-power", ["dragCoefficient", "speed"]),
  ("dry-slope", ["friction", "depth", "gradient"]),
  ("enzyme-rate", ["vmax", "km", "substrate"]),
  ("ev-range", ["rolling", "drag", "speed"]),
  ("fibre", ["attenuation", "length"]),
  ("following", ["leaderBraking", "followerBraking", "reaction", "speed"]),
  ("grade", ["rolling", "grade"]),
  ("hall-petch", ["friction", "coefficient", "grain"]),
  ("heat-loss", ["cold", "dew"]),
  ("hydro-power", ["efficiency", "lossCoefficient", "flow", "grossHead"]),
  ("irrigation", ["kc", "et0", "efficiency"]),
  ("langmuir-uptake", ["capacity", "affinity", "concentration"]),
  ("monod-growth", ["muMax", "halfSaturation", "substrate"]),
  ("packed-bed", ["voidFraction", "particleDiameter", "speed", "density", "viscosity"]),
  ("packing-density", ["porosity"]),
  ("pcr", ["efficiency"]),
  ("pipe-insulation", ["conductivity", "outsideCoefficient", "temperatureDifference"]),
  ("plume-ground", ["spreadY", "spreadZ", "wind", "height"]),
  ("pv-string", ["beta", "tmin"]),
  ("radiation-loss", ["emissivity", "surface", "surroundings"]),
  ("retaining-wall", ["k", "friction"]),
  ("reverse-osmosis", ["permeability", "pressure", "concentration", "temperature"]),
  ("road-power", ["rolling", "drag", "speed"]),
  ("rtd-temperature", ["coefficient", "resistance"]),
  ("settling-capture", ["diameter", "viscosity", "flowSpeed"]),
  ("silo-pressure", ["friction", "depth"]),
  ("solar-gain", ["shading", "transmittance", "irradiance"]),
  ("spring", ["modulus", "correction", "allowed"]),
  ("stall", ["liftCoefficient", "density", "speed"]),
  ("strain-gauge", ["gaugeFactor", "strain"]),
  ("thermal-shock", ["modulus", "expansion", "strength", "jump"]),
  ("tractive-force", ["efficiency", "ratio"]),
  ("transformer-efficiency", ["ironLoss", "copperLoss", "load"]),
  ("venturi-flow", ["dischargeCoefficient", "beta", "pressureDifference"]),
  ("vortex-shedding", ["strouhal", "diameter"]),
  ("weibull-survival", ["referenceVolume", "referenceStress", "volume", "stress"])]

end Englib.Cert.Range
