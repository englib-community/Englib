/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Gas.Nasa.Defs
public import Englib.Core.Gas

/-!
# NASA Glenn coefficients of common gases (data)

The coefficients of eight gases, from B. J. McBride, M. J. Zehe and S. Gordon, *NASA Glenn
Coefficients for Calculating Thermodynamic Properties of Individual Species*, NASA
TP-2002-211556, NASA Glenn Research Center, 2002, Appendix D (the file `thermo.inp`), each with
its first two temperature ranges (200 K to 1000 K, 1000 K to 6000 K). The numbers were read from
the report by a program, not typed; the tests (`Tests/Gas.lean`) check them against the report's
Table B1 at 298.15 K (heat capacity, entropy, enthalpy of formation), which they match to every
digit printed there. The sources the report names for each gas are in its docstring.

## Main definitions

* `Gas.R`: the molar gas constant used by the report.
* `Gas.Species`: a gas: name, molar mass, coefficients by range.
* `Gas.nitrogen`, `Gas.oxygen`, `Gas.argon`, `Gas.carbonDioxide`, `Gas.water`,
  `Gas.carbonMonoxide`, `Gas.hydrogen`, `Gas.methane`; `Gas.catalog`.

## Implementation notes

Ideal gases at low pressure (see `Englib.Core.Gas`). The ranges above 6000 K are not included.
Two ranges meet at 1000 K only approximately; `Species.piece` takes the first range that holds
the temperature.

## Tags

NASA polynomials, thermodynamic data, ideal gas

## Summary

- Contents: NASA Glenn coefficients of N₂, O₂, Ar, CO₂, H₂O, CO, H₂, CH₄, 200 K to 6000 K
- Results: data, checked against the report's table at 298.15 K
-/

@[expose] public section

namespace Englib

namespace Gas

end Gas

end Englib
