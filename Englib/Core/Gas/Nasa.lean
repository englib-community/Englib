/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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

/-- The molar gas constant used by the report (NASA TP-2002-211556, list of symbols):
`8.314510 J/(mol·K)`. -/
def R : ℚ := 8.314510

/-- A gas: its chemical formula, molar mass (g/mol), enthalpy of formation at 298.15 K (J/mol)
and its coefficients by temperature range, lowest first. -/
structure Species where
  /-- Chemical formula. -/
  name : String
  /-- Molar mass, g/mol. -/
  molarMass : ℚ
  /-- Enthalpy of formation at 298.15 K, J/mol. -/
  formation : ℚ
  /-- The coefficients, by temperature range, lowest first. -/
  pieces : List Nasa7

/-- The first range of the gas that holds the temperature, if any. -/
def Species.piece (g : Species) (T : ℚ) : Option Nasa7 :=
  g.pieces.find? fun c => decide (c.InRange T)

/-- A gas of the catalog by its chemical formula. -/
def Species.find? (name : String) (l : List Species) : Option Species :=
  l.find? (·.name == name)

/-- Ar (argon), from NASA TP-2002-211556, Appendix D (sources named there:
Ref-Elm. Moore,1971. Gordon,1999.) -/
def argon : Species where
  name := "Ar"
  molarMass := 39.9480000
  formation := 0.000
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := 0.000000000e0, a2 := 0.000000000e0, a3 := 2.500000000e0,
      a4 := 0.000000000e0, a5 := 0.000000000e0, a6 := 0.000000000e0,
      a7 := 0.000000000e0, b1 := -7.453750000e2, b2 := 4.379674910e0 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := 2.010538475e1, a2 := -5.992661070e-2, a3 := 2.500069401e0,
      a4 := -3.992141160e-8, a5 := 1.205272140e-11, a6 := -1.819015576e-15,
      a7 := 1.078576636e-19, b1 := -7.449939610e2, b2 := 4.379180110e0 } ]

/-- CH4 (methane), from NASA TP-2002-211556, Appendix D (sources named there:
Gurvich,1991 pt1 p44 pt2 p36.) -/
def methane : Species where
  name := "CH4"
  molarMass := 16.0424600
  formation := -74600.000
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := -1.766850998e5, a2 := 2.786181020e3, a3 := -1.202577850e1,
      a4 := 3.917619290e-2, a5 := -3.619054430e-5, a6 := 2.026853043e-8,
      a7 := -4.976705490e-12, b1 := -2.331314360e4, b2 := 8.904322750e1 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := 3.730042760e6, a2 := -1.383501485e4, a3 := 2.049107091e1,
      a4 := -1.961974759e-3, a5 := 4.727313040e-7, a6 := -3.728814690e-11,
      a7 := 1.623737207e-15, b1 := 7.532066910e4, b2 := -1.219124889e2 } ]

/-- CO (carbonMonoxide), from NASA TP-2002-211556, Appendix D (sources named there:
Gurvich,1979 pt1 p25 pt2 p29.) -/
def carbonMonoxide : Species where
  name := "CO"
  molarMass := 28.0101000
  formation := -110535.196
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := 1.489045326e4, a2 := -2.922285939e2, a3 := 5.724527170e0,
      a4 := -8.176235030e-3, a5 := 1.456903469e-5, a6 := -1.087746302e-8,
      a7 := 3.027941827e-12, b1 := -1.303131878e4, b2 := -7.859241350e0 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := 4.619197250e5, a2 := -1.944704863e3, a3 := 5.916714180e0,
      a4 := -5.664282830e-4, a5 := 1.398814540e-7, a6 := -1.787680361e-11,
      a7 := 9.620935570e-16, b1 := -2.466261084e3, b2 := -1.387413108e1 } ]

/-- CO2 (carbonDioxide), from NASA TP-2002-211556, Appendix D (sources named there:
Gurvich,1991 pt1 p27 pt2 p24.) -/
def carbonDioxide : Species where
  name := "CO2"
  molarMass := 44.0095000
  formation := -393510.000
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := 4.943650540e4, a2 := -6.264116010e2, a3 := 5.301725240e0,
      a4 := 2.503813816e-3, a5 := -2.127308728e-7, a6 := -7.689988780e-10,
      a7 := 2.849677801e-13, b1 := -4.528198460e4, b2 := -7.048279440e0 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := 1.176962419e5, a2 := -1.788791477e3, a3 := 8.291523190e0,
      a4 := -9.223156780e-5, a5 := 4.863676880e-9, a6 := -1.891053312e-12,
      a7 := 6.330036590e-16, b1 := -3.908350590e4, b2 := -2.652669281e1 } ]

/-- H2 (hydrogen), from NASA TP-2002-211556, Appendix D (sources named there:
Ref-Elm. Gurvich,1978 pt1 p103 pt2 p31.) -/
def hydrogen : Species where
  name := "H2"
  molarMass := 2.0158800
  formation := 0.000
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := 4.078323210e4, a2 := -8.009186040e2, a3 := 8.214702010e0,
      a4 := -1.269714457e-2, a5 := 1.753605076e-5, a6 := -1.202860270e-8,
      a7 := 3.368093490e-12, b1 := 2.682484665e3, b2 := -3.043788844e1 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := 5.608128010e5, a2 := -8.371504740e2, a3 := 2.975364532e0,
      a4 := 1.252249124e-3, a5 := -3.740716190e-7, a6 := 5.936625200e-11,
      a7 := -3.606994100e-15, b1 := 5.339824410e3, b2 := -2.202774769e0 } ]

/-- H2O (water), from NASA TP-2002-211556, Appendix D (sources named there:
Hf:Cox,1989. Woolley,1987. TRC(10/88) tuv25.) -/
def water : Species where
  name := "H2O"
  molarMass := 18.0152800
  formation := -241826.000
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := -3.947960830e4, a2 := 5.755731020e2, a3 := 9.317826530e-1,
      a4 := 7.222712860e-3, a5 := -7.342557370e-6, a6 := 4.955043490e-9,
      a7 := -1.336933246e-12, b1 := -3.303974310e4, b2 := 1.724205775e1 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := 1.034972096e6, a2 := -2.412698562e3, a3 := 4.646110780e0,
      a4 := 2.291998307e-3, a5 := -6.836830480e-7, a6 := 9.426468930e-11,
      a7 := -4.822380530e-15, b1 := -1.384286509e4, b2 := -7.978148510e0 } ]

/-- N2 (nitrogen), from NASA TP-2002-211556, Appendix D (sources named there:
Ref-Elm. Gurvich,1978 pt1 p280 pt2 p207.) -/
def nitrogen : Species where
  name := "N2"
  molarMass := 28.0134000
  formation := 0.000
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := 2.210371497e4, a2 := -3.818461820e2, a3 := 6.082738360e0,
      a4 := -8.530914410e-3, a5 := 1.384646189e-5, a6 := -9.625793620e-9,
      a7 := 2.519705809e-12, b1 := 7.108460860e2, b2 := -1.076003744e1 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := 5.877124060e5, a2 := -2.239249073e3, a3 := 6.066949220e0,
      a4 := -6.139685500e-4, a5 := 1.491806679e-7, a6 := -1.923105485e-11,
      a7 := 1.061954386e-15, b1 := 1.283210415e4, b2 := -1.586640027e1 } ]

/-- O2 (oxygen), from NASA TP-2002-211556, Appendix D (sources named there:
Ref-Elm. Gurvich,1989 pt1 p94 pt2 p9.) -/
def oxygen : Species where
  name := "O2"
  molarMass := 31.9988000
  formation := 0.000
  pieces := [
    { tlo := 200.000, thi := 1000.000,
      a1 := -3.425563420e4, a2 := 4.847000970e2, a3 := 1.119010961e0,
      a4 := 4.293889240e-3, a5 := -6.836300520e-7, a6 := -2.023372700e-9,
      a7 := 1.039040018e-12, b1 := -3.391454870e3, b2 := 1.849699470e1 },
    { tlo := 1000.000, thi := 6000.000,
      a1 := -1.037939022e6, a2 := 2.344830282e3, a3 := 1.819732036e0,
      a4 := 1.267847582e-3, a5 := -2.188067988e-7, a6 := 2.053719572e-11,
      a7 := -8.193467050e-16, b1 := -1.689010929e4, b2 := 1.738716506e1 } ]

/-- The gases of this file. -/
def catalog : List Species :=
  [argon, methane, carbonMonoxide, carbonDioxide, hydrogen, water, nitrogen, oxygen]

end Gas

end Englib
