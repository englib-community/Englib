- Core: ideal gases with heat capacities that change with temperature (`Core.Gas`): NASA Glenn
  polynomials, with the enthalpy proved to be the antiderivative of the heat capacity and the
  entropy that of `c_p/T`, and exact bounds at any rational temperature; the coefficients of
  N₂, O₂, Ar, CO₂, H₂O, CO, H₂ and CH₄ from NASA TP-2002-211556, checked against its Table B1
  (`Core.Gas.Nasa`); ideal mixtures (`Core.Gas.Mixture`). New kind `gas-heating` (heat and
  entropy change of a gas mixture flow), producer `gas_heating_certificate`, example
  `examples/python/gas_heating.py`.
