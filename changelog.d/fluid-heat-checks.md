- Fluid and thermal: three new kinds. `vortex-shedding` (wind cannot set a cylinder into
  resonance, with a margin), `pipe-insulation` (heat lost per metre of an insulated pipe, with
  a warning below the critical radius; `Conduction.lossPerLength`) and `venturi-flow` (a
  flowmeter passes a flow between two values). Core: exact square root bounds
  (`Core.Elementary.Sqrt`), now used by `orbit-transfer` too. Producers in
  `englib_cert.fluid_checks`, example `examples/python/fluid_heat_checks.py`.
