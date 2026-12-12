# Certificate checkers (mirroring the modules above)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Cert.Basic` | shared JSON helpers (exact rationals, shape checks, untrusted small inverses) | — |
| `Cert.Civil.Truss.Equilibrium` | JSON equilibrium certificates, `VerifiedTruss` | soundness by construction |
| `Cert.Civil.Beam.Design`, `Cert.Civil.Frame.Equilibrium`, `Cert.Civil.Frame.Space` | JSON beam, plane frame and space frame certificates | soundness by construction |
| `Cert.Civil.Truss.Design` | JSON design certificates (equilibrium + member checks) | soundness by construction |
| `Cert.Civil.Truss.Stability` | JSON stability / mechanism / assembly certificates | soundness by construction |
| `Cert.Core.Dynamics.Lyapunov` | JSON Lyapunov certificates (discrete and continuous time) | soundness by construction |
| `Cert.Core.Dynamics.Controllability` | JSON controllability and observability certificates | soundness by construction |
| `Cert.Civil.Hydraulic.PipeNetwork`, `Cert.Electrical.Power.DCPowerFlow` | JSON pipe network and DC power flow certificates | soundness by construction |
| `Cert.Resources.Nuclear.KEff`, `Cert.Resources.Nuclear.Validation`, `Cert.Resources.Nuclear.CoreCooling`, `Cert.Resources.Nuclear.SteamGenerator`, `Cert.Resources.Nuclear.Containment`, `Cert.Resources.Nuclear.PressureEquipment`, `Cert.Resources.Nuclear.WorkerDose`, `Cert.Resources.Nuclear.Decay` | JSON multiplication factor, validation, core cooling, steam generator, containment, pressure equipment, worker dose and radioactive-decay certificates | soundness by construction |
| `Cert.FluidThermal.Fluid.Pump`, `Cert.FluidThermal.Fluid.Turbulent`, `Cert.FluidThermal.Heat.HeatExchanger` | JSON pump, pipe loss and heat exchanger certificates | soundness by construction |
| `Cert.Electrical.Circuits.Network` | JSON circuit certificates | soundness by construction |
| `Cert.Control.Drift`, `Cert.Electrical.Power.Storage` | JSON drift and storage certificates | soundness by construction |
| `Cert.Civil.Geotech.Footing`, `Cert.Building.HeatLoss` | JSON footing and heat loss certificates | soundness by construction |
| `Cert.Chemical.Flash` | JSON flash certificates | soundness by construction |
| `Cert.Core.Uncertainty` | JSON tolerance certificates | soundness by construction |
| `Cert.Civil.Concrete.Section`, `Cert.Civil.Concrete.Interaction` | JSON concrete section and interaction certificates | soundness by construction |
| `Cert.Manufacturing.Schedule` | JSON schedule certificates | soundness by construction |
| `Cert.Manufacturing.DimensionChain` | JSON dimension-chain certificates | soundness by construction |
| `Cert.Core.FlowBalance`, `Cert.Electronics.Netlist`, `Cert.Building.ModelReferences`, `Cert.Manufacturing.FeatureControl`, `Cert.Electronics.Equivalence`, `Cert.Electronics.Arithmetic`, `Cert.Electronics.Property` | JSON flow-network-balance, logic-schematic, model-references, feature-control logic-equivalence, logic-arithmetic and logic-property certificates | soundness by construction |
| `Cert.Maritime.Floating` | JSON floating certificates | soundness by construction |
| `Cert.Civil.Cable.Cable` | JSON cable certificates | soundness by construction |
| `Cert.Civil.Seismic.Storeys` | JSON storeys certificates | soundness by construction |
| `Cert.Electronics.Logic` | JSON logic certificates | soundness by construction |
| `Cert.Electronics.Amplifier` | JSON amplifier certificates | soundness by construction |
| `Cert.Manufacturing.Queue` | JSON queue certificates | soundness by construction |
| `Cert.Manufacturing.Quality` | JSON sampling certificates | soundness by construction |
| `Cert.Biomedical.Dosing` | JSON dosing certificates | soundness by construction |
| `Cert.Electrical.Power.ACGrid` | JSON ac-grid certificates | soundness by construction |
| `Cert.Electrical.Power.CircuitTopology` | JSON circuit-topology certificates | soundness by construction |
| `Cert.Mechanical.Machine.Spring` | JSON spring certificates | soundness by construction |
| `Cert.Mechanical.Machine.Group` | JSON joint-group certificates | soundness by construction |
| `Cert.Control.PID` | JSON pid certificates | soundness by construction |
| `Cert.Chemical.Equilibrium` | JSON chemical-equilibrium certificates | soundness by construction |
| `Cert.Chemical.Distillation` | JSON column certificates | soundness by construction |
| `Cert.Automotive.Braking` | JSON braking certificates | soundness by construction |
| `Cert.Communications.Routing` | JSON route certificates | soundness by construction |
| `Cert.Practice.Budget` | JSON budget certificates (mass, power, cost) | soundness by construction |
| `Cert.Practice.Requirements` | JSON requirements certificates; the certificates they cite are checked too | soundness by construction |
| `Cert.Practice.FMEA` | JSON FMEA certificates | soundness by construction |
| `Cert.Practice.Derating` | JSON derating certificates; parts no longer made are flagged | soundness by construction |
| `Cert.Practice.OperatingRange` | JSON operating-range certificates | soundness by construction |
| `Cert.Practice.FaultSpread` | JSON fault-spread certificates; a refusal gives the path | soundness by construction |
| `Cert.Practice.Testability` | JSON testability certificates | soundness by construction |
| `Cert.Mechanical.Machine.Bolts` | JSON bolt certificates with catalog names in and out | soundness by construction |
| `Cert.Practice.ToolRoom` | JSON tool-room certificates | soundness by construction |
| `Cert.Practice.SpannerSwing` | JSON spanner-swing certificates | soundness by construction |
| `Cert.Practice.Assembly` | JSON assembly certificates | soundness by construction |
| `Cert.Practice.Availability` | JSON availability certificates | soundness by construction |
| `Cert.Practice.Spares` | JSON spares certificates | soundness by construction |
| `Cert.Civil.Construction.Lifts` | JSON lift certificates | soundness by construction |
| `Cert.Manufacturing.Capability` | JSON machine certificates | soundness by construction |
| `Cert.Practice.EndOfLife` | JSON end-of-life certificates | soundness by construction |
| `Cert.Practice.MixUps` | JSON mix-up certificates | soundness by construction |
| `Cert.Practice.TradeOff` | JSON trade-off certificates | soundness by construction |
| `Cert.Practice.SinglePoints` | JSON single-point certificates | soundness by construction |
| `Cert.Practice.CalibrationChain` | JSON calibration-chain certificates | soundness by construction |
| `Cert.Practice.UncertaintyBudget` | JSON uncertainty-budget certificates | soundness by construction |
| `Cert.Practice.Risk` | JSON risk certificates | soundness by construction |
| `Cert.Building.Quantities` | JSON bill certificates | soundness by construction |
| `Cert.Core.Water` | JSON water certificates | soundness by construction |
| `Cert.Core.SteamBalance` | JSON boiler and turbine certificates | soundness by construction |
| `Cert.Core.WetSteam` | JSON wet steam certificates | soundness by construction |
| `Cert.Electrical.Cable.VoltageDrop`, `Cert.Electrical.Power.Photovoltaic`, `Cert.Communications.ErlangB`, `Cert.Building.Clash` | JSON cables, solar string, Erlang and clash certificates | soundness by construction |
| `Cert.Communications.FibreLink`, `Cert.Civil.Timber.Joist`, `Cert.Building.Reverberation`, `Cert.Mechanical.Pressure.ThinVessel`, `Cert.Civil.Geotech.EarthPressure` | JSON fibre link budget, joist deflection, room reverberation, thin pressure vessel, retaining wall certificates | soundness by construction |
| `Cert.Materials.Fracture`, `Cert.Mechanical.Machine.Bearing` | JSON crack size, bearing life certificates | soundness by construction |
| `Cert.Aerospace.WeightBalance`, `Cert.Environmental.HazardQuotient`, `Cert.Geomatic.Shoelace`, `Cert.Nanotechnology.AtomicLayer`, `Cert.OtherEngineering.Irrigation`, `Cert.IndustrialBiotech.Aeration`, `Cert.EnvironmentalBiotech.Bioremediation` | JSON aircraft weight and balance, hazard index, parcel area, atomic layer deposition, irrigation, aeration, remediation time certificates | soundness by construction |
| `Cert.Automotive.Following`, `Cert.Biomedical.Ramp`, `Cert.Practice.Margin`, `Cert.Maritime.FreshWater`, `Cert.Finance.Loan` | JSON following distance, wheelchair ramp, capacity and demand, draught in fresh water, loan repayment certificates | soundness by construction |
| `Cert.Geomatic.Traverse`, `Cert.Environmental.Runoff`, `Cert.EnvironmentalBiotech.Compost`, `Cert.OtherEngineering.Conveyor`, `Cert.Aerospace.ThinWall`, `Cert.IndustrialBiotech.PCR`, `Cert.Nanotechnology.Bragg` | JSON traverse closure, runoff coefficient, compost C:N ratio, belt conveyor, torsion of a thin-walled box, PCR amplification, Bragg mirror layers certificates | soundness by construction |
| `Cert.OtherEngineering.Sprayer`, `Cert.Aerospace.StallSpeed`, `Cert.IndustrialBiotech.Sterilization`, `Cert.Maritime.Deadweight`, `Cert.Automotive.Grade`, `Cert.EnvironmentalBiotech.Biogas`, `Cert.Geomatic.Contour`, `Cert.Finance.BreakEven`, `Cert.Biomedical.ScaffoldOxygen`, `Cert.Materials.ThermalShock`, `Cert.Control.MotionProfile`, `Cert.Electronics.Divider`, `Cert.Environmental.Recycling`, `Cert.Practice.Contingency`, `Cert.Nanotechnology.Landauer` | JSON sprayer application rate, stall speed, sterilization, deadweight and cargo, climbing a grade, biogas energy, height by interpolation, break-even quantity, oxygen in a tissue scaffold, thermal shock, trapezoidal move, voltage divider tolerance, recycling rate, risk contingency, quantum conductance certificates | soundness by construction |
| `Cert.Core.LinearSystem`, `Cert.Core.SparseSystem`, `Cert.Core.PlasticCollapse`, `Cert.Core.LinearProgram`, `Cert.Core.PolygonSection`, `Cert.Core.ModalCombination`, `Cert.Core.FormulaCases` | JSON linear system and sparse system error bound, plastic collapse, optimal plan, cross-section, modal combination, case table certificates | soundness by construction |
| `Cert.Core.Combinations` | JSON load combinations certificates | soundness by construction |
| `Cert.Core.Robust` | JSON robust formula check certificates | soundness by construction |
| `Cert.Core.PotentialNetwork` | JSON networks from solver output certificates | soundness by construction |
| `Cert.Core.Buckling` | JSON buckling load factor certificates | soundness by construction |
| `Cert.Core.Root` | JSON root of an equation certificates | soundness by construction |
| `Cert.Core.Trajectory` | JSON trajectory certificates | soundness by construction |
| `Cert.Materials.Fatigue` | JSON fatigue certificates | soundness by construction |
| `Cert.Mechanical.Vibration.Frequency`, `Cert.Mechanical.Vibration.Forced`, `Cert.Mechanical.Vibration.Decay`, `Cert.Mechanical.Statics.Equilibrium` | JSON natural-frequency, forced-vibration, decay and static-equilibrium certificates | soundness by construction |
| `Cert.Finance.CashFlow` | JSON cash-flow certificates | soundness by construction |

1821 theorems in about 63,100 lines of Lean (`scripts/module_stats.py`). CI audits the axioms of all ~4,700
declarations (`scripts/CheckAxioms.lean`).
