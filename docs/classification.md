# Classification

Made by `scripts/classification.py`: change `classification.json`, not this page.

Englib sorts its models in three levels:

1. **division**: engineering (code 40), and a few neighbours;
2. **group**: four digits, one folder each;
3. **field**: six digits, one for each model.

The names and codes come from Australian and New Zealand Standard Research Classification (ANZSRC) 2020, Fields of Research, release of 24 October 2025. Australian Bureau of Statistics and Stats NZ. Licence: Creative Commons Attribution 4.0 (CC BY 4.0). Names unchanged; the folders and the choice of a field for each module are by Englib.

[Official page](https://www.abs.gov.au/statistics/classifications/australian-and-new-zealand-standard-research-classification-anzsrc/2020). A model that fits several fields has the closest one.

**231 of 229 fields have a model so far.** The empty ones are ideas for your next contribution.

| Group | Folder | Fields with a model | Models |
|---|---|---|---|
| 4001 Aerospace engineering | `Englib/Aerospace/` | 8 of 8 | 21 |
| 4002 Automotive engineering | `Englib/Automotive/` | 6 of 6 | 28 |
| 4003 Biomedical engineering | `Englib/Biomedical/` | 12 of 12 | 33 |
| 4004 Chemical engineering | `Englib/Chemical/` | 12 of 12 | 27 |
| 4005 Civil engineering | `Englib/Civil/` | 14 of 14 | 67 |
| 4006 Communications engineering | `Englib/Communications/` | 9 of 9 | 23 |
| 4007 Control engineering, mechatronics and robotics | `Englib/Control/` | 12 of 12 | 76 |
| 4008 Electrical engineering | `Englib/Electrical/` | 9 of 9 | 31 |
| 4009 Electronics, sensors and digital hardware | `Englib/Electronics/` | 14 of 14 | 43 |
| 4010 Engineering practice and education | `Englib/Practice/` | 7 of 7 | 55 |
| 4011 Environmental engineering | `Englib/Environmental/` | 7 of 7 | 29 |
| 4012 Fluid mechanics and thermal engineering | `Englib/FluidThermal/` | 14 of 14 | 26 |
| 4013 Geomatic engineering | `Englib/Geomatic/` | 7 of 7 | 27 |
| 4014 Manufacturing engineering | `Englib/Manufacturing/` | 14 of 14 | 44 |
| 4015 Maritime engineering | `Englib/Maritime/` | 6 of 6 | 25 |
| 4016 Materials engineering | `Englib/Materials/` | 12 of 12 | 32 |
| 4017 Mechanical engineering | `Englib/Mechanical/` | 9 of 9 | 61 |
| 4018 Nanotechnology | `Englib/Nanotechnology/` | 11 of 11 | 24 |
| 4019 Resources engineering and extractive metallurgy | `Englib/Resources/` | 9 of 9 | 47 |
| 4099 Other engineering | `Englib/OtherEngineering/` | 4 of 4 | 28 |
| 3106 Industrial biotechnology | `Englib/IndustrialBiotech/` | 8 of 8 | 25 |
| 3302 Building | `Englib/Building/` | 8 of 8 | 28 |
| 3502 Banking, finance and investment | `Englib/Finance/` | 10 of 10 | 28 |
| 4103 Environmental biotechnology | `Englib/EnvironmentalBiotech/` | 7 of 7 | 24 |

## 4001 Aerospace engineering

| Field | Models |
|---|---|
| 400101 Aerospace materials | `Aerospace.LightTie`, `Aerospace.LightTie.Defs` |
| 400102 Aerospace structures | `Aerospace.ThinWall`, `Aerospace.ThinWall.Defs` |
| 400103 Aircraft performance and flight control systems | `Aerospace.Range`, `Aerospace.StallSpeed`, `Aerospace.StallSpeed.Defs` |
| 400104 Avionics | `Aerospace.AirData` |
| 400105 Flight dynamics | `Aerospace.Flight`, `Aerospace.Glide`, `Aerospace.Glide.Defs`, `Aerospace.TurnRadius` |
| 400106 Hypersonic propulsion and hypersonic aerothermodynamics | `Aerospace.Stagnation`, `Aerospace.Stagnation.Defs` |
| 400107 Satellite, space vehicle and missile design and testing | `Aerospace.EclipseBattery`, `Aerospace.EclipseBattery.Defs`, `Aerospace.RocketThrust`, `Aerospace.RocketThrust.Defs`, `Aerospace.Transfer` |
| 400199 Aerospace engineering not elsewhere classified | `Aerospace.WeightBalance`, `Aerospace.WeightBalance.Defs` |

## 4002 Automotive engineering

| Field | Models |
|---|---|
| 400201 Automotive combustion and fuel engineering | `Automotive.FuelUse`, `Automotive.FuelUse.Defs` |
| 400202 Automotive engineering materials | `Automotive.Lightweight`, `Automotive.Lightweight.Defs` |
| 400203 Automotive mechatronics and autonomous systems | `Automotive.Following`, `Automotive.Following.Defs` |
| 400204 Automotive safety engineering | `Automotive.Braking`, `Automotive.Braking.Defs`, `Automotive.Cornering`, `Automotive.Cornering.Defs`, `Automotive.CrashPulse`, `Automotive.CrashPulse.Defs`, `Automotive.Rollover`, `Automotive.Rollover.Defs` |
| 400205 Hybrid and electric vehicles and powertrains | `Automotive.ChargeTime`, `Automotive.ChargeTime.Defs`, `Automotive.Electric`, `Automotive.Electric.Defs`, `Automotive.Regen`, `Automotive.Regen.Defs`, `Automotive.RoadLoad`, `Automotive.RoadLoad.Defs` |
| 400299 Automotive engineering not elsewhere classified | `Automotive.Gearing`, `Automotive.Gearing.Defs`, `Automotive.Grade`, `Automotive.Grade.Defs`, `Automotive.Tyre`, `Automotive.Tyre.Defs` |

## 4003 Biomedical engineering

| Field | Models |
|---|---|
| 400301 Biofabrication | `Biomedical.Bioprinting` |
| 400302 Biomaterials | `Biomedical.StressShielding`, `Biomedical.StressShielding.Defs` |
| 400303 Biomechanical engineering | `Biomedical.Biomechanics`, `Biomedical.Guccione`, `Biomedical.Guccione.Defs` |
| 400304 Biomedical imaging | `Biomedical.Imaging`, `Biomedical.Imaging.Defs` |
| 400305 Biomedical instrumentation | `Biomedical.HeartRate`, `Biomedical.HeartRate.Defs` |
| 400306 Computational physiology | `Biomedical.ActionPotential`, `Biomedical.ActionPotential.Defs`, `Biomedical.BloodFlow`, `Biomedical.BloodFlow.Defs`, `Biomedical.CardiacTestProblems`, `Biomedical.Dosing`, `Biomedical.Dosing.Defs`, `Biomedical.NiedererBenchmark`, `Biomedical.NiedererBenchmark.Defs`, `Biomedical.Pharmacokinetics`, `Biomedical.Pharmacokinetics.Defs` |
| 400307 Mechanobiology | `Biomedical.Mechanostat`, `Biomedical.Mechanostat.Defs` |
| 400308 Medical devices | `Biomedical.Infusion`, `Biomedical.Infusion.Defs` |
| 400309 Neural engineering | `Biomedical.StrengthDuration`, `Biomedical.StrengthDuration.Defs` |
| 400310 Rehabilitation engineering | `Biomedical.Ramp`, `Biomedical.Ramp.Defs` |
| 400311 Tissue engineering | `Biomedical.ScaffoldOxygen`, `Biomedical.ScaffoldOxygen.Defs` |
| 400399 Biomedical engineering not elsewhere classified | `Biomedical.Dilution`, `Biomedical.Dilution.Defs` |

## 4004 Chemical engineering

| Field | Models |
|---|---|
| 400401 Carbon capture engineering (excl. sequestration) | `Chemical.CarbonCapture`, `Chemical.CarbonCapture.Defs` |
| 400402 Chemical and thermal processes in energy and combustion | `Chemical.Combustion`, `Chemical.Combustion.Defs`, `Chemical.FlameTemperature`, `Chemical.FlameTemperature.Defs` |
| 400403 Chemical engineering design | `Chemical.CostScaling` |
| 400404 Electrochemical energy storage and conversion | `Chemical.BatteryPack`, `Chemical.BatteryPack.Defs` |
| 400405 Food engineering | `Chemical.Food.ThermalProcessing` |
| 400406 Powder and particle technology | `Chemical.PackedBed`, `Chemical.PackedBed.Defs` |
| 400407 Process control and simulation | `Chemical.FirstOrder` |
| 400408 Reaction engineering (excl. nuclear reactions) | `Chemical.Equilibrium`, `Chemical.Equilibrium.Defs`, `Chemical.HotReactor`, `Chemical.Reactor`, `Chemical.Stoichiometry` |
| 400409 Separation technologies | `Chemical.Distillation`, `Chemical.Distillation.Defs`, `Chemical.Flash`, `Chemical.Flash.Defs` |
| 400410 Wastewater treatment processes | `Chemical.Sludge`, `Chemical.Sludge.Defs` |
| 400411 Water treatment processes | `Chemical.WaterTreatment`, `Chemical.WaterTreatment.Defs` |
| 400499 Chemical engineering not elsewhere classified | `Chemical.Mixing` |

## 4005 Civil engineering

| Field | Models |
|---|---|
| 400501 Architectural engineering | `Civil.Stair` |
| 400502 Civil geotechnical engineering | `Civil.Geotech.Consolidation`, `Civil.Geotech.EarthPressure`, `Civil.Geotech.EarthPressure.Defs`, `Civil.Geotech.Footing`, `Civil.Geotech.Footing.Defs`, `Civil.Geotech.Seepage` |
| 400503 Complex civil systems | `Civil.Resilience` |
| 400504 Construction engineering | `Civil.Construction.Earthwork`, `Civil.Construction.Lifts`, `Civil.Construction.Lifts.Defs` |
| 400505 Construction materials | `Civil.Materials.ConcreteMix` |
| 400506 Earthquake engineering | `Civil.Seismic.Storeys`, `Civil.Seismic.Storeys.Defs` |
| 400507 Fire safety engineering | `Civil.Evacuation`, `Civil.Evacuation.Defs`, `Civil.Fire.SteelHeating` |
| 400508 Infrastructure engineering and asset management | `Civil.Asset.Depreciation` |
| 400509 Structural dynamics | `Civil.Dynamics.Spectrum` |
| 400510 Structural engineering | `Civil.Beam.Bending`, `Civil.Beam.Buckling`, `Civil.Beam.Design`, `Civil.Beam.Design.Defs`, `Civil.Beam.Section`, `Civil.Cable.Cable`, `Civil.Cable.Cable.Defs`, `Civil.Concrete.Interaction`, `Civil.Concrete.Interaction.Defs`, `Civil.Concrete.Section`, `Civil.Concrete.Section.Defs`, `Civil.Frame.CapacityDesign`, `Civil.Frame.CapacityDesign.Defs`, `Civil.Frame.Ductile`, `Civil.Frame.Ductile.Defs`, `Civil.Frame.Equilibrium`, `Civil.Frame.Equilibrium.Defs`, `Civil.Frame.Plastic`, `Civil.Frame.Plastic.Defs`, `Civil.Frame.Space`, `Civil.Frame.Space.Defs`, `Civil.Plate.Circular`, `Civil.Steel.EN1993Compression`, `Civil.Steel.Profiles`, `Civil.Steel.Profiles.Defs`, `Civil.Truss.Assembly`, `Civil.Truss.Assembly.Defs`, `Civil.Truss.Boundary`, `Civil.Truss.Boundary.Defs`, `Civil.Truss.Determinacy`, `Civil.Truss.Equilibrium`, `Civil.Truss.Equilibrium.Defs`, `Civil.Truss.Mesh`, `Civil.Truss.Mesh.Defs`, `Civil.Truss.Statics`, `Civil.Truss.Strength`, `Civil.Truss.Strength.Defs` |
| 400511 Timber engineering | `Civil.Timber.Joist`, `Civil.Timber.Joist.Defs` |
| 400512 Transport engineering | `Civil.Traffic.Flow` |
| 400513 Water resources engineering | `Civil.Hydraulic.HeadLossLaw`, `Civil.Hydraulic.HeadLossLaw.Defs`, `Civil.Hydraulic.OpenChannel`, `Civil.Hydraulic.PipeNetwork`, `Civil.Hydraulic.PipeNetwork.Defs`, `Civil.Hydraulic.PipeNetwork.SteadyState`, `Civil.Hydrology.Reservoir` |
| 400599 Civil engineering not elsewhere classified | `Civil.Pavement` |

## 4006 Communications engineering

| Field | Models |
|---|---|
| 400601 Antennas and propagation | `Communications.Antenna`, `Communications.Antenna.Defs` |
| 400602 Data communications | `Communications.Aloha`, `Communications.Nyquist`, `Communications.Nyquist.Defs`, `Communications.Repetition`, `Communications.Repetition.Defs`, `Communications.Window`, `Communications.Window.Defs` |
| 400603 Molecular, biological, and multi-scale communications | `Communications.Diffusion`, `Communications.Diffusion.Defs` |
| 400604 Network engineering | `Communications.Queue`, `Communications.Queue.Defs`, `Communications.Routing`, `Communications.Routing.Defs` |
| 400605 Optical fibre communication systems and technologies | `Communications.FibreLink`, `Communications.FibreLink.Defs` |
| 400606 Satellite communications | `Communications.Orbit` |
| 400607 Signal processing | `Communications.Signal.Digital` |
| 400608 Wireless communication systems and technologies (incl. microwave and millimetrewave) | `Communications.Radio`, `Communications.Radio.Defs` |
| 400699 Communications engineering not elsewhere classified | `Communications.ErlangB`, `Communications.ErlangB.Defs` |

## 4007 Control engineering, mechatronics and robotics

| Field | Models |
|---|---|
| 400701 Assistive robots and technology | `Control.GravityBalance` |
| 400702 Automation engineering | `Control.Interlock` |
| 400703 Autonomous vehicle systems | `Control.PurePursuit` |
| 400704 Biomechatronics | `Control.Myoelectric` |
| 400705 Control engineering | `Control.Adaptive`, `Control.Contraction`, `Control.Delay`, `Control.Drift`, `Control.Drift.Defs`, `Control.Feedback`, `Control.FeedbackLinearization`, `Control.FeedbackLinearization.Defs`, `Control.FixedPoint`, `Control.FixedPoint.Defs`, `Control.HInfinity`, `Control.HInfinity.Continuous`, `Control.HInfinity.Continuous.Defs`, `Control.HInfinity.Defs`, `Control.HTwo`, `Control.HTwo.Continuous`, `Control.HTwo.Defs`, `Control.InvariantEllipsoid`, `Control.InvariantEllipsoid.Continuous`, `Control.InvariantEllipsoid.Continuous.Defs`, `Control.InvariantEllipsoid.Defs`, `Control.InvariantEllipsoid.DwellTime`, `Control.InvariantEllipsoid.DwellTime.Defs`, `Control.InvariantEllipsoid.Switched`, `Control.InvariantEllipsoid.Switched.Defs`, `Control.Kalman`, `Control.LQR`, `Control.LQR.Defs`, `Control.NeuralLoop`, `Control.NeuralLoop.Defs`, `Control.NeuralLoop.Flow`, `Control.NeuralLoop.Flow.Defs`, `Control.NeuralLoop.Plant`, `Control.NeuralLoop.Plant.Defs`, `Control.PID`, `Control.PID.Defs`, `Control.Passivity`, `Control.Passivity.Continuous`, `Control.Passivity.Continuous.Defs`, `Control.Passivity.Defs`, `Control.ResponseTime`, `Control.ResponseTime.Defs`, `Control.Sector`, `Control.Sector.Continuous`, `Control.Sector.Continuous.Defs`, `Control.Sector.Defs`, `Control.Sector.Popov`, `Control.Sector.Popov.Defs`, `Control.Servo`, `Control.SlidingMode`, `Control.SlidingMode.Defs`, `Control.SmallGain` |
| 400706 Field robotics | `Control.DiffDrive` |
| 400707 Manufacturing robotics | `Control.MotionProfile`, `Control.MotionProfile.Defs` |
| 400708 Mechatronics hardware design and architecture | `Control.GearRatio` |
| 400709 Medical robotics | `Control.MotionScaling` |
| 400710 Micro-manipulation | `Control.Flexure` |
| 400711 Simulation, modelling, and programming of mechatronics systems | `Control.Robotics.Arm`, `Control.Robotics.Inertia`, `Control.Robotics.Inertia.Defs`, `Control.Robotics.Motion`, `Control.Robotics.Motion.Defs`, `Control.Robotics.Pose`, `Control.Robotics.Pose.Defs`, `Control.Robotics.Separation`, `Control.Robotics.Separation.Defs`, `Control.Robotics.Speed`, `Control.Robotics.Speed.Defs`, `Control.Robotics.Torque`, `Control.Robotics.Torque.Defs` |
| 400799 Control engineering, mechatronics and robotics not elsewhere classified | `Control.RateLimiter` |

## 4008 Electrical engineering

| Field | Models |
|---|---|
| 400801 Circuits and systems | `Electrical.Circuits.MaxPower`, `Electrical.Circuits.MaxPower.Defs` |
| 400802 Electrical circuits and systems | `Electrical.Circuits.Network`, `Electrical.Circuits.Network.Defs`, `Electrical.Circuits.Transient`, `Electrical.Circuits.Waveform` |
| 400803 Electrical energy generation (incl. renewables, excl. photovoltaics) | `Electrical.Generation.Hydro`, `Electrical.Generation.Hydro.Defs` |
| 400804 Electrical energy storage | `Electrical.Power.Storage`, `Electrical.Power.Storage.Defs` |
| 400805 Electrical energy transmission, networks and systems | `Electrical.Power.ACGrid`, `Electrical.Power.ACGrid.Defs`, `Electrical.Power.Cascade`, `Electrical.Power.Cascade.Defs`, `Electrical.Power.CircuitTopology`, `Electrical.Power.CircuitTopology.Defs`, `Electrical.Power.DCPowerFlow`, `Electrical.Power.DCPowerFlow.Defs`, `Electrical.Power.Line`, `Electrical.Power.PowerFlow`, `Electrical.Power.PowerFlow.Defs`, `Electrical.Power.ThreePhase` |
| 400806 Electrical machines and drives | `Electrical.Machines.DCMotor`, `Electrical.Machines.Transformer`, `Electrical.Machines.Transformer.Defs` |
| 400807 Engineering electromagnetics | `Electrical.Electromagnetics`, `Electrical.Electromagnetics.Defs` |
| 400808 Photovoltaic power systems | `Electrical.Power.Photovoltaic`, `Electrical.Power.Photovoltaic.Defs` |
| 400899 Electrical engineering not elsewhere classified | `Electrical.Cable.VoltageDrop`, `Electrical.Cable.VoltageDrop.Defs` |

## 4009 Electronics, sensors and digital hardware

| Field | Models |
|---|---|
| 400901 Analog electronics and interfaces | `Electronics.Amplifier`, `Electronics.Amplifier.Defs`, `Electronics.Diode`, `Electronics.Filter` |
| 400902 Digital electronic devices | `Electronics.ArithAdder`, `Electronics.ArithAdder.Defs`, `Electronics.Arithmetic`, `Electronics.Arithmetic.Defs`, `Electronics.Equivalence`, `Electronics.Equivalence.Defs`, `Electronics.Logic`, `Electronics.Logic.Defs`, `Electronics.Netlist`, `Electronics.Netlist.Defs`, `Electronics.Property`, `Electronics.Property.Defs`, `Electronics.SeqEquivalence`, `Electronics.SeqEquivalence.Defs` |
| 400903 Digital processor architectures | `Electronics.Parallel`, `Electronics.Parallel.Defs` |
| 400904 Electronic device and system performance evaluation, testing and simulation | `Electronics.TestCoverage` |
| 400905 Electronic instrumentation | `Electronics.Quantizer`, `Electronics.Quantizer.Defs` |
| 400906 Electronic sensors | `Electronics.Sensor` |
| 400907 Industrial electronics | `Electronics.CurrentLoop`, `Electronics.CurrentLoop.Defs` |
| 400908 Microelectronics | `Electronics.Switching`, `Electronics.Switching.Defs` |
| 400909 Photonic and electro-optical devices, sensors and systems (excl. communications) | `Electronics.Photodiode` |
| 400910 Photovoltaic devices (solar cells) | `Electronics.SolarCell`, `Electronics.SolarCell.Defs` |
| 400911 Power electronics | `Electronics.Converter` |
| 400912 Quantum engineering systems (incl. computing and communications) | `Electronics.QuantumGates`, `Electronics.QuantumGates.Defs` |
| 400913 Radio frequency engineering | `Electronics.Matching` |
| 400999 Electronics, sensors and digital hardware not elsewhere classified | `Electronics.Components`, `Electronics.Components.Defs`, `Electronics.Divider`, `Electronics.Divider.Defs`, `Electronics.ESeries`, `Electronics.ESeries.Defs`, `Electronics.LogicLevels`, `Electronics.LogicLevels.Defs` |

## 4010 Engineering practice and education

| Field | Models |
|---|---|
| 401001 Engineering design | `Practice.Tolerance` |
| 401002 Engineering education | `Practice.Grading` |
| 401003 Engineering practice | `Practice.Estimate`, `Practice.Margin`, `Practice.Margin.Defs`, `Practice.McDc`, `Practice.McDc.Defs`, `Practice.TraceMatrix`, `Practice.TraceMatrix.Defs` |
| 401004 Humanitarian engineering | `Practice.WaterSupply` |
| 401005 Risk engineering | `Practice.Assembly`, `Practice.Assembly.Defs`, `Practice.AssuranceCase`, `Practice.Availability`, `Practice.Availability.Defs`, `Practice.Budget`, `Practice.Budget.Defs`, `Practice.CalibrationChain`, `Practice.CalibrationChain.Defs`, `Practice.Contingency`, `Practice.Contingency.Defs`, `Practice.Derating`, `Practice.Derating.Defs`, `Practice.EndOfLife`, `Practice.EndOfLife.Defs`, `Practice.FMEA`, `Practice.FMEA.Defs`, `Practice.FailureTolerance`, `Practice.FailureTolerance.Defs`, `Practice.FaultSpread`, `Practice.FaultSpread.Defs`, `Practice.MixUps`, `Practice.MixUps.Defs`, `Practice.OperatingRange`, `Practice.OperatingRange.Defs`, `Practice.Requirements`, `Practice.Risk`, `Practice.Risk.Defs`, `Practice.SinglePoints`, `Practice.SinglePoints.Defs`, `Practice.SpannerSwing`, `Practice.SpannerSwing.Defs`, `Practice.Spares`, `Practice.Spares.Defs`, `Practice.Testability`, `Practice.Testability.Defs`, `Practice.ToolRoom`, `Practice.ToolRoom.Defs`, `Practice.TradeOff`, `Practice.TradeOff.Defs`, `Practice.UncertaintyBudget`, `Practice.UncertaintyBudget.Defs` |
| 401006 Systems engineering | `Practice.Decision`, `Practice.Pareto` |
| 401099 Engineering practice and education not elsewhere classified | `Practice.Rounding` |

## 4011 Environmental engineering

| Field | Models |
|---|---|
| 401101 Air pollution modelling and control | `Environmental.AirQuality`, `Environmental.AirQuality.Defs`, `Environmental.BoxModel`, `Environmental.BoxModel.Defs`, `Environmental.Combustion`, `Environmental.Combustion.Defs`, `Environmental.Plume` |
| 401102 Environmentally sustainable engineering | `Environmental.EnergyPayback`, `Environmental.EnergyPayback.Defs`, `Environmental.Runoff`, `Environmental.Runoff.Defs` |
| 401103 Global and planetary environmental engineering | `Environmental.PlanetBalance`, `Environmental.PlanetBalance.Defs` |
| 401104 Health and ecological risk assessment | `Environmental.CancerRisk`, `Environmental.CancerRisk.Defs`, `Environmental.HazardQuotient`, `Environmental.HazardQuotient.Defs` |
| 401105 Life cycle assessment and industrial ecology | `Environmental.LifeCycle` |
| 401106 Waste management, reduction, reuse and recycling | `Environmental.CarbonNitrogen`, `Environmental.CarbonNitrogen.Defs`, `Environmental.Landfill`, `Environmental.Landfill.Defs`, `Environmental.Recycling`, `Environmental.Recycling.Defs` |
| 401199 Environmental engineering not elsewhere classified | `Environmental.DrinkingWater`, `Environmental.DrinkingWater.Defs`, `Environmental.LakeBalance`, `Environmental.LakeBalance.Defs`, `Environmental.River` |

## 4012 Fluid mechanics and thermal engineering

| Field | Models |
|---|---|
| 401201 Aerodynamics (excl. hypersonic aerodynamics) | `FluidThermal.Fluid.Drag`, `FluidThermal.Fluid.Drag.Defs` |
| 401202 Bio-fluids | `FluidThermal.Fluid.Osmosis`, `FluidThermal.Fluid.Osmosis.Defs` |
| 401203 Biomedical fluid mechanics | `FluidThermal.Fluid.Murray` |
| 401204 Computational methods in fluid flow, heat and mass transfer (incl. computational fluid dynamics) | `FluidThermal.Numerics.Upwind`, `FluidThermal.Numerics.Upwind.Defs` |
| 401205 Experimental methods in fluid flow, heat and mass transfer | `FluidThermal.Fluid.Venturi` |
| 401206 Fluid-structure interaction and aeroacoustics | `FluidThermal.Fluid.VortexShedding`, `FluidThermal.Fluid.VortexShedding.Defs` |
| 401207 Fundamental and theoretical fluid dynamics | `FluidThermal.Fluid.Gas`, `FluidThermal.Fluid.Pipe` |
| 401208 Geophysical and environmental fluid flows | `FluidThermal.Fluid.LapseRate`, `FluidThermal.Fluid.LapseRate.Defs` |
| 401209 Hydrodynamics and hydraulic engineering | `FluidThermal.Fluid.Pump`, `FluidThermal.Fluid.Pump.Defs` |
| 401210 Microfluidics and nanofluidics | `FluidThermal.Fluid.Microchannel` |
| 401211 Multiphysics flows (incl. multiphase and reacting flows) | `FluidThermal.Fluid.Settling` |
| 401212 Non-Newtonian fluid flows (incl. rheology) | `FluidThermal.Fluid.PowerLaw` |
| 401213 Turbulent flows | `FluidThermal.Fluid.Turbulent`, `FluidThermal.Fluid.Turbulent.Defs` |
| 401299 Fluid mechanics and thermal engineering not elsewhere classified | `FluidThermal.Heat.Conduction`, `FluidThermal.Heat.HeatExchanger`, `FluidThermal.Heat.HeatExchanger.Defs`, `FluidThermal.Heat.Radiation`, `FluidThermal.Heat.Radiation.Defs` |

## 4013 Geomatic engineering

| Field | Models |
|---|---|
| 401301 Cartography and digital mapping | `Geomatic.Mercator`, `Geomatic.Scale`, `Geomatic.Scale.Defs` |
| 401302 Geospatial information systems and geospatial data modelling | `Geomatic.Contour`, `Geomatic.Contour.Defs`, `Geomatic.Shoelace`, `Geomatic.Shoelace.Defs` |
| 401303 Navigation and position fixing | `Geomatic.Horizon`, `Geomatic.Horizon.Defs`, `Geomatic.Position`, `Geomatic.Position.Defs` |
| 401304 Photogrammetry and remote sensing | `Geomatic.Overlap`, `Geomatic.Overlap.Defs`, `Geomatic.Photogrammetry`, `Geomatic.Photogrammetry.Defs` |
| 401305 Satellite-based positioning | `Geomatic.Satellite` |
| 401306 Surveying (incl. hydrographic surveying) | `Geomatic.Curvature`, `Geomatic.Curvature.Defs`, `Geomatic.DistanceNetwork`, `Geomatic.DistanceNetwork.Defs`, `Geomatic.Levelling`, `Geomatic.Levelling.Defs`, `Geomatic.SlopeDistance`, `Geomatic.Traverse`, `Geomatic.Traverse.Defs` |
| 401399 Geomatic engineering not elsewhere classified | `Geomatic.Helmert`, `Geomatic.Helmert.Defs` |

## 4014 Manufacturing engineering

| Field | Models |
|---|---|
| 401401 Additive manufacturing | `Manufacturing.Additive`, `Manufacturing.Additive.Defs` |
| 401402 CAD/CAM systems | `Manufacturing.Bezier`, `Manufacturing.DimensionChain`, `Manufacturing.DimensionChain.Defs`, `Manufacturing.FeatureControl`, `Manufacturing.FeatureControl.Defs` |
| 401403 Flexible manufacturing systems | `Manufacturing.Makespan` |
| 401404 Industrial engineering | `Manufacturing.Maintenance`, `Manufacturing.Queue`, `Manufacturing.Queue.Defs`, `Manufacturing.Schedule`, `Manufacturing.Schedule.Defs` |
| 401405 Machine tools | `Manufacturing.Capability`, `Manufacturing.Capability.Defs`, `Manufacturing.Turning` |
| 401406 Machining | `Manufacturing.Machining`, `Manufacturing.Machining.Defs` |
| 401407 Manufacturing management | `Manufacturing.Inventory`, `Manufacturing.Inventory.Defs` |
| 401408 Manufacturing processes and technologies (excl. textiles) | `Core.Clearance`, `Core.Clearance.Cone`, `Manufacturing.Casting`, `Manufacturing.Casting.Defs`, `Manufacturing.Cnc`, `Manufacturing.Cnc.Defs`, `Manufacturing.Mold`, `Manufacturing.Mold.Defs`, `Manufacturing.Mold.Surface`, `Manufacturing.Mold.Surface.Defs`, `Manufacturing.Print`, `Manufacturing.Print.Defs`, `Manufacturing.Print.Rest` |
| 401409 Manufacturing safety and quality | `Manufacturing.Quality`, `Manufacturing.Quality.Defs` |
| 401410 Microtechnology | `Manufacturing.Lithography`, `Manufacturing.Lithography.Defs` |
| 401411 Packaging, storage and transportation (excl. food and agricultural products) | `Manufacturing.Packaging`, `Manufacturing.Packaging.Defs` |
| 401412 Precision engineering | `Manufacturing.Precision`, `Manufacturing.Precision.Defs` |
| 401413 Textile technology | `Manufacturing.Yarn` |
| 401499 Manufacturing engineering not elsewhere classified | `Manufacturing.OEE`, `Manufacturing.OEE.Defs` |

## 4015 Maritime engineering

| Field | Models |
|---|---|
| 401501 Marine engineering | `Maritime.Endurance`, `Maritime.Endurance.Defs`, `Maritime.Propulsion`, `Maritime.Propulsion.Defs`, `Maritime.SlowSteaming`, `Maritime.SlowSteaming.Defs` |
| 401502 Naval architecture | `Maritime.Deadweight`, `Maritime.Deadweight.Defs`, `Maritime.Floating`, `Maritime.Floating.Defs`, `Maritime.Trim`, `Maritime.Trim.Defs` |
| 401503 Ocean engineering | `Maritime.Mooring`, `Maritime.Mooring.Defs`, `Maritime.Waves` |
| 401504 Ship and platform structures (incl. maritime hydrodynamics) | `Maritime.HullGirder`, `Maritime.HullGirder.Defs` |
| 401505 Special vehicles | `Maritime.DiveDepth`, `Maritime.DiveDepth.Defs`, `Maritime.Submersible`, `Maritime.Submersible.Defs` |
| 401599 Maritime engineering not elsewhere classified | `Maritime.FreshWater`, `Maritime.FreshWater.Defs`, `Maritime.Passage`, `Maritime.Passage.Defs` |

## 4016 Materials engineering

| Field | Models |
|---|---|
| 401601 Ceramics | `Materials.Ceramics` |
| 401602 Composite and hybrid materials | `Materials.Composites`, `Materials.Composites.Defs`, `Materials.Laminate`, `Materials.Laminate.Defs` |
| 401603 Compound semiconductors | `Materials.Vegard`, `Materials.Vegard.Defs` |
| 401604 Elemental semiconductors | `Materials.Semiconductor` |
| 401605 Functional materials | `Materials.Piezo`, `Materials.Piezo.Defs` |
| 401606 Glass | `Materials.ThermalShock`, `Materials.ThermalShock.Defs` |
| 401607 Metals and alloy materials | `Materials.GrainSize` |
| 401608 Organic semiconductors | `Materials.SpaceCharge`, `Materials.SpaceCharge.Defs` |
| 401609 Polymers and plastics | `Materials.Viscoelastic` |
| 401610 Timber, pulp and paper | `Materials.WoodMoisture`, `Materials.WoodMoisture.Defs` |
| 401611 Wearable materials | `Materials.Stretchable`, `Materials.Stretchable.Defs` |
| 401699 Materials engineering not elsewhere classified | `Materials.CrackGrowth`, `Materials.CrackGrowth.Defs`, `Materials.Elasticity`, `Materials.Elasticity.Defs`, `Materials.Fatigue`, `Materials.Fatigue.Defs`, `Materials.FatigueHistory`, `Materials.FatigueHistory.Defs`, `Materials.Fracture`, `Materials.Fracture.Defs`, `Materials.Rainflow`, `Materials.Rainflow.Defs` |

## 4017 Mechanical engineering

| Field | Models |
|---|---|
| 401701 Acoustics and noise control (excl. architectural acoustics) | `Mechanical.Acoustics`, `Mechanical.NoiseExposure`, `Mechanical.NoiseExposure.Defs` |
| 401702 Dynamics, vibration and vibration control | `Mechanical.Linkage`, `Mechanical.Linkage.Defs`, `Mechanical.Linkage.Force`, `Mechanical.Linkage.Force.Defs`, `Mechanical.Linkage.Force.Search`, `Mechanical.Linkage.FourBar`, `Mechanical.Linkage.Path`, `Mechanical.Linkage.Path.Defs`, `Mechanical.Linkage.Search`, `Mechanical.Linkage.Speed`, `Mechanical.Rotor.CriticalSpeed`, `Mechanical.Rotor.CriticalSpeed.Defs`, `Mechanical.Vibration.Decay`, `Mechanical.Vibration.Decay.Defs`, `Mechanical.Vibration.Forced`, `Mechanical.Vibration.Forced.Defs`, `Mechanical.Vibration.Linear`, `Mechanical.Vibration.Linear.Defs`, `Mechanical.Vibration.Response`, `Mechanical.Vibration.Response.Defs`, `Mechanical.Vibration.Response.Search` |
| 401703 Energy generation, conversion and storage (excl. chemical and electrical) | `Mechanical.Thermal.Engine`, `Mechanical.Thermal.Rankine`, `Mechanical.Thermal.Rankine.Defs`, `Mechanical.Thermal.Refrigeration`, `Mechanical.Wind.Betz` |
| 401704 Mechanical engineering asset management | `Mechanical.Asset` |
| 401705 Microelectromechanical systems (MEMS) | `Mechanical.MEMS` |
| 401706 Numerical modelling and mechanical characterisation | `Mechanical.Numerics.Quadrature` |
| 401707 Solid mechanics | `Mechanical.Contact.Friction`, `Mechanical.Contact.Friction.Defs`, `Mechanical.Machine.Fasteners`, `Mechanical.Machine.Fasteners.Defs`, `Mechanical.Machine.Fits`, `Mechanical.Machine.Fits.Defs`, `Mechanical.Machine.Group`, `Mechanical.Machine.Group.Defs`, `Mechanical.Machine.Parts`, `Mechanical.Machine.Spring`, `Mechanical.Machine.Spring.Defs`, `Mechanical.Machine.Tools`, `Mechanical.Machine.Tools.Defs`, `Mechanical.Pressure.ThinVessel`, `Mechanical.Pressure.ThinVessel.Defs`, `Mechanical.Statics.Wrench`, `Mechanical.Statics.Wrench.Defs`, `Mechanical.Strength.PlaneStress`, `Mechanical.Strength.Shaft`, `Mechanical.Strength.ShaftStress`, `Mechanical.Strength.ShaftStress.Defs`, `Mechanical.Strength.StressField`, `Mechanical.Strength.StressField.Combination`, `Mechanical.Strength.StressField.Defs`, `Mechanical.Strength.StressField.Principal` |
| 401708 Tribology | `Mechanical.Machine.Bearing`, `Mechanical.Machine.Bearing.Defs`, `Mechanical.Machine.Belt` |
| 401799 Mechanical engineering not elsewhere classified | `Mechanical.Flywheel` |

## 4018 Nanotechnology

| Field | Models |
|---|---|
| 401801 Micro- and nanosystems | `Nanotechnology.MassSensor`, `Nanotechnology.MassSensor.Defs` |
| 401802 Molecular and organic electronics | `Nanotechnology.Landauer`, `Nanotechnology.Landauer.Defs` |
| 401803 Nanoelectromechanical systems | `Nanotechnology.Cantilever`, `Nanotechnology.Cantilever.Defs` |
| 401804 Nanoelectronics | `Nanotechnology.Box`, `Nanotechnology.Box.Defs`, `Nanotechnology.CoulombBlockade`, `Nanotechnology.CoulombBlockade.Defs` |
| 401805 Nanofabrication, growth and self assembly | `Nanotechnology.AtomicLayer`, `Nanotechnology.AtomicLayer.Defs`, `Nanotechnology.Deposition`, `Nanotechnology.Deposition.Defs` |
| 401806 Nanomanufacturing | `Nanotechnology.ChipYield` |
| 401807 Nanomaterials | `Nanotechnology.Laplace`, `Nanotechnology.Laplace.Defs`, `Nanotechnology.SizeEffects` |
| 401808 Nanometrology | `Nanotechnology.Scherrer`, `Nanotechnology.Scherrer.Defs` |
| 401809 Nanophotonics | `Nanotechnology.Bragg`, `Nanotechnology.Bragg.Defs` |
| 401810 Nanoscale characterisation | `Nanotechnology.Tunneling` |
| 401899 Nanotechnology not elsewhere classified | `Nanotechnology.SurfaceArea` |

## 4019 Resources engineering and extractive metallurgy

| Field | Models |
|---|---|
| 401901 Electrometallurgy | `Resources.Electrowinning`, `Resources.Electrowinning.Defs` |
| 401902 Geomechanics and resources geotechnical engineering | `Resources.Geomechanics.Slope`, `Resources.Geomechanics.Slope.Defs` |
| 401903 Hydrometallurgy | `Resources.Washing`, `Resources.Washing.Defs` |
| 401904 Mineral processing/beneficiation | `Resources.Mining.Balance` |
| 401905 Mining engineering | `Resources.Mining.Cutoff`, `Resources.Mining.Cutoff.Defs` |
| 401906 Nuclear engineering (incl. fuel enrichment and waste processing and storage) | `Resources.Nuclear.Containment`, `Resources.Nuclear.Containment.Defs`, `Resources.Nuclear.ContainmentTests`, `Resources.Nuclear.CoreCooling`, `Resources.Nuclear.CoreCooling.Defs`, `Resources.Nuclear.CoreDesign`, `Resources.Nuclear.CriticalitySafety`, `Resources.Nuclear.CriticalitySafety.Defs`, `Resources.Nuclear.Decay`, `Resources.Nuclear.Decay.Defs`, `Resources.Nuclear.DecayHeat`, `Resources.Nuclear.DoseLimits`, `Resources.Nuclear.DoseLimits.Defs`, `Resources.Nuclear.FuelRod`, `Resources.Nuclear.FuelUse`, `Resources.Nuclear.Guide22`, `Resources.Nuclear.KEff`, `Resources.Nuclear.KEff.Defs`, `Resources.Nuclear.LatticeBenchmarks`, `Resources.Nuclear.Multiplication`, `Resources.Nuclear.Multiplication.Defs`, `Resources.Nuclear.Plant`, `Resources.Nuclear.PointKinetics`, `Resources.Nuclear.PressureEquipment`, `Resources.Nuclear.PressureEquipment.Defs`, `Resources.Nuclear.PublishedBenchmarks`, `Resources.Nuclear.RodBenchmarks`, `Resources.Nuclear.Shielding`, `Resources.Nuclear.SteamGenerator`, `Resources.Nuclear.SteamGenerator.Defs`, `Resources.Nuclear.ThermalBenchmarks`, `Resources.Nuclear.Validation`, `Resources.Nuclear.Validation.Defs`, `Resources.Nuclear.Xenon` |
| 401907 Petroleum and reservoir engineering | `Resources.Petroleum.Inflow` |
| 401908 Pyrometallurgy | `Resources.Ellingham`, `Resources.Ellingham.Defs` |
| 401999 Resources engineering and extractive metallurgy not elsewhere classified | `Resources.Blending` |

## 4099 Other engineering

| Field | Models |
|---|---|
| 409901 Agricultural engineering | `OtherEngineering.Drying`, `OtherEngineering.Drying.Defs`, `OtherEngineering.FieldCapacity`, `OtherEngineering.FieldCapacity.Defs`, `OtherEngineering.Irrigation`, `OtherEngineering.Irrigation.Defs`, `OtherEngineering.Sprayer`, `OtherEngineering.Sprayer.Defs`, `OtherEngineering.Tractive`, `OtherEngineering.Tractive.Defs` |
| 409902 Engineering instrumentation | `OtherEngineering.Calibration`, `OtherEngineering.Calibration.Defs`, `OtherEngineering.Instrument`, `OtherEngineering.Rtd`, `OtherEngineering.Rtd.Defs`, `OtherEngineering.StrainGauge`, `OtherEngineering.StrainGauge.Defs`, `OtherEngineering.Wheatstone`, `OtherEngineering.Wheatstone.Defs` |
| 409903 Granular mechanics | `OtherEngineering.Chute`, `OtherEngineering.Chute.Defs`, `OtherEngineering.Conveyor`, `OtherEngineering.Conveyor.Defs`, `OtherEngineering.Packing`, `OtherEngineering.Packing.Defs`, `OtherEngineering.Silo` |
| 409999 Other engineering not elsewhere classified | `OtherEngineering.Similitude`, `OtherEngineering.Similitude.Defs` |

## 3106 Industrial biotechnology

| Field | Models |
|---|---|
| 310601 Biocatalysis and enzyme technology | `IndustrialBiotech.EnzymeKinetics`, `IndustrialBiotech.EnzymeKinetics.Defs`, `IndustrialBiotech.EnzymeStability` |
| 310602 Bioprocessing, bioproduction and bioproducts | `IndustrialBiotech.Aeration`, `IndustrialBiotech.Aeration.Defs`, `IndustrialBiotech.ColumnCapacity`, `IndustrialBiotech.ColumnCapacity.Defs`, `IndustrialBiotech.Diafiltration`, `IndustrialBiotech.Recovery`, `IndustrialBiotech.Recovery.Defs`, `IndustrialBiotech.YieldBalance`, `IndustrialBiotech.YieldBalance.Defs` |
| 310603 Fermentation | `IndustrialBiotech.Growth` |
| 310604 Industrial biotechnology diagnostics (incl. biosensors) | `IndustrialBiotech.Biosensor`, `IndustrialBiotech.Biosensor.Defs` |
| 310605 Industrial microbiology (incl. biofeedstocks) | `IndustrialBiotech.Monod`, `IndustrialBiotech.Monod.Defs` |
| 310606 Industrial molecular engineering of nucleic acids and proteins | `IndustrialBiotech.PCR`, `IndustrialBiotech.PCR.Defs` |
| 310607 Nanobiotechnology | `IndustrialBiotech.Nanocarrier`, `IndustrialBiotech.Nanocarrier.Defs` |
| 310699 Industrial biotechnology not elsewhere classified | `IndustrialBiotech.Fermenter`, `IndustrialBiotech.Fermenter.Defs`, `IndustrialBiotech.Sterilization`, `IndustrialBiotech.Sterilization.Defs` |

## 3302 Building

| Field | Models |
|---|---|
| 330201 Automation and technology in building and construction | `Building.Lighting`, `Building.Lighting.Defs` |
| 330202 Building construction management and project planning | `Building.EarnedValue`, `Building.EarnedValue.Defs` |
| 330203 Building industry studies | `Building.CostIndex`, `Building.CostIndex.Defs` |
| 330204 Building information modelling and management | `Building.Clash`, `Building.Clash.Defs`, `Building.ModelReferences`, `Building.ModelReferences.Defs` |
| 330205 Building organisational studies | `Building.Crew`, `Building.Crew.Defs` |
| 330206 Building science, technologies and systems | `Building.HeatLoss`, `Building.HeatLoss.Defs`, `Building.HotWater`, `Building.HotWater.Defs`, `Building.RainHarvest`, `Building.RainHarvest.Defs`, `Building.SolarGain`, `Building.SolarGain.Defs`, `Building.Ventilation`, `Building.Ventilation.Defs` |
| 330207 Quantity surveying | `Building.Quantities`, `Building.Quantities.Defs` |
| 330299 Building not elsewhere classified | `Building.Egress`, `Building.Egress.Defs`, `Building.Reverberation`, `Building.Reverberation.Defs` |

## 3502 Banking, finance and investment

| Field | Models |
|---|---|
| 350201 Environment and climate finance | `Finance.CarbonPrice`, `Finance.CarbonPrice.Defs` |
| 350202 Finance | `Finance.Bond`, `Finance.Bond.Defs`, `Finance.RealRate`, `Finance.RealRate.Defs` |
| 350203 Financial econometrics | `Finance.Returns`, `Finance.Returns.Defs` |
| 350204 Financial institutions (incl. banking) | `Finance.CapitalRatio`, `Finance.CapitalRatio.Defs`, `Finance.ExpectedLoss`, `Finance.ExpectedLoss.Defs` |
| 350205 Household finance and financial literacy | `Finance.Savings`, `Finance.Savings.Defs` |
| 350206 Insurance studies | `Finance.Insurance`, `Finance.Insurance.Defs` |
| 350207 International finance | `Finance.Parity`, `Finance.Parity.Defs` |
| 350208 Investment and risk management | `Finance.DiscountedCashFlow`, `Finance.DiscountedCashFlow.Defs`, `Finance.Loan`, `Finance.Loan.Defs`, `Finance.Portfolio`, `Finance.Portfolio.Defs` |
| 350209 Not-for-profit finance and risk | `Finance.Endowment`, `Finance.Endowment.Defs` |
| 350299 Banking, finance and investment not elsewhere classified | `Finance.BreakEven`, `Finance.BreakEven.Defs` |

## 4103 Environmental biotechnology

| Field | Models |
|---|---|
| 410301 Biodiscovery | `EnvironmentalBiotech.Screening`, `EnvironmentalBiotech.Screening.Defs` |
| 410302 Biological control | `EnvironmentalBiotech.PredatorPrey`, `EnvironmentalBiotech.PredatorPrey.Defs`, `EnvironmentalBiotech.SterileInsect`, `EnvironmentalBiotech.SterileInsect.Defs` |
| 410303 Bioremediation | `EnvironmentalBiotech.Biofilter`, `EnvironmentalBiotech.Biofilter.Defs`, `EnvironmentalBiotech.Biogas`, `EnvironmentalBiotech.Biogas.Defs`, `EnvironmentalBiotech.Bioremediation`, `EnvironmentalBiotech.Lagoon`, `EnvironmentalBiotech.Lagoon.Defs`, `EnvironmentalBiotech.Langmuir`, `EnvironmentalBiotech.Langmuir.Defs`, `EnvironmentalBiotech.Wetland` |
| 410304 Environmental biotechnology diagnostics (incl. biosensors) | `EnvironmentalBiotech.Detection`, `EnvironmentalBiotech.Detection.Defs` |
| 410305 Environmental marine biotechnology | `EnvironmentalBiotech.LightDepth` |
| 410306 Environmental nanotechnology and nanometrology | `EnvironmentalBiotech.NanoDiffusion` |
| 410399 Environmental biotechnology not elsewhere classified | `EnvironmentalBiotech.Chemostat`, `EnvironmentalBiotech.Chemostat.Defs`, `EnvironmentalBiotech.Compost`, `EnvironmentalBiotech.Compost.Defs` |
