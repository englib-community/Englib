# Classification

Made by `scripts/classification.py`: change `classification.json`, not this page.

Englib sorts its models in three levels:

1. **division**: engineering (code 40), and a few neighbours;
2. **group**: four digits, one folder each;
3. **field**: six digits, one for each model.

The names and codes come from Australian and New Zealand Standard Research Classification (ANZSRC) 2020, Fields of Research, release of 24 October 2025. Australian Bureau of Statistics and Stats NZ. Licence: Creative Commons Attribution 4.0 (CC BY 4.0). Names unchanged; the folders and the choice of a field for each module are by Englib.

[Official page](https://www.abs.gov.au/statistics/classifications/australian-and-new-zealand-standard-research-classification-anzsrc/2020). A model that fits several fields has the closest one.

**All 229 fields have a model.** Fields with few models are good places for your next contribution.

| Group | Folder | Fields with a model | Models |
|---|---|---|---|
| 4001 Aerospace engineering | `Englib/Aerospace/` | 8 of 8 | 13 |
| 4002 Automotive engineering | `Englib/Automotive/` | 6 of 6 | 14 |
| 4003 Biomedical engineering | `Englib/Biomedical/` | 12 of 12 | 15 |
| 4004 Chemical engineering | `Englib/Chemical/` | 12 of 12 | 17 |
| 4005 Civil engineering | `Englib/Civil/` | 14 of 14 | 39 |
| 4006 Communications engineering | `Englib/Communications/` | 9 of 9 | 13 |
| 4007 Control engineering, mechatronics and robotics | `Englib/Control/` | 12 of 12 | 38 |
| 4008 Electrical engineering | `Englib/Electrical/` | 9 of 9 | 17 |
| 4009 Electronics, sensors and digital hardware | `Englib/Electronics/` | 14 of 14 | 25 |
| 4010 Engineering practice and education | `Englib/Practice/` | 7 of 7 | 28 |
| 4011 Environmental engineering | `Englib/Environmental/` | 7 of 7 | 16 |
| 4012 Fluid mechanics and thermal engineering | `Englib/FluidThermal/` | 14 of 14 | 17 |
| 4013 Geomatic engineering | `Englib/Geomatic/` | 7 of 7 | 14 |
| 4014 Manufacturing engineering | `Englib/Manufacturing/` | 14 of 14 | 19 |
| 4015 Maritime engineering | `Englib/Maritime/` | 6 of 6 | 13 |
| 4016 Materials engineering | `Englib/Materials/` | 12 of 12 | 14 |
| 4017 Mechanical engineering | `Englib/Mechanical/` | 9 of 9 | 36 |
| 4018 Nanotechnology | `Englib/Nanotechnology/` | 11 of 11 | 14 |
| 4019 Resources engineering and extractive metallurgy | `Englib/Resources/` | 9 of 9 | 32 |
| 4099 Other engineering | `Englib/OtherEngineering/` | 4 of 4 | 15 |
| 3106 Industrial biotechnology | `Englib/IndustrialBiotech/` | 8 of 8 | 14 |
| 3302 Building | `Englib/Building/` | 8 of 8 | 14 |
| 3502 Banking, finance and investment | `Englib/Finance/` | 10 of 10 | 14 |
| 4103 Environmental biotechnology | `Englib/EnvironmentalBiotech/` | 7 of 7 | 14 |

## 4001 Aerospace engineering

| Field | Models |
|---|---|
| 400101 Aerospace materials | `Aerospace.LightTie` |
| 400102 Aerospace structures | `Aerospace.ThinWall` |
| 400103 Aircraft performance and flight control systems | `Aerospace.Range`, `Aerospace.StallSpeed` |
| 400104 Avionics | `Aerospace.AirData` |
| 400105 Flight dynamics | `Aerospace.Flight`, `Aerospace.Glide`, `Aerospace.TurnRadius` |
| 400106 Hypersonic propulsion and hypersonic aerothermodynamics | `Aerospace.Stagnation` |
| 400107 Satellite, space vehicle and missile design and testing | `Aerospace.EclipseBattery`, `Aerospace.RocketThrust`, `Aerospace.Transfer` |
| 400199 Aerospace engineering not elsewhere classified | `Aerospace.WeightBalance` |

## 4002 Automotive engineering

| Field | Models |
|---|---|
| 400201 Automotive combustion and fuel engineering | `Automotive.FuelUse` |
| 400202 Automotive engineering materials | `Automotive.Lightweight` |
| 400203 Automotive mechatronics and autonomous systems | `Automotive.Following` |
| 400204 Automotive safety engineering | `Automotive.Braking`, `Automotive.Cornering`, `Automotive.CrashPulse`, `Automotive.Rollover` |
| 400205 Hybrid and electric vehicles and powertrains | `Automotive.ChargeTime`, `Automotive.Electric`, `Automotive.Regen`, `Automotive.RoadLoad` |
| 400299 Automotive engineering not elsewhere classified | `Automotive.Gearing`, `Automotive.Grade`, `Automotive.Tyre` |

## 4003 Biomedical engineering

| Field | Models |
|---|---|
| 400301 Biofabrication | `Biomedical.Bioprinting` |
| 400302 Biomaterials | `Biomedical.StressShielding` |
| 400303 Biomechanical engineering | `Biomedical.Biomechanics` |
| 400304 Biomedical imaging | `Biomedical.Imaging` |
| 400305 Biomedical instrumentation | `Biomedical.HeartRate` |
| 400306 Computational physiology | `Biomedical.BloodFlow`, `Biomedical.CardiacTestProblems`, `Biomedical.Dosing`, `Biomedical.Pharmacokinetics` |
| 400307 Mechanobiology | `Biomedical.Mechanostat` |
| 400308 Medical devices | `Biomedical.Infusion` |
| 400309 Neural engineering | `Biomedical.StrengthDuration` |
| 400310 Rehabilitation engineering | `Biomedical.Ramp` |
| 400311 Tissue engineering | `Biomedical.ScaffoldOxygen` |
| 400399 Biomedical engineering not elsewhere classified | `Biomedical.Dilution` |

## 4004 Chemical engineering

| Field | Models |
|---|---|
| 400401 Carbon capture engineering (excl. sequestration) | `Chemical.CarbonCapture` |
| 400402 Chemical and thermal processes in energy and combustion | `Chemical.Combustion`, `Chemical.FlameTemperature` |
| 400403 Chemical engineering design | `Chemical.CostScaling` |
| 400404 Electrochemical energy storage and conversion | `Chemical.BatteryPack` |
| 400405 Food engineering | `Chemical.Food.ThermalProcessing` |
| 400406 Powder and particle technology | `Chemical.PackedBed` |
| 400407 Process control and simulation | `Chemical.FirstOrder` |
| 400408 Reaction engineering (excl. nuclear reactions) | `Chemical.Equilibrium`, `Chemical.HotReactor`, `Chemical.Reactor`, `Chemical.Stoichiometry` |
| 400409 Separation technologies | `Chemical.Distillation`, `Chemical.Flash` |
| 400410 Wastewater treatment processes | `Chemical.Sludge` |
| 400411 Water treatment processes | `Chemical.WaterTreatment` |
| 400499 Chemical engineering not elsewhere classified | `Chemical.Mixing` |

## 4005 Civil engineering

| Field | Models |
|---|---|
| 400501 Architectural engineering | `Civil.Stair` |
| 400502 Civil geotechnical engineering | `Civil.Geotech.Consolidation`, `Civil.Geotech.EarthPressure`, `Civil.Geotech.Footing`, `Civil.Geotech.Seepage` |
| 400503 Complex civil systems | `Civil.Resilience` |
| 400504 Construction engineering | `Civil.Construction.Earthwork`, `Civil.Construction.Lifts` |
| 400505 Construction materials | `Civil.Materials.ConcreteMix` |
| 400506 Earthquake engineering | `Civil.Seismic.Storeys` |
| 400507 Fire safety engineering | `Civil.Fire.SteelHeating` |
| 400508 Infrastructure engineering and asset management | `Civil.Asset.Depreciation` |
| 400509 Structural dynamics | `Civil.Dynamics.Spectrum` |
| 400510 Structural engineering | `Civil.Beam.Bending`, `Civil.Beam.Buckling`, `Civil.Beam.Design`, `Civil.Beam.Section`, `Civil.Cable.Cable`, `Civil.Concrete.Interaction`, `Civil.Concrete.Section`, `Civil.Frame.Equilibrium`, `Civil.Frame.Space`, `Civil.Plate.Circular`, `Civil.Steel.EN1993Compression`, `Civil.Steel.Profiles`, `Civil.Truss.Assembly`, `Civil.Truss.Boundary`, `Civil.Truss.Determinacy`, `Civil.Truss.Equilibrium`, `Civil.Truss.Mesh`, `Civil.Truss.Statics`, `Civil.Truss.Strength` |
| 400511 Timber engineering | `Civil.Timber.Joist` |
| 400512 Transport engineering | `Civil.Traffic.Flow` |
| 400513 Water resources engineering | `Civil.Hydraulic.HeadLossLaw`, `Civil.Hydraulic.OpenChannel`, `Civil.Hydraulic.PipeNetwork`, `Civil.Hydrology.Reservoir` |
| 400599 Civil engineering not elsewhere classified | `Civil.Pavement` |

## 4006 Communications engineering

| Field | Models |
|---|---|
| 400601 Antennas and propagation | `Communications.Antenna` |
| 400602 Data communications | `Communications.Aloha`, `Communications.Nyquist`, `Communications.Repetition`, `Communications.Window` |
| 400603 Molecular, biological, and multi-scale communications | `Communications.Diffusion` |
| 400604 Network engineering | `Communications.Queue`, `Communications.Routing` |
| 400605 Optical fibre communication systems and technologies | `Communications.FibreLink` |
| 400606 Satellite communications | `Communications.Orbit` |
| 400607 Signal processing | `Communications.Signal.Digital` |
| 400608 Wireless communication systems and technologies (incl. microwave and millimetrewave) | `Communications.Radio` |
| 400699 Communications engineering not elsewhere classified | `Communications.ErlangB` |

## 4007 Control engineering, mechatronics and robotics

| Field | Models |
|---|---|
| 400701 Assistive robots and technology | `Control.GravityBalance` |
| 400702 Automation engineering | `Control.Interlock` |
| 400703 Autonomous vehicle systems | `Control.PurePursuit` |
| 400704 Biomechatronics | `Control.Myoelectric` |
| 400705 Control engineering | `Control.Adaptive`, `Control.Contraction`, `Control.Delay`, `Control.Drift`, `Control.Feedback`, `Control.FeedbackLinearization`, `Control.FixedPoint`, `Control.HInfinity`, `Control.HInfinity.Continuous`, `Control.HTwo`, `Control.HTwo.Continuous`, `Control.InvariantEllipsoid`, `Control.InvariantEllipsoid.Continuous`, `Control.InvariantEllipsoid.DwellTime`, `Control.InvariantEllipsoid.Switched`, `Control.Kalman`, `Control.LQR`, `Control.PID`, `Control.Passivity`, `Control.Passivity.Continuous`, `Control.ResponseTime`, `Control.Sector`, `Control.Sector.Continuous`, `Control.Sector.Popov`, `Control.Servo`, `Control.SlidingMode`, `Control.SmallGain` |
| 400706 Field robotics | `Control.DiffDrive` |
| 400707 Manufacturing robotics | `Control.MotionProfile` |
| 400708 Mechatronics hardware design and architecture | `Control.GearRatio` |
| 400709 Medical robotics | `Control.MotionScaling` |
| 400710 Micro-manipulation | `Control.Flexure` |
| 400711 Simulation, modelling, and programming of mechatronics systems | `Control.Robotics.Arm` |
| 400799 Control engineering, mechatronics and robotics not elsewhere classified | `Control.RateLimiter` |

## 4008 Electrical engineering

| Field | Models |
|---|---|
| 400801 Circuits and systems | `Electrical.Circuits.MaxPower` |
| 400802 Electrical circuits and systems | `Electrical.Circuits.Network`, `Electrical.Circuits.Transient`, `Electrical.Circuits.Waveform` |
| 400803 Electrical energy generation (incl. renewables, excl. photovoltaics) | `Electrical.Generation.Hydro` |
| 400804 Electrical energy storage | `Electrical.Power.Storage` |
| 400805 Electrical energy transmission, networks and systems | `Electrical.Power.ACGrid`, `Electrical.Power.CircuitTopology`, `Electrical.Power.DCPowerFlow`, `Electrical.Power.Line`, `Electrical.Power.PowerFlow`, `Electrical.Power.ThreePhase` |
| 400806 Electrical machines and drives | `Electrical.Machines.DCMotor`, `Electrical.Machines.Transformer` |
| 400807 Engineering electromagnetics | `Electrical.Electromagnetics` |
| 400808 Photovoltaic power systems | `Electrical.Power.Photovoltaic` |
| 400899 Electrical engineering not elsewhere classified | `Electrical.Cable.VoltageDrop` |

## 4009 Electronics, sensors and digital hardware

| Field | Models |
|---|---|
| 400901 Analog electronics and interfaces | `Electronics.Amplifier`, `Electronics.Diode`, `Electronics.Filter` |
| 400902 Digital electronic devices | `Electronics.ArithAdder`, `Electronics.Arithmetic`, `Electronics.Equivalence`, `Electronics.Logic`, `Electronics.Netlist`, `Electronics.Property`, `Electronics.SeqEquivalence` |
| 400903 Digital processor architectures | `Electronics.Parallel` |
| 400904 Electronic device and system performance evaluation, testing and simulation | `Electronics.TestCoverage` |
| 400905 Electronic instrumentation | `Electronics.Quantizer` |
| 400906 Electronic sensors | `Electronics.Sensor` |
| 400907 Industrial electronics | `Electronics.CurrentLoop` |
| 400908 Microelectronics | `Electronics.Switching` |
| 400909 Photonic and electro-optical devices, sensors and systems (excl. communications) | `Electronics.Photodiode` |
| 400910 Photovoltaic devices (solar cells) | `Electronics.SolarCell` |
| 400911 Power electronics | `Electronics.Converter` |
| 400912 Quantum engineering systems (incl. computing and communications) | `Electronics.QuantumGates` |
| 400913 Radio frequency engineering | `Electronics.Matching` |
| 400999 Electronics, sensors and digital hardware not elsewhere classified | `Electronics.Components`, `Electronics.Divider`, `Electronics.ESeries`, `Electronics.LogicLevels` |

## 4010 Engineering practice and education

| Field | Models |
|---|---|
| 401001 Engineering design | `Practice.Tolerance` |
| 401002 Engineering education | `Practice.Grading` |
| 401003 Engineering practice | `Practice.Estimate`, `Practice.Margin` |
| 401004 Humanitarian engineering | `Practice.WaterSupply` |
| 401005 Risk engineering | `Practice.Assembly`, `Practice.Availability`, `Practice.Budget`, `Practice.CalibrationChain`, `Practice.Contingency`, `Practice.Derating`, `Practice.EndOfLife`, `Practice.FMEA`, `Practice.FaultSpread`, `Practice.MixUps`, `Practice.OperatingRange`, `Practice.Requirements`, `Practice.Risk`, `Practice.SinglePoints`, `Practice.SpannerSwing`, `Practice.Spares`, `Practice.Testability`, `Practice.ToolRoom`, `Practice.TradeOff`, `Practice.UncertaintyBudget` |
| 401006 Systems engineering | `Practice.Decision`, `Practice.Pareto` |
| 401099 Engineering practice and education not elsewhere classified | `Practice.Rounding` |

## 4011 Environmental engineering

| Field | Models |
|---|---|
| 401101 Air pollution modelling and control | `Environmental.AirQuality`, `Environmental.BoxModel`, `Environmental.Combustion`, `Environmental.Plume` |
| 401102 Environmentally sustainable engineering | `Environmental.EnergyPayback`, `Environmental.Runoff` |
| 401103 Global and planetary environmental engineering | `Environmental.PlanetBalance` |
| 401104 Health and ecological risk assessment | `Environmental.CancerRisk`, `Environmental.HazardQuotient` |
| 401105 Life cycle assessment and industrial ecology | `Environmental.LifeCycle` |
| 401106 Waste management, reduction, reuse and recycling | `Environmental.CarbonNitrogen`, `Environmental.Landfill`, `Environmental.Recycling` |
| 401199 Environmental engineering not elsewhere classified | `Environmental.DrinkingWater`, `Environmental.LakeBalance`, `Environmental.River` |

## 4012 Fluid mechanics and thermal engineering

| Field | Models |
|---|---|
| 401201 Aerodynamics (excl. hypersonic aerodynamics) | `FluidThermal.Fluid.Drag` |
| 401202 Bio-fluids | `FluidThermal.Fluid.Osmosis` |
| 401203 Biomedical fluid mechanics | `FluidThermal.Fluid.Murray` |
| 401204 Computational methods in fluid flow, heat and mass transfer (incl. computational fluid dynamics) | `FluidThermal.Numerics.Upwind` |
| 401205 Experimental methods in fluid flow, heat and mass transfer | `FluidThermal.Fluid.Venturi` |
| 401206 Fluid-structure interaction and aeroacoustics | `FluidThermal.Fluid.VortexShedding` |
| 401207 Fundamental and theoretical fluid dynamics | `FluidThermal.Fluid.Gas`, `FluidThermal.Fluid.Pipe` |
| 401208 Geophysical and environmental fluid flows | `FluidThermal.Fluid.LapseRate` |
| 401209 Hydrodynamics and hydraulic engineering | `FluidThermal.Fluid.Pump` |
| 401210 Microfluidics and nanofluidics | `FluidThermal.Fluid.Microchannel` |
| 401211 Multiphysics flows (incl. multiphase and reacting flows) | `FluidThermal.Fluid.Settling` |
| 401212 Non-Newtonian fluid flows (incl. rheology) | `FluidThermal.Fluid.PowerLaw` |
| 401213 Turbulent flows | `FluidThermal.Fluid.Turbulent` |
| 401299 Fluid mechanics and thermal engineering not elsewhere classified | `FluidThermal.Heat.Conduction`, `FluidThermal.Heat.HeatExchanger`, `FluidThermal.Heat.Radiation` |

## 4013 Geomatic engineering

| Field | Models |
|---|---|
| 401301 Cartography and digital mapping | `Geomatic.Mercator`, `Geomatic.Scale` |
| 401302 Geospatial information systems and geospatial data modelling | `Geomatic.Contour`, `Geomatic.Shoelace` |
| 401303 Navigation and position fixing | `Geomatic.Horizon`, `Geomatic.Position` |
| 401304 Photogrammetry and remote sensing | `Geomatic.Overlap`, `Geomatic.Photogrammetry` |
| 401305 Satellite-based positioning | `Geomatic.Satellite` |
| 401306 Surveying (incl. hydrographic surveying) | `Geomatic.Curvature`, `Geomatic.Levelling`, `Geomatic.SlopeDistance`, `Geomatic.Traverse` |
| 401399 Geomatic engineering not elsewhere classified | `Geomatic.Helmert` |

## 4014 Manufacturing engineering

| Field | Models |
|---|---|
| 401401 Additive manufacturing | `Manufacturing.Additive` |
| 401402 CAD/CAM systems | `Manufacturing.Bezier`, `Manufacturing.DimensionChain`, `Manufacturing.FeatureControl` |
| 401403 Flexible manufacturing systems | `Manufacturing.Makespan` |
| 401404 Industrial engineering | `Manufacturing.Maintenance`, `Manufacturing.Queue`, `Manufacturing.Schedule` |
| 401405 Machine tools | `Manufacturing.Capability`, `Manufacturing.Turning` |
| 401406 Machining | `Manufacturing.Machining` |
| 401407 Manufacturing management | `Manufacturing.Inventory` |
| 401408 Manufacturing processes and technologies (excl. textiles) | `Manufacturing.Casting` |
| 401409 Manufacturing safety and quality | `Manufacturing.Quality` |
| 401410 Microtechnology | `Manufacturing.Lithography` |
| 401411 Packaging, storage and transportation (excl. food and agricultural products) | `Manufacturing.Packaging` |
| 401412 Precision engineering | `Manufacturing.Precision` |
| 401413 Textile technology | `Manufacturing.Yarn` |
| 401499 Manufacturing engineering not elsewhere classified | `Manufacturing.OEE` |

## 4015 Maritime engineering

| Field | Models |
|---|---|
| 401501 Marine engineering | `Maritime.Endurance`, `Maritime.Propulsion`, `Maritime.SlowSteaming` |
| 401502 Naval architecture | `Maritime.Deadweight`, `Maritime.Floating`, `Maritime.Trim` |
| 401503 Ocean engineering | `Maritime.Mooring`, `Maritime.Waves` |
| 401504 Ship and platform structures (incl. maritime hydrodynamics) | `Maritime.HullGirder` |
| 401505 Special vehicles | `Maritime.DiveDepth`, `Maritime.Submersible` |
| 401599 Maritime engineering not elsewhere classified | `Maritime.FreshWater`, `Maritime.Passage` |

## 4016 Materials engineering

| Field | Models |
|---|---|
| 401601 Ceramics | `Materials.Ceramics` |
| 401602 Composite and hybrid materials | `Materials.Composites` |
| 401603 Compound semiconductors | `Materials.Vegard` |
| 401604 Elemental semiconductors | `Materials.Semiconductor` |
| 401605 Functional materials | `Materials.Piezo` |
| 401606 Glass | `Materials.ThermalShock` |
| 401607 Metals and alloy materials | `Materials.GrainSize` |
| 401608 Organic semiconductors | `Materials.SpaceCharge` |
| 401609 Polymers and plastics | `Materials.Viscoelastic` |
| 401610 Timber, pulp and paper | `Materials.WoodMoisture` |
| 401611 Wearable materials | `Materials.Stretchable` |
| 401699 Materials engineering not elsewhere classified | `Materials.Elasticity`, `Materials.Fatigue`, `Materials.Fracture` |

## 4017 Mechanical engineering

| Field | Models |
|---|---|
| 401701 Acoustics and noise control (excl. architectural acoustics) | `Mechanical.Acoustics`, `Mechanical.NoiseExposure`, `Mechanical.NoiseExposure.Defs` |
| 401702 Dynamics, vibration and vibration control | `Mechanical.Vibration.Decay`, `Mechanical.Vibration.Forced`, `Mechanical.Vibration.Linear` |
| 401703 Energy generation, conversion and storage (excl. chemical and electrical) | `Mechanical.Thermal.Engine`, `Mechanical.Thermal.Rankine`, `Mechanical.Thermal.Refrigeration`, `Mechanical.Wind.Betz` |
| 401704 Mechanical engineering asset management | `Mechanical.Asset` |
| 401705 Microelectromechanical systems (MEMS) | `Mechanical.MEMS` |
| 401706 Numerical modelling and mechanical characterisation | `Mechanical.Numerics.Quadrature` |
| 401707 Solid mechanics | `Mechanical.Machine.Fasteners`, `Mechanical.Machine.Fasteners.Defs`, `Mechanical.Machine.Fits`, `Mechanical.Machine.Fits.Defs`, `Mechanical.Machine.Group`, `Mechanical.Machine.Group.Defs`, `Mechanical.Machine.Parts`, `Mechanical.Machine.Spring`, `Mechanical.Machine.Spring.Defs`, `Mechanical.Machine.Tools`, `Mechanical.Machine.Tools.Defs`, `Mechanical.Pressure.ThinVessel`, `Mechanical.Pressure.ThinVessel.Defs`, `Mechanical.Statics.Wrench`, `Mechanical.Statics.Wrench.Defs`, `Mechanical.Strength.PlaneStress`, `Mechanical.Strength.Shaft`, `Mechanical.Strength.ShaftStress`, `Mechanical.Strength.ShaftStress.Defs` |
| 401708 Tribology | `Mechanical.Machine.Bearing`, `Mechanical.Machine.Bearing.Defs`, `Mechanical.Machine.Belt` |
| 401799 Mechanical engineering not elsewhere classified | `Mechanical.Flywheel` |

## 4018 Nanotechnology

| Field | Models |
|---|---|
| 401801 Micro- and nanosystems | `Nanotechnology.MassSensor` |
| 401802 Molecular and organic electronics | `Nanotechnology.Landauer` |
| 401803 Nanoelectromechanical systems | `Nanotechnology.Cantilever` |
| 401804 Nanoelectronics | `Nanotechnology.Box`, `Nanotechnology.CoulombBlockade` |
| 401805 Nanofabrication, growth and self assembly | `Nanotechnology.AtomicLayer`, `Nanotechnology.Deposition` |
| 401806 Nanomanufacturing | `Nanotechnology.ChipYield` |
| 401807 Nanomaterials | `Nanotechnology.Laplace`, `Nanotechnology.SizeEffects` |
| 401808 Nanometrology | `Nanotechnology.Scherrer` |
| 401809 Nanophotonics | `Nanotechnology.Bragg` |
| 401810 Nanoscale characterisation | `Nanotechnology.Tunneling` |
| 401899 Nanotechnology not elsewhere classified | `Nanotechnology.SurfaceArea` |

## 4019 Resources engineering and extractive metallurgy

| Field | Models |
|---|---|
| 401901 Electrometallurgy | `Resources.Electrowinning` |
| 401902 Geomechanics and resources geotechnical engineering | `Resources.Geomechanics.Slope` |
| 401903 Hydrometallurgy | `Resources.Washing` |
| 401904 Mineral processing/beneficiation | `Resources.Mining.Balance` |
| 401905 Mining engineering | `Resources.Mining.Cutoff` |
| 401906 Nuclear engineering (incl. fuel enrichment and waste processing and storage) | `Resources.Nuclear.Containment`, `Resources.Nuclear.ContainmentTests`, `Resources.Nuclear.CoreCooling`, `Resources.Nuclear.CoreDesign`, `Resources.Nuclear.CriticalitySafety`, `Resources.Nuclear.Decay`, `Resources.Nuclear.DecayHeat`, `Resources.Nuclear.DoseLimits`, `Resources.Nuclear.FuelRod`, `Resources.Nuclear.FuelUse`, `Resources.Nuclear.Guide22`, `Resources.Nuclear.KEff`, `Resources.Nuclear.LatticeBenchmarks`, `Resources.Nuclear.Multiplication`, `Resources.Nuclear.Plant`, `Resources.Nuclear.PointKinetics`, `Resources.Nuclear.PressureEquipment`, `Resources.Nuclear.PublishedBenchmarks`, `Resources.Nuclear.RodBenchmarks`, `Resources.Nuclear.Shielding`, `Resources.Nuclear.SteamGenerator`, `Resources.Nuclear.ThermalBenchmarks`, `Resources.Nuclear.Validation`, `Resources.Nuclear.Xenon` |
| 401907 Petroleum and reservoir engineering | `Resources.Petroleum.Inflow` |
| 401908 Pyrometallurgy | `Resources.Ellingham` |
| 401999 Resources engineering and extractive metallurgy not elsewhere classified | `Resources.Blending` |

## 4099 Other engineering

| Field | Models |
|---|---|
| 409901 Agricultural engineering | `OtherEngineering.Drying`, `OtherEngineering.FieldCapacity`, `OtherEngineering.Irrigation`, `OtherEngineering.Sprayer`, `OtherEngineering.Tractive` |
| 409902 Engineering instrumentation | `OtherEngineering.Calibration`, `OtherEngineering.Instrument`, `OtherEngineering.Rtd`, `OtherEngineering.StrainGauge`, `OtherEngineering.Wheatstone` |
| 409903 Granular mechanics | `OtherEngineering.Chute`, `OtherEngineering.Conveyor`, `OtherEngineering.Packing`, `OtherEngineering.Silo` |
| 409999 Other engineering not elsewhere classified | `OtherEngineering.Similitude` |

## 3106 Industrial biotechnology

| Field | Models |
|---|---|
| 310601 Biocatalysis and enzyme technology | `IndustrialBiotech.EnzymeKinetics`, `IndustrialBiotech.EnzymeStability` |
| 310602 Bioprocessing, bioproduction and bioproducts | `IndustrialBiotech.Aeration`, `IndustrialBiotech.ColumnCapacity`, `IndustrialBiotech.Diafiltration`, `IndustrialBiotech.Recovery`, `IndustrialBiotech.YieldBalance` |
| 310603 Fermentation | `IndustrialBiotech.Growth` |
| 310604 Industrial biotechnology diagnostics (incl. biosensors) | `IndustrialBiotech.Biosensor` |
| 310605 Industrial microbiology (incl. biofeedstocks) | `IndustrialBiotech.Monod` |
| 310606 Industrial molecular engineering of nucleic acids and proteins | `IndustrialBiotech.PCR` |
| 310607 Nanobiotechnology | `IndustrialBiotech.Nanocarrier` |
| 310699 Industrial biotechnology not elsewhere classified | `IndustrialBiotech.Fermenter`, `IndustrialBiotech.Sterilization` |

## 3302 Building

| Field | Models |
|---|---|
| 330201 Automation and technology in building and construction | `Building.Lighting` |
| 330202 Building construction management and project planning | `Building.EarnedValue` |
| 330203 Building industry studies | `Building.CostIndex` |
| 330204 Building information modelling and management | `Building.Clash`, `Building.ModelReferences` |
| 330205 Building organisational studies | `Building.Crew` |
| 330206 Building science, technologies and systems | `Building.HeatLoss`, `Building.HotWater`, `Building.RainHarvest`, `Building.SolarGain`, `Building.Ventilation` |
| 330207 Quantity surveying | `Building.Quantities` |
| 330299 Building not elsewhere classified | `Building.Egress`, `Building.Reverberation` |

## 3502 Banking, finance and investment

| Field | Models |
|---|---|
| 350201 Environment and climate finance | `Finance.CarbonPrice` |
| 350202 Finance | `Finance.Bond`, `Finance.RealRate` |
| 350203 Financial econometrics | `Finance.Returns` |
| 350204 Financial institutions (incl. banking) | `Finance.CapitalRatio`, `Finance.ExpectedLoss` |
| 350205 Household finance and financial literacy | `Finance.Savings` |
| 350206 Insurance studies | `Finance.Insurance` |
| 350207 International finance | `Finance.Parity` |
| 350208 Investment and risk management | `Finance.DiscountedCashFlow`, `Finance.Loan`, `Finance.Portfolio` |
| 350209 Not-for-profit finance and risk | `Finance.Endowment` |
| 350299 Banking, finance and investment not elsewhere classified | `Finance.BreakEven` |

## 4103 Environmental biotechnology

| Field | Models |
|---|---|
| 410301 Biodiscovery | `EnvironmentalBiotech.Screening` |
| 410302 Biological control | `EnvironmentalBiotech.PredatorPrey`, `EnvironmentalBiotech.SterileInsect` |
| 410303 Bioremediation | `EnvironmentalBiotech.Biofilter`, `EnvironmentalBiotech.Biogas`, `EnvironmentalBiotech.Bioremediation`, `EnvironmentalBiotech.Lagoon`, `EnvironmentalBiotech.Langmuir`, `EnvironmentalBiotech.Wetland` |
| 410304 Environmental biotechnology diagnostics (incl. biosensors) | `EnvironmentalBiotech.Detection` |
| 410305 Environmental marine biotechnology | `EnvironmentalBiotech.LightDepth` |
| 410306 Environmental nanotechnology and nanometrology | `EnvironmentalBiotech.NanoDiffusion` |
| 410399 Environmental biotechnology not elsewhere classified | `EnvironmentalBiotech.Chemostat`, `EnvironmentalBiotech.Compost` |
