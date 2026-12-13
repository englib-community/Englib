/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Aerospace.StallSpeed
public import Englib.Cert.Aerospace.ThinWall
public import Englib.Cert.Aerospace.WeightBalance
public import Englib.Cert.Automotive.Braking
public import Englib.Cert.Automotive.Following
public import Englib.Cert.Automotive.Grade
public import Englib.Cert.Biomedical.Dosing
public import Englib.Cert.Biomedical.Ramp
public import Englib.Cert.Biomedical.ScaffoldOxygen
public import Englib.Cert.Building.Clash
public import Englib.Cert.Building.HeatLoss
public import Englib.Cert.Building.ModelReferences
public import Englib.Cert.Building.Quantities
public import Englib.Cert.Building.Reverberation
public import Englib.Cert.Chemical.Distillation
public import Englib.Cert.Chemical.Equilibrium
public import Englib.Cert.Chemical.Flash
public import Englib.Cert.Civil.Beam.Design
public import Englib.Cert.Civil.Cable.Cable
public import Englib.Cert.Civil.Concrete.Interaction
public import Englib.Cert.Civil.Concrete.Section
public import Englib.Cert.Civil.Construction.Lifts
public import Englib.Cert.Civil.Frame.Equilibrium
public import Englib.Cert.Civil.Frame.Space
public import Englib.Cert.Civil.Geotech.EarthPressure
public import Englib.Cert.Civil.Geotech.Footing
public import Englib.Cert.Civil.Hydraulic.PipeNetwork
public import Englib.Cert.Civil.Seismic.Storeys
public import Englib.Cert.Civil.Timber.Joist
public import Englib.Cert.Civil.Truss.Design
public import Englib.Cert.Civil.Truss.Stability
public import Englib.Cert.Communications.ErlangB
public import Englib.Cert.Communications.FibreLink
public import Englib.Cert.Communications.Routing
public import Englib.Cert.Control.Drift
public import Englib.Cert.Control.FeedbackLinearization
public import Englib.Cert.Control.HInfinity
public import Englib.Cert.Control.HInfinity.Continuous
public import Englib.Cert.Control.HTwo
public import Englib.Cert.Control.InvariantEllipsoid
public import Englib.Cert.Control.InvariantEllipsoid.DwellTime
public import Englib.Cert.Control.LQR
public import Englib.Cert.Control.MotionProfile
public import Englib.Cert.Control.PID
public import Englib.Cert.Control.Passivity
public import Englib.Cert.Control.Sector
public import Englib.Cert.Control.Sector.Continuous
public import Englib.Cert.Control.Sector.Popov
public import Englib.Cert.Control.Servo
public import Englib.Cert.Control.SlidingMode
public import Englib.Cert.Control.SmallGain
public import Englib.Cert.Core.BarError
public import Englib.Cert.Core.BrickError
public import Englib.Cert.Core.BucklingModes
public import Englib.Cert.Core.Combinations
public import Englib.Cert.Core.DesignCode
public import Englib.Cert.Core.Dynamics.Controllability
public import Englib.Cert.Core.Dynamics.Lyapunov
public import Englib.Cert.Core.Dynamics.Lyapunov.DwellTime
public import Englib.Cert.Core.Dynamics.Lyapunov.SOS
public import Englib.Cert.Core.Dynamics.Lyapunov.SOSDiscrete
public import Englib.Cert.Core.Equations
public import Englib.Cert.Core.FaultTree
public import Englib.Cert.Core.FlowBalance
public import Englib.Cert.Core.FormulaCases
public import Englib.Cert.Core.LinearProgram
public import Englib.Cert.Core.LinearSystem
public import Englib.Cert.Core.ModalCombination
public import Englib.Cert.Core.ModeFrequencies
public import Englib.Cert.Core.Modes
public import Englib.Cert.Core.PlasticCollapse
public import Englib.Cert.Core.PlateError
public import Englib.Cert.Core.PolygonSection
public import Englib.Cert.Core.PotentialNetwork
public import Englib.Cert.Core.Robust
public import Englib.Cert.Core.Root
public import Englib.Cert.Core.SparseSystem
public import Englib.Cert.Core.SteamBalance
public import Englib.Cert.Core.Trajectory
public import Englib.Cert.Core.TriError
public import Englib.Cert.Core.Uncertainty
public import Englib.Cert.Core.Water
public import Englib.Cert.Core.WetSteam
public import Englib.Cert.Electrical.Cable.VoltageDrop
public import Englib.Cert.Electrical.Circuits.Network
public import Englib.Cert.Electrical.Power.ACGrid
public import Englib.Cert.Electrical.Power.CircuitTopology
public import Englib.Cert.Electrical.Power.DCPowerFlow
public import Englib.Cert.Electrical.Power.Photovoltaic
public import Englib.Cert.Electrical.Power.Storage
public import Englib.Cert.Electronics.Amplifier
public import Englib.Cert.Electronics.Arithmetic
public import Englib.Cert.Electronics.Divider
public import Englib.Cert.Electronics.Equivalence
public import Englib.Cert.Electronics.Logic
public import Englib.Cert.Electronics.LogicLevels
public import Englib.Cert.Electronics.Netlist
public import Englib.Cert.Electronics.Property
public import Englib.Cert.Environmental.HazardQuotient
public import Englib.Cert.Environmental.Recycling
public import Englib.Cert.Environmental.Runoff
public import Englib.Cert.EnvironmentalBiotech.Biogas
public import Englib.Cert.EnvironmentalBiotech.Bioremediation
public import Englib.Cert.EnvironmentalBiotech.Compost
public import Englib.Cert.Finance.BreakEven
public import Englib.Cert.Finance.CashFlow
public import Englib.Cert.Finance.Loan
public import Englib.Cert.FluidThermal.Fluid.Pump
public import Englib.Cert.FluidThermal.Fluid.Turbulent
public import Englib.Cert.FluidThermal.Heat.HeatExchanger
public import Englib.Cert.Geomatic.Contour
public import Englib.Cert.Geomatic.Shoelace
public import Englib.Cert.Geomatic.Traverse
public import Englib.Cert.IndustrialBiotech.Aeration
public import Englib.Cert.IndustrialBiotech.PCR
public import Englib.Cert.IndustrialBiotech.Sterilization
public import Englib.Cert.Manufacturing.Capability
public import Englib.Cert.Manufacturing.DimensionChain
public import Englib.Cert.Manufacturing.FeatureControl
public import Englib.Cert.Manufacturing.Quality
public import Englib.Cert.Manufacturing.Queue
public import Englib.Cert.Manufacturing.Schedule
public import Englib.Cert.Maritime.Deadweight
public import Englib.Cert.Maritime.Floating
public import Englib.Cert.Maritime.FreshWater
public import Englib.Cert.Materials.Fatigue
public import Englib.Cert.Materials.Fracture
public import Englib.Cert.Materials.ThermalShock
public import Englib.Cert.Mechanical.Machine.Bearing
public import Englib.Cert.Mechanical.Machine.Bolts
public import Englib.Cert.Mechanical.Machine.Fits
public import Englib.Cert.Mechanical.Machine.Group
public import Englib.Cert.Mechanical.Machine.Spring
public import Englib.Cert.Mechanical.Machine.Tools
public import Englib.Cert.Mechanical.Pressure.ThinVessel
public import Englib.Cert.Mechanical.Statics.Equilibrium
public import Englib.Cert.Mechanical.Vibration.Decay
public import Englib.Cert.Mechanical.Vibration.Forced
public import Englib.Cert.Mechanical.Vibration.Frequency
public import Englib.Cert.Nanotechnology.AtomicLayer
public import Englib.Cert.Nanotechnology.Bragg
public import Englib.Cert.Nanotechnology.Landauer
public import Englib.Cert.OtherEngineering.Conveyor
public import Englib.Cert.OtherEngineering.Irrigation
public import Englib.Cert.OtherEngineering.Sprayer
public import Englib.Cert.Practice.Assembly
public import Englib.Cert.Practice.Availability
public import Englib.Cert.Practice.Budget
public import Englib.Cert.Practice.CalibrationChain
public import Englib.Cert.Practice.Contingency
public import Englib.Cert.Practice.Derating
public import Englib.Cert.Practice.EndOfLife
public import Englib.Cert.Practice.FMEA
public import Englib.Cert.Practice.FaultSpread
public import Englib.Cert.Practice.Margin
public import Englib.Cert.Practice.MixUps
public import Englib.Cert.Practice.OperatingRange
public import Englib.Cert.Practice.Risk
public import Englib.Cert.Practice.SinglePoints
public import Englib.Cert.Practice.SpannerSwing
public import Englib.Cert.Practice.Spares
public import Englib.Cert.Practice.Testability
public import Englib.Cert.Practice.ToolRoom
public import Englib.Cert.Practice.TradeOff
public import Englib.Cert.Practice.UncertaintyBudget
public import Englib.Cert.Resources.Nuclear.Containment
public import Englib.Cert.Resources.Nuclear.CoreCooling
public import Englib.Cert.Resources.Nuclear.Decay
public import Englib.Cert.Resources.Nuclear.KEff
public import Englib.Cert.Resources.Nuclear.PressureEquipment
public import Englib.Cert.Resources.Nuclear.SteamGenerator
public import Englib.Cert.Resources.Nuclear.Validation
public import Englib.Cert.Resources.Nuclear.WorkerDose

/-!
# Registry of certificate kinds

Every certificate kind the command-line checker knows, with its handler: the lists that checker
modules declare in `namespace Englib.Cert.Kinds.<Module>`. Generated by `scripts/mk_all.py`; do
not edit by hand.

## Main definitions

* `Cert.allKinds`: every kind.
-/

@[expose] public section

namespace Englib.Cert

/-- Every certificate kind of every checker module, with its handler and help lines. -/
def allKinds : List KindEntry := List.flatten [
  Englib.Cert.Kinds.AerospaceStallSpeed.kinds,
  Englib.Cert.Kinds.AerospaceThinWall.kinds,
  Englib.Cert.Kinds.AerospaceWeightBalance.kinds,
  Englib.Cert.Kinds.AutomotiveBraking.kinds,
  Englib.Cert.Kinds.AutomotiveFollowing.kinds,
  Englib.Cert.Kinds.AutomotiveGrade.kinds,
  Englib.Cert.Kinds.BiomedicalDosing.kinds,
  Englib.Cert.Kinds.BiomedicalRamp.kinds,
  Englib.Cert.Kinds.BiomedicalScaffoldOxygen.kinds,
  Englib.Cert.Kinds.BuildingClash.kinds,
  Englib.Cert.Kinds.BuildingHeatLoss.kinds,
  Englib.Cert.Kinds.BuildingModelReferences.kinds,
  Englib.Cert.Kinds.BuildingQuantities.kinds,
  Englib.Cert.Kinds.BuildingReverberation.kinds,
  Englib.Cert.Kinds.ChemicalDistillation.kinds,
  Englib.Cert.Kinds.ChemicalEquilibrium.kinds,
  Englib.Cert.Kinds.ChemicalFlash.kinds,
  Englib.Cert.Kinds.CivilBeamDesign.kinds,
  Englib.Cert.Kinds.CivilCableCable.kinds,
  Englib.Cert.Kinds.CivilConcreteInteraction.kinds,
  Englib.Cert.Kinds.CivilConcreteSection.kinds,
  Englib.Cert.Kinds.CivilConstructionLifts.kinds,
  Englib.Cert.Kinds.CivilFrameEquilibrium.kinds,
  Englib.Cert.Kinds.CivilFrameSpace.kinds,
  Englib.Cert.Kinds.CivilGeotechEarthPressure.kinds,
  Englib.Cert.Kinds.CivilGeotechFooting.kinds,
  Englib.Cert.Kinds.CivilHydraulicPipeNetwork.kinds,
  Englib.Cert.Kinds.CivilSeismicStoreys.kinds,
  Englib.Cert.Kinds.CivilTimberJoist.kinds,
  Englib.Cert.Kinds.CivilTrussDesign.kinds,
  Englib.Cert.Kinds.CivilTrussStability.kinds,
  Englib.Cert.Kinds.CommunicationsErlangB.kinds,
  Englib.Cert.Kinds.CommunicationsFibreLink.kinds,
  Englib.Cert.Kinds.CommunicationsRouting.kinds,
  Englib.Cert.Kinds.ControlDrift.kinds,
  Englib.Cert.Kinds.ControlFeedbackLinearization.kinds,
  Englib.Cert.Kinds.ControlHInfinityContinuous.kinds,
  Englib.Cert.Kinds.ControlHInfinity.kinds,
  Englib.Cert.Kinds.ControlHTwo.kinds,
  Englib.Cert.Kinds.ControlInvariantEllipsoidDwellTime.kinds,
  Englib.Cert.Kinds.ControlInvariantEllipsoid.kinds,
  Englib.Cert.Kinds.ControlLQR.kinds,
  Englib.Cert.Kinds.ControlMotionProfile.kinds,
  Englib.Cert.Kinds.ControlPID.kinds,
  Englib.Cert.Kinds.ControlPassivity.kinds,
  Englib.Cert.Kinds.ControlSectorContinuous.kinds,
  Englib.Cert.Kinds.ControlSectorPopov.kinds,
  Englib.Cert.Kinds.ControlSector.kinds,
  Englib.Cert.Kinds.ControlServo.kinds,
  Englib.Cert.Kinds.ControlSlidingMode.kinds,
  Englib.Cert.Kinds.ControlSmallGain.kinds,
  Englib.Cert.Kinds.CoreBarError.kinds,
  Englib.Cert.Kinds.CoreBrickError.kinds,
  Englib.Cert.Kinds.CoreBucklingModes.kinds,
  Englib.Cert.Kinds.CoreCombinations.kinds,
  Englib.Cert.Kinds.CoreDesignCode.kinds,
  Englib.Cert.Kinds.CoreDynamicsControllability.kinds,
  Englib.Cert.Kinds.CoreDynamicsLyapunovDwellTime.kinds,
  Englib.Cert.Kinds.CoreDynamicsLyapunovSOS.kinds,
  Englib.Cert.Kinds.CoreDynamicsLyapunovSOSDiscrete.kinds,
  Englib.Cert.Kinds.CoreDynamicsLyapunov.kinds,
  Englib.Cert.Kinds.CoreEquations.kinds,
  Englib.Cert.Kinds.CoreFaultTree.kinds,
  Englib.Cert.Kinds.CoreFlowBalance.kinds,
  Englib.Cert.Kinds.CoreFormulaCases.kinds,
  Englib.Cert.Kinds.CoreLinearProgram.kinds,
  Englib.Cert.Kinds.CoreLinearSystem.kinds,
  Englib.Cert.Kinds.CoreModalCombination.kinds,
  Englib.Cert.Kinds.CoreModeFrequencies.kinds,
  Englib.Cert.Kinds.CoreModes.kinds,
  Englib.Cert.Kinds.CorePlasticCollapse.kinds,
  Englib.Cert.Kinds.CorePlateError.kinds,
  Englib.Cert.Kinds.CorePolygonSection.kinds,
  Englib.Cert.Kinds.CorePotentialNetwork.kinds,
  Englib.Cert.Kinds.CoreRobust.kinds,
  Englib.Cert.Kinds.CoreRoot.kinds,
  Englib.Cert.Kinds.CoreSparseSystem.kinds,
  Englib.Cert.Kinds.CoreSteamBalance.kinds,
  Englib.Cert.Kinds.CoreTrajectory.kinds,
  Englib.Cert.Kinds.CoreTriError.kinds,
  Englib.Cert.Kinds.CoreUncertainty.kinds,
  Englib.Cert.Kinds.CoreWater.kinds,
  Englib.Cert.Kinds.CoreWetSteam.kinds,
  Englib.Cert.Kinds.ElectricalCableVoltageDrop.kinds,
  Englib.Cert.Kinds.ElectricalCircuitsNetwork.kinds,
  Englib.Cert.Kinds.ElectricalPowerACGrid.kinds,
  Englib.Cert.Kinds.ElectricalPowerCircuitTopology.kinds,
  Englib.Cert.Kinds.ElectricalPowerDCPowerFlow.kinds,
  Englib.Cert.Kinds.ElectricalPowerPhotovoltaic.kinds,
  Englib.Cert.Kinds.ElectricalPowerStorage.kinds,
  Englib.Cert.Kinds.ElectronicsAmplifier.kinds,
  Englib.Cert.Kinds.ElectronicsArithmetic.kinds,
  Englib.Cert.Kinds.ElectronicsDivider.kinds,
  Englib.Cert.Kinds.ElectronicsEquivalence.kinds,
  Englib.Cert.Kinds.ElectronicsLogic.kinds,
  Englib.Cert.Kinds.ElectronicsLogicLevels.kinds,
  Englib.Cert.Kinds.ElectronicsNetlist.kinds,
  Englib.Cert.Kinds.ElectronicsProperty.kinds,
  Englib.Cert.Kinds.EnvironmentalHazardQuotient.kinds,
  Englib.Cert.Kinds.EnvironmentalRecycling.kinds,
  Englib.Cert.Kinds.EnvironmentalRunoff.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechBiogas.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechBioremediation.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechCompost.kinds,
  Englib.Cert.Kinds.FinanceBreakEven.kinds,
  Englib.Cert.Kinds.FinanceCashFlow.kinds,
  Englib.Cert.Kinds.FinanceLoan.kinds,
  Englib.Cert.Kinds.FluidThermalFluidPump.kinds,
  Englib.Cert.Kinds.FluidThermalFluidTurbulent.kinds,
  Englib.Cert.Kinds.FluidThermalHeatHeatExchanger.kinds,
  Englib.Cert.Kinds.GeomaticContour.kinds,
  Englib.Cert.Kinds.GeomaticShoelace.kinds,
  Englib.Cert.Kinds.GeomaticTraverse.kinds,
  Englib.Cert.Kinds.IndustrialBiotechAeration.kinds,
  Englib.Cert.Kinds.IndustrialBiotechPCR.kinds,
  Englib.Cert.Kinds.IndustrialBiotechSterilization.kinds,
  Englib.Cert.Kinds.ManufacturingCapability.kinds,
  Englib.Cert.Kinds.ManufacturingDimensionChain.kinds,
  Englib.Cert.Kinds.ManufacturingFeatureControl.kinds,
  Englib.Cert.Kinds.ManufacturingQuality.kinds,
  Englib.Cert.Kinds.ManufacturingQueue.kinds,
  Englib.Cert.Kinds.ManufacturingSchedule.kinds,
  Englib.Cert.Kinds.MaritimeDeadweight.kinds,
  Englib.Cert.Kinds.MaritimeFloating.kinds,
  Englib.Cert.Kinds.MaritimeFreshWater.kinds,
  Englib.Cert.Kinds.MaterialsFatigue.kinds,
  Englib.Cert.Kinds.MaterialsFracture.kinds,
  Englib.Cert.Kinds.MaterialsThermalShock.kinds,
  Englib.Cert.Kinds.MechanicalMachineBearing.kinds,
  Englib.Cert.Kinds.MechanicalMachineBolts.kinds,
  Englib.Cert.Kinds.MechanicalMachineFits.kinds,
  Englib.Cert.Kinds.MechanicalMachineGroup.kinds,
  Englib.Cert.Kinds.MechanicalMachineSpring.kinds,
  Englib.Cert.Kinds.MechanicalMachineTools.kinds,
  Englib.Cert.Kinds.MechanicalPressureThinVessel.kinds,
  Englib.Cert.Kinds.MechanicalStaticsEquilibrium.kinds,
  Englib.Cert.Kinds.MechanicalVibrationDecay.kinds,
  Englib.Cert.Kinds.MechanicalVibrationForced.kinds,
  Englib.Cert.Kinds.MechanicalVibrationFrequency.kinds,
  Englib.Cert.Kinds.NanotechnologyAtomicLayer.kinds,
  Englib.Cert.Kinds.NanotechnologyBragg.kinds,
  Englib.Cert.Kinds.NanotechnologyLandauer.kinds,
  Englib.Cert.Kinds.OtherEngineeringConveyor.kinds,
  Englib.Cert.Kinds.OtherEngineeringIrrigation.kinds,
  Englib.Cert.Kinds.OtherEngineeringSprayer.kinds,
  Englib.Cert.Kinds.PracticeAssembly.kinds,
  Englib.Cert.Kinds.PracticeAvailability.kinds,
  Englib.Cert.Kinds.PracticeBudget.kinds,
  Englib.Cert.Kinds.PracticeCalibrationChain.kinds,
  Englib.Cert.Kinds.PracticeContingency.kinds,
  Englib.Cert.Kinds.PracticeDerating.kinds,
  Englib.Cert.Kinds.PracticeEndOfLife.kinds,
  Englib.Cert.Kinds.PracticeFMEA.kinds,
  Englib.Cert.Kinds.PracticeFaultSpread.kinds,
  Englib.Cert.Kinds.PracticeMargin.kinds,
  Englib.Cert.Kinds.PracticeMixUps.kinds,
  Englib.Cert.Kinds.PracticeOperatingRange.kinds,
  Englib.Cert.Kinds.PracticeRisk.kinds,
  Englib.Cert.Kinds.PracticeSinglePoints.kinds,
  Englib.Cert.Kinds.PracticeSpannerSwing.kinds,
  Englib.Cert.Kinds.PracticeSpares.kinds,
  Englib.Cert.Kinds.PracticeTestability.kinds,
  Englib.Cert.Kinds.PracticeToolRoom.kinds,
  Englib.Cert.Kinds.PracticeTradeOff.kinds,
  Englib.Cert.Kinds.PracticeUncertaintyBudget.kinds,
  Englib.Cert.Kinds.ResourcesNuclearContainment.kinds,
  Englib.Cert.Kinds.ResourcesNuclearCoreCooling.kinds,
  Englib.Cert.Kinds.ResourcesNuclearDecay.kinds,
  Englib.Cert.Kinds.ResourcesNuclearKEff.kinds,
  Englib.Cert.Kinds.ResourcesNuclearPressureEquipment.kinds,
  Englib.Cert.Kinds.ResourcesNuclearSteamGenerator.kinds,
  Englib.Cert.Kinds.ResourcesNuclearValidation.kinds,
  Englib.Cert.Kinds.ResourcesNuclearWorkerDose.kinds]

end Englib.Cert
