/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Aerospace.EclipseBattery
public import Englib.Cert.Aerospace.GlideReach
public import Englib.Cert.Aerospace.LightTie
public import Englib.Cert.Aerospace.RocketThrust
public import Englib.Cert.Aerospace.Stagnation
public import Englib.Cert.Aerospace.StallSpeed
public import Englib.Cert.Aerospace.ThinWall
public import Englib.Cert.Aerospace.WeightBalance
public import Englib.Cert.Automotive.Braking
public import Englib.Cert.Automotive.ChargeTime
public import Englib.Cert.Automotive.Cornering
public import Englib.Cert.Automotive.CrashPulse
public import Englib.Cert.Automotive.Electric
public import Englib.Cert.Automotive.EngineEfficiency
public import Englib.Cert.Automotive.Following
public import Englib.Cert.Automotive.Grade
public import Englib.Cert.Automotive.Regen
public import Englib.Cert.Automotive.RoadLoad
public import Englib.Cert.Automotive.Rollover
public import Englib.Cert.Automotive.Speedometer
public import Englib.Cert.Automotive.TieMass
public import Englib.Cert.Automotive.Tractive
public import Englib.Cert.Biomedical.CardiacOutput
public import Englib.Cert.Biomedical.DoseAccumulation
public import Englib.Cert.Biomedical.HeartRateRange
public import Englib.Cert.Biomedical.Infusion
public import Englib.Cert.Biomedical.Ramp
public import Englib.Cert.Biomedical.ScaffoldOxygen
public import Englib.Cert.Biomedical.Stimulus
public import Englib.Cert.Building.Clash
public import Englib.Cert.Building.CostIndex
public import Englib.Cert.Building.CrewDuration
public import Englib.Cert.Building.EarnedValue
public import Englib.Cert.Building.Egress
public import Englib.Cert.Building.HotWater
public import Englib.Cert.Building.RainHarvest
public import Englib.Cert.Building.Ventilation
public import Englib.Cert.Chemical.BatteryPack
public import Englib.Cert.Chemical.CaptureIntensity
public import Englib.Cert.Chemical.CombustionAir
public import Englib.Cert.Chemical.PackedBed
public import Englib.Cert.Chemical.SludgeAge
public import Englib.Cert.Civil.Beam.Design
public import Englib.Cert.Civil.Concrete.Section
public import Englib.Cert.Civil.Construction.Lifts
public import Englib.Cert.Civil.Geotech.EarthPressure
public import Englib.Cert.Civil.Timber.Joist
public import Englib.Cert.Communications.DiffusionTime
public import Englib.Cert.Communications.Eirp
public import Englib.Cert.Communications.FarField
public import Englib.Cert.Communications.Nyquist
public import Englib.Cert.Communications.QueueDelay
public import Englib.Cert.Communications.RepetitionCode
public import Englib.Cert.Communications.Routing
public import Englib.Cert.Control.MotionProfile
public import Englib.Cert.Control.PID
public import Englib.Cert.Control.SlidingMode
public import Englib.Cert.Electrical.Cable.VoltageDrop
public import Englib.Cert.Electrical.HydroPower
public import Englib.Cert.Electrical.LoadPower
public import Englib.Cert.Electrical.PlateCapacitor
public import Englib.Cert.Electrical.Power.Storage
public import Englib.Cert.Electronics.AdcResolution
public import Englib.Cert.Electronics.Amdahl
public import Englib.Cert.Electronics.Amplifier
public import Englib.Cert.Electronics.Divider
public import Englib.Cert.Electronics.GateBudget
public import Englib.Cert.Electronics.LogicLevels
public import Englib.Cert.Electronics.LoopLoad
public import Englib.Cert.Electronics.SolarEfficiency
public import Englib.Cert.Electronics.SwitchingPower
public import Englib.Cert.Environmental.BoxModel
public import Englib.Cert.Environmental.CancerRisk
public import Englib.Cert.Environmental.CarbonNitrogen
public import Englib.Cert.Environmental.EnergyPayback
public import Englib.Cert.Environmental.FuelCo2
public import Englib.Cert.Environmental.LakeBalance
public import Englib.Cert.Environmental.Landfill
public import Englib.Cert.EnvironmentalBiotech.Biofilter
public import Englib.Cert.EnvironmentalBiotech.Biogas
public import Englib.Cert.EnvironmentalBiotech.Detection
public import Englib.Cert.EnvironmentalBiotech.Lagoon
public import Englib.Cert.EnvironmentalBiotech.Langmuir
public import Englib.Cert.EnvironmentalBiotech.PestBalance
public import Englib.Cert.EnvironmentalBiotech.ScreeningHits
public import Englib.Cert.EnvironmentalBiotech.SterileInsect
public import Englib.Cert.Finance.BreakEven
public import Englib.Cert.Finance.CarbonAbatement
public import Englib.Cert.Finance.CompoundReturn
public import Englib.Cert.Finance.Endowment
public import Englib.Cert.Finance.ExpectedLoss
public import Englib.Cert.Finance.ForwardRate
public import Englib.Cert.Finance.InsurancePool
public import Englib.Cert.Finance.PortfolioRisk
public import Englib.Cert.Finance.RealRate
public import Englib.Cert.Finance.SavingsGoal
public import Englib.Cert.FluidThermal.LapseStability
public import Englib.Cert.FluidThermal.UpwindCourant
public import Englib.Cert.Geomatic.Contour
public import Englib.Cert.Geomatic.CurvatureCorrection
public import Englib.Cert.Geomatic.GroundSample
public import Englib.Cert.Geomatic.HorizonRange
public import Englib.Cert.Geomatic.MapArea
public import Englib.Cert.Geomatic.PhotoOverlap
public import Englib.Cert.Geomatic.Trilateration
public import Englib.Cert.IndustrialBiotech.Binding
public import Englib.Cert.IndustrialBiotech.ColumnCapacity
public import Englib.Cert.IndustrialBiotech.DrugLoading
public import Englib.Cert.IndustrialBiotech.Fermenter
public import Englib.Cert.IndustrialBiotech.PCR
public import Englib.Cert.IndustrialBiotech.Sterilization
public import Englib.Cert.IndustrialBiotech.YieldBalance
public import Englib.Cert.Manufacturing.Capability
public import Englib.Cert.Manufacturing.Effectiveness
public import Englib.Cert.Manufacturing.FeatureControl
public import Englib.Cert.Manufacturing.LithographyResolution
public import Englib.Cert.Manufacturing.Schedule
public import Englib.Cert.Maritime.Ballast
public import Englib.Cert.Maritime.BrakePower
public import Englib.Cert.Maritime.Cushion
public import Englib.Cert.Maritime.Deadweight
public import Englib.Cert.Maritime.DiveDepth
public import Englib.Cert.Maritime.Floating
public import Englib.Cert.Maritime.FreshWater
public import Englib.Cert.Maritime.FuelRange
public import Englib.Cert.Maritime.MooringWind
public import Englib.Cert.Maritime.PassageTime
public import Englib.Cert.Maritime.SlowSteaming
public import Englib.Cert.Materials.Fracture
public import Englib.Cert.Materials.PiezoStroke
public import Englib.Cert.Materials.SpaceCharge
public import Englib.Cert.Materials.StretchResistance
public import Englib.Cert.Materials.ThermalShock
public import Englib.Cert.Materials.WoodShrinkage
public import Englib.Cert.Mechanical.BetzLimit
public import Englib.Cert.Mechanical.Machine.Bearing
public import Englib.Cert.Mechanical.Machine.Bolts
public import Englib.Cert.Mechanical.Machine.Fits
public import Englib.Cert.Mechanical.Machine.Group
public import Englib.Cert.Mechanical.Machine.Spring
public import Englib.Cert.Mechanical.Machine.Tools
public import Englib.Cert.Mechanical.NoiseExposure
public import Englib.Cert.Mechanical.Pressure.ThinVessel
public import Englib.Cert.Mechanical.Statics.Equilibrium
public import Englib.Cert.Mechanical.Strength.ShaftStress
public import Englib.Cert.Nanotechnology.Bragg
public import Englib.Cert.Nanotechnology.CrystalSize
public import Englib.Cert.Nanotechnology.FilmThickness
public import Englib.Cert.Nanotechnology.LaplacePressure
public import Englib.Cert.OtherEngineering.CalibrationLine
public import Englib.Cert.OtherEngineering.ChuteSlide
public import Englib.Cert.OtherEngineering.Conveyor
public import Englib.Cert.OtherEngineering.DrawbarPower
public import Englib.Cert.OtherEngineering.Drying
public import Englib.Cert.OtherEngineering.FieldCapacity
public import Englib.Cert.OtherEngineering.FroudeModel
public import Englib.Cert.OtherEngineering.Irrigation
public import Englib.Cert.OtherEngineering.PackingDensity
public import Englib.Cert.OtherEngineering.RtdTemperature
public import Englib.Cert.OtherEngineering.Sprayer
public import Englib.Cert.OtherEngineering.Wheatstone
public import Englib.Cert.Practice.Derating
public import Englib.Cert.Practice.EndOfLife
public import Englib.Cert.Practice.FaultSpread
public import Englib.Cert.Practice.Margin
public import Englib.Cert.Practice.OperatingRange
public import Englib.Cert.Practice.TradeOff
public import Englib.Cert.Resources.CutoffGrade
public import Englib.Cert.Resources.DrySlope
public import Englib.Cert.Resources.OxideReduction
public import Englib.Cert.Resources.Washing

/-!
# Registry of the certificate kinds of the light program

The kinds of `Englib.Cert.Registry` whose checker module is light: through all its imports, it
uses no Mathlib and no `Lean` (`scripts/light.py`), so a program built from them is small.
Generated by `scripts/mk_all.py`; do not edit by hand. The list grows as checkers are made light;
when it has every kind, the light program replaces the full one.

## Main definitions

* `Cert.lightKinds`: the kinds of the light checker modules.
-/

@[expose] public section

namespace Englib.Cert

/-- The certificate kinds of the light checker modules, with their handlers and help lines. -/
def lightKinds : List KindEntry := List.flatten [
  Englib.Cert.Kinds.AerospaceEclipseBattery.kinds,
  Englib.Cert.Kinds.AerospaceGlideReach.kinds,
  Englib.Cert.Kinds.AerospaceLightTie.kinds,
  Englib.Cert.Kinds.AerospaceRocketThrust.kinds,
  Englib.Cert.Kinds.AerospaceStagnation.kinds,
  Englib.Cert.Kinds.AerospaceStallSpeed.kinds,
  Englib.Cert.Kinds.AerospaceThinWall.kinds,
  Englib.Cert.Kinds.AerospaceWeightBalance.kinds,
  Englib.Cert.Kinds.AutomotiveBraking.kinds,
  Englib.Cert.Kinds.AutomotiveChargeTime.kinds,
  Englib.Cert.Kinds.AutomotiveCornering.kinds,
  Englib.Cert.Kinds.AutomotiveCrashPulse.kinds,
  Englib.Cert.Kinds.AutomotiveElectric.kinds,
  Englib.Cert.Kinds.AutomotiveEngineEfficiency.kinds,
  Englib.Cert.Kinds.AutomotiveFollowing.kinds,
  Englib.Cert.Kinds.AutomotiveGrade.kinds,
  Englib.Cert.Kinds.AutomotiveRegen.kinds,
  Englib.Cert.Kinds.AutomotiveRoadLoad.kinds,
  Englib.Cert.Kinds.AutomotiveRollover.kinds,
  Englib.Cert.Kinds.AutomotiveSpeedometer.kinds,
  Englib.Cert.Kinds.AutomotiveTieMass.kinds,
  Englib.Cert.Kinds.AutomotiveTractive.kinds,
  Englib.Cert.Kinds.BiomedicalCardiacOutput.kinds,
  Englib.Cert.Kinds.BiomedicalDoseAccumulation.kinds,
  Englib.Cert.Kinds.BiomedicalHeartRateRange.kinds,
  Englib.Cert.Kinds.BiomedicalInfusion.kinds,
  Englib.Cert.Kinds.BiomedicalRamp.kinds,
  Englib.Cert.Kinds.BiomedicalScaffoldOxygen.kinds,
  Englib.Cert.Kinds.BiomedicalStimulus.kinds,
  Englib.Cert.Kinds.BuildingClash.kinds,
  Englib.Cert.Kinds.BuildingCostIndex.kinds,
  Englib.Cert.Kinds.BuildingCrewDuration.kinds,
  Englib.Cert.Kinds.BuildingEarnedValue.kinds,
  Englib.Cert.Kinds.BuildingEgress.kinds,
  Englib.Cert.Kinds.BuildingHotWater.kinds,
  Englib.Cert.Kinds.BuildingRainHarvest.kinds,
  Englib.Cert.Kinds.BuildingVentilation.kinds,
  Englib.Cert.Kinds.ChemicalBatteryPack.kinds,
  Englib.Cert.Kinds.ChemicalCaptureIntensity.kinds,
  Englib.Cert.Kinds.ChemicalCombustionAir.kinds,
  Englib.Cert.Kinds.ChemicalPackedBed.kinds,
  Englib.Cert.Kinds.ChemicalSludgeAge.kinds,
  Englib.Cert.Kinds.CivilBeamDesign.kinds,
  Englib.Cert.Kinds.CivilConcreteSection.kinds,
  Englib.Cert.Kinds.CivilConstructionLifts.kinds,
  Englib.Cert.Kinds.CivilGeotechEarthPressure.kinds,
  Englib.Cert.Kinds.CivilTimberJoist.kinds,
  Englib.Cert.Kinds.CommunicationsDiffusionTime.kinds,
  Englib.Cert.Kinds.CommunicationsEirp.kinds,
  Englib.Cert.Kinds.CommunicationsFarField.kinds,
  Englib.Cert.Kinds.CommunicationsNyquist.kinds,
  Englib.Cert.Kinds.CommunicationsQueueDelay.kinds,
  Englib.Cert.Kinds.CommunicationsRepetitionCode.kinds,
  Englib.Cert.Kinds.CommunicationsRouting.kinds,
  Englib.Cert.Kinds.ControlMotionProfile.kinds,
  Englib.Cert.Kinds.ControlPID.kinds,
  Englib.Cert.Kinds.ControlSlidingMode.kinds,
  Englib.Cert.Kinds.ElectricalCableVoltageDrop.kinds,
  Englib.Cert.Kinds.ElectricalHydroPower.kinds,
  Englib.Cert.Kinds.ElectricalLoadPower.kinds,
  Englib.Cert.Kinds.ElectricalPlateCapacitor.kinds,
  Englib.Cert.Kinds.ElectricalPowerStorage.kinds,
  Englib.Cert.Kinds.ElectronicsAdcResolution.kinds,
  Englib.Cert.Kinds.ElectronicsAmdahl.kinds,
  Englib.Cert.Kinds.ElectronicsAmplifier.kinds,
  Englib.Cert.Kinds.ElectronicsDivider.kinds,
  Englib.Cert.Kinds.ElectronicsGateBudget.kinds,
  Englib.Cert.Kinds.ElectronicsLogicLevels.kinds,
  Englib.Cert.Kinds.ElectronicsLoopLoad.kinds,
  Englib.Cert.Kinds.ElectronicsSolarEfficiency.kinds,
  Englib.Cert.Kinds.ElectronicsSwitchingPower.kinds,
  Englib.Cert.Kinds.EnvironmentalBoxModel.kinds,
  Englib.Cert.Kinds.EnvironmentalCancerRisk.kinds,
  Englib.Cert.Kinds.EnvironmentalCarbonNitrogen.kinds,
  Englib.Cert.Kinds.EnvironmentalEnergyPayback.kinds,
  Englib.Cert.Kinds.EnvironmentalFuelCo2.kinds,
  Englib.Cert.Kinds.EnvironmentalLakeBalance.kinds,
  Englib.Cert.Kinds.EnvironmentalLandfill.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechBiofilter.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechBiogas.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechDetection.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechLagoon.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechLangmuir.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechPestBalance.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechScreeningHits.kinds,
  Englib.Cert.Kinds.EnvironmentalBiotechSterileInsect.kinds,
  Englib.Cert.Kinds.FinanceBreakEven.kinds,
  Englib.Cert.Kinds.FinanceCarbonAbatement.kinds,
  Englib.Cert.Kinds.FinanceCompoundReturn.kinds,
  Englib.Cert.Kinds.FinanceEndowment.kinds,
  Englib.Cert.Kinds.FinanceExpectedLoss.kinds,
  Englib.Cert.Kinds.FinanceForwardRate.kinds,
  Englib.Cert.Kinds.FinanceInsurancePool.kinds,
  Englib.Cert.Kinds.FinancePortfolioRisk.kinds,
  Englib.Cert.Kinds.FinanceRealRate.kinds,
  Englib.Cert.Kinds.FinanceSavingsGoal.kinds,
  Englib.Cert.Kinds.FluidThermalLapseStability.kinds,
  Englib.Cert.Kinds.FluidThermalUpwindCourant.kinds,
  Englib.Cert.Kinds.GeomaticContour.kinds,
  Englib.Cert.Kinds.GeomaticCurvatureCorrection.kinds,
  Englib.Cert.Kinds.GeomaticGroundSample.kinds,
  Englib.Cert.Kinds.GeomaticHorizonRange.kinds,
  Englib.Cert.Kinds.GeomaticMapArea.kinds,
  Englib.Cert.Kinds.GeomaticPhotoOverlap.kinds,
  Englib.Cert.Kinds.GeomaticTrilateration.kinds,
  Englib.Cert.Kinds.IndustrialBiotechBinding.kinds,
  Englib.Cert.Kinds.IndustrialBiotechColumnCapacity.kinds,
  Englib.Cert.Kinds.IndustrialBiotechDrugLoading.kinds,
  Englib.Cert.Kinds.IndustrialBiotechFermenter.kinds,
  Englib.Cert.Kinds.IndustrialBiotechPCR.kinds,
  Englib.Cert.Kinds.IndustrialBiotechSterilization.kinds,
  Englib.Cert.Kinds.IndustrialBiotechYieldBalance.kinds,
  Englib.Cert.Kinds.ManufacturingCapability.kinds,
  Englib.Cert.Kinds.ManufacturingEffectiveness.kinds,
  Englib.Cert.Kinds.ManufacturingFeatureControl.kinds,
  Englib.Cert.Kinds.ManufacturingLithographyResolution.kinds,
  Englib.Cert.Kinds.ManufacturingSchedule.kinds,
  Englib.Cert.Kinds.MaritimeBallast.kinds,
  Englib.Cert.Kinds.MaritimeBrakePower.kinds,
  Englib.Cert.Kinds.MaritimeCushion.kinds,
  Englib.Cert.Kinds.MaritimeDeadweight.kinds,
  Englib.Cert.Kinds.MaritimeDiveDepth.kinds,
  Englib.Cert.Kinds.MaritimeFloating.kinds,
  Englib.Cert.Kinds.MaritimeFreshWater.kinds,
  Englib.Cert.Kinds.MaritimeFuelRange.kinds,
  Englib.Cert.Kinds.MaritimeMooringWind.kinds,
  Englib.Cert.Kinds.MaritimePassageTime.kinds,
  Englib.Cert.Kinds.MaritimeSlowSteaming.kinds,
  Englib.Cert.Kinds.MaterialsFracture.kinds,
  Englib.Cert.Kinds.MaterialsPiezoStroke.kinds,
  Englib.Cert.Kinds.MaterialsSpaceCharge.kinds,
  Englib.Cert.Kinds.MaterialsStretchResistance.kinds,
  Englib.Cert.Kinds.MaterialsThermalShock.kinds,
  Englib.Cert.Kinds.MaterialsWoodShrinkage.kinds,
  Englib.Cert.Kinds.MechanicalBetzLimit.kinds,
  Englib.Cert.Kinds.MechanicalMachineBearing.kinds,
  Englib.Cert.Kinds.MechanicalMachineBolts.kinds,
  Englib.Cert.Kinds.MechanicalMachineFits.kinds,
  Englib.Cert.Kinds.MechanicalMachineGroup.kinds,
  Englib.Cert.Kinds.MechanicalMachineSpring.kinds,
  Englib.Cert.Kinds.MechanicalMachineTools.kinds,
  Englib.Cert.Kinds.MechanicalNoiseExposure.kinds,
  Englib.Cert.Kinds.MechanicalPressureThinVessel.kinds,
  Englib.Cert.Kinds.MechanicalStaticsEquilibrium.kinds,
  Englib.Cert.Kinds.MechanicalStrengthShaftStress.kinds,
  Englib.Cert.Kinds.NanotechnologyBragg.kinds,
  Englib.Cert.Kinds.NanotechnologyCrystalSize.kinds,
  Englib.Cert.Kinds.NanotechnologyFilmThickness.kinds,
  Englib.Cert.Kinds.NanotechnologyLaplacePressure.kinds,
  Englib.Cert.Kinds.OtherEngineeringCalibrationLine.kinds,
  Englib.Cert.Kinds.OtherEngineeringChuteSlide.kinds,
  Englib.Cert.Kinds.OtherEngineeringConveyor.kinds,
  Englib.Cert.Kinds.OtherEngineeringDrawbarPower.kinds,
  Englib.Cert.Kinds.OtherEngineeringDrying.kinds,
  Englib.Cert.Kinds.OtherEngineeringFieldCapacity.kinds,
  Englib.Cert.Kinds.OtherEngineeringFroudeModel.kinds,
  Englib.Cert.Kinds.OtherEngineeringIrrigation.kinds,
  Englib.Cert.Kinds.OtherEngineeringPackingDensity.kinds,
  Englib.Cert.Kinds.OtherEngineeringRtdTemperature.kinds,
  Englib.Cert.Kinds.OtherEngineeringSprayer.kinds,
  Englib.Cert.Kinds.OtherEngineeringWheatstone.kinds,
  Englib.Cert.Kinds.PracticeDerating.kinds,
  Englib.Cert.Kinds.PracticeEndOfLife.kinds,
  Englib.Cert.Kinds.PracticeFaultSpread.kinds,
  Englib.Cert.Kinds.PracticeMargin.kinds,
  Englib.Cert.Kinds.PracticeOperatingRange.kinds,
  Englib.Cert.Kinds.PracticeTradeOff.kinds,
  Englib.Cert.Kinds.ResourcesCutoffGrade.kinds,
  Englib.Cert.Kinds.ResourcesDrySlope.kinds,
  Englib.Cert.Kinds.ResourcesOxideReduction.kinds,
  Englib.Cert.Kinds.ResourcesWashing.kinds]

end Englib.Cert
