# Civil engineering (4005)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is a timber beam strong and stiff enough?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import beam_certificate, check

def beam(stress):
    return beam_certificate("simple", span=4000, uniform=2, point=1000, modulus=11000,
                            inertia=F(100 * 200 ** 3, 12), fibre=100, stress=stress,
                            deflection=F(4000, 250))

good = beam(stress=10)
bad = beam(stress=2)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A 100 × 200 mm timber beam of 4 m, simply supported, with 2 N/mm of load and a 1 kN point load. The stress limit of 10 N/mm² is met; a limit of 2 N/mm² is not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Civil.Asset.Depreciation` | value of an asset over time | straight line ends at the salvage value; **declining balance never reaches zero** |
| `Civil.Beam.Bending` | elastic beams on two supports, or held at one end | largest bending moment and deflection **proved as upper bounds along the beam** |
| `Civil.Beam.Buckling` | columns pinned at both ends | **below the Euler load `π² EI / L²` the only shape is straight** |
| `Civil.Beam.Design` | exact check of stress and deflection | the check holds at every point of the beam |
| `Civil.Beam.Section` | cross-sections and bending stress | the stresses balance the bending moment; parallel axis theorem |
| `Civil.Cable.Cable` | cables and arches | **parabolic shape**; an arch that does not bend |
| `Civil.Concrete.Interaction` | reinforced concrete sections of layers and bars, parabola-rectangle concrete, elastic-plastic steel, planes of strain | **the exact axial force and moment are the integrals of the stresses over the section** (fundamental theorem of calculus at the law's kinks, change of variables); strains within limits everywhere |
| `Civil.Concrete.Section` | reinforced concrete in bending | **steel yields first**; moment carried |
| `Civil.Construction.Earthwork` | volumes of cut and fill | **the prismoidal formula is exact** for areas that vary as a parabola; end areas overestimate |
| `Civil.Construction.Lifts` | crane lifts against the load chart | **every lift within the chart, read at the next larger radius** |
| `Civil.Dynamics.Spectrum` | earthquake force on a simple structure | mass times spectral acceleration equals stiffness times spectral displacement |
| `Civil.Evacuation` | evacuation of a building as a flow of people over time through doors and stairs | a checked schedule **takes everyone to a place of safety by step `T`**, within the capacities and space limits, with nobody lost or counted twice |
| `Civil.Fire.SteelHeating` | steel heating in a fire | **steel never gets hotter than the gas**; thin members heat faster |
| `Civil.Frame.CapacityDesign` | capacity design of plane frames with each protected part's demand proved from the frame's equilibrium (multipliers of the equations, a virtual displacement) | **every protected part holds in every state in equilibrium with the loads whose hinge moments and load factors are within their overstrength** |
| `Civil.Frame.Ductile` | capacity design of frames (ductile before brittle) | **shear never reaches its strength before bending does**; **columns at a joint stay below a share of their strength while the beams yield** |
| `Civil.Frame.Equilibrium` | plane frames with rigid joints | global balance; **strength everywhere in every member** from checks at its ends |
| `Civil.Frame.Plastic` | virtual work and plastic collapse of plane frames | **principle of virtual work**; **static theorem**: a state within the linear interaction rules out collapse, for any convex section yield set through the same strengths |
| `Civil.Frame.Space` | frames in three dimensions with rigid joints; member axes without square roots | global balance of forces and moments; **strength everywhere in every member** (axial, two shears, torque, two bending moments) from checks at its ends |
| `Civil.Geotech.Consolidation` | clay that sinks slowly | how fast the pressure dies out; **safe computing steps** |
| `Civil.Geotech.EarthPressure` | soil: friction, slopes, retaining walls | thrust `ka γ H² / 2` at a third of the height; **no sliding, no overturning** from an exact check |
| `Civil.Geotech.Footing` | what the ground can carry, how far it sinks | two-zone balance of clay and sand; pressure under off-centre loads; bound of the settlement |
| `Civil.Geotech.Seepage` | water in soil | **water passes along layers at least as easily as across them**; stress on the grains; critical gradient |
| `Civil.Hydraulic.HeadLossLaw` | head-loss laws by name and version: quadratic, Hazen–Williams (`r Q \|Q\|^0.852`) | **the head drop is within the tolerance of the true loss**, checked with fractions on each side of the power; the loss never gives energy back |
| `Civil.Hydraulic.OpenChannel` | water with a free surface | least energy at the critical depth; **water can only jump up** |
| `Civil.Hydraulic.PipeNetwork` | water distribution networks: reservoirs, demands, a named head-loss law | **mass balance**, **power balance**, dissipation bound, certified flow direction, for states with an explicit energy tolerance |
| `Civil.Hydraulic.PipeNetwork.SteadyState` | the exact steady state of a water network, over the reals; limits on the pressure at the nodes | **it exists and is unique**; **the certified heads are within (junctions × tolerance) of it**, so pressure limits proved with that margin hold in it |
| `Civil.Hydrology.Reservoir` | reservoirs and floods | **never raises the peak of a flood** |
| `Civil.Materials.ConcreteMix` | proportions of a concrete mix | scaling a mix keeps the water–cement ratio and scales the volume |
| `Civil.Pavement` | road damage from axle loads (power law) | **two axles of half the load do less damage than one heavy axle** |
| `Civil.Plate.Circular` | clamped round plates | **shape under pressure** |
| `Civil.Resilience` | resilience of infrastructure after a disaster | **twice as fast a recovery, half the loss of service** |
| `Civil.Seismic.Storeys` | buildings shaken sideways | storeys strong and stiff enough; **bound of the sway** |
| `Civil.Stair` | number of steps of a staircase | **`⌈H / r⌉` risers is the fewest that keeps every riser at most `r`** |
| `Civil.Steel.EN1993Compression` | Eurocode 3 (EN 1993-1-1:2005): class 1–3 members in axial compression, national factors as parameters | reduction factor well defined, `0 < χ ≤ 1`; exact checks plus explicit evidence give **compliance with the transcribed clauses** |
| `Civil.Steel.Profiles` | steel beams: IPE 80–600, HEA and HEB 100–1000 (catalogs) | catalog data; secondary source, to be checked |
| `Civil.Timber.Joist` | how far a floor joist can span | **the joist bends less than `L/n` exactly when `L³ ≤ 384 E I / (5 w n)`** |
| `Civil.Traffic.Flow` | road traffic | largest flow; speed of a front |
| `Civil.Truss.Assembly` | assembly sequences (Henneberg type I, from the ground or relative to the rigid motions) | a valid sequence leaves **no mechanism**, hence carries every load; certificates linear in the truss size |
| `Civil.Truss.Boundary` | `Support`, `Boundary`, Maxwell count | at least one restraint |
| `Civil.Truss.Determinacy` | stability, determinacy, mechanisms | right inverse ⇒ carries every load; mechanism ⇒ some load cannot be carried; over a field **exactly one exists** (Fredholm alternative); determinate ⇔ carries every load ∧ `m + r = d n` |
| `Civil.Truss.Equilibrium` | force-density nodal equilibrium | **global force balance**, **2D moment balance**, checker soundness |
| `Civil.Truss.Mesh` | `Mesh n d R` | positive element length |
| `Civil.Truss.Statics` | equilibrium matrix `A`, statics matrix `[A ∣ E]` | **virtual work**, **Maxwell's rule proved necessary**, mechanism detection |
| `Civil.Truss.Strength` | member strength; buckling under a named, versioned law (Euler, Johnson) | `\|N\| ≤ A σ_allow` and `\|N\| ≤` capacity of the chosen law, over `ℝ`, from exact rational checks |
