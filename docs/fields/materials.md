# Materials engineering (4016)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Materials.Ceramics` | brittle materials | larger parts are weaker |
| `Materials.Composites` | Voigt (rule of mixtures) and Reuss estimates | `min Eᵢ ≤ E_Reuss ≤ E_Voigt ≤ max Eᵢ` |
| `Materials.CrackGrowth` | growth of a crack under cycles (Paris' law) | **the cycles to a critical size are at least a number, for every value in ranges** |
| `Materials.Elasticity` | elastic solids | energy never negative; heated bars |
| `Materials.Fatigue` | repeated loads (Basquin, Palmgren-Miner) | exact damage; **refused outside the tests** |
| `Materials.FatigueHistory` | fatigue damage of an irregular load history (rainflow, S–N curve, Miner's rule) | **the damage bounded for every load factor in a range**; it grows with the load |
| `Materials.Fracture` | cracks | exact check bounds the stress intensity |
| `Materials.GrainSize` | stronger metals with smaller grains | **smaller grains, stronger metal**; a quarter of the size doubles the gain |
| `Materials.Laminate` | laminates of thin plies under forces and moments (classical laminate theory) | **first ply failure excluded at every height, for every load in ranges** |
| `Materials.Piezo` | piezoelectric sensors | charge proportional to force; **a stack of `n` layers moves `n` times further** |
| `Materials.Rainflow` | the cycles of an irregular load history (four-point rainflow count) | **every turning point counted exactly once**; same count in every unit |
| `Materials.Semiconductor` | semiconductors | number of carriers |
| `Materials.SpaceCharge` | current in organic semiconductors (Mott–Gurney) | **twice as thick, eight times less current** |
| `Materials.Stretchable` | stretchable conductors for wearables | **stretched `s` times at constant volume, the resistance grows `s²` times** |
| `Materials.ThermalShock` | glass under sudden temperature change | **a plate survives a jump exactly up to `σf (1 − ν) / (E α)`** |
| `Materials.Vegard` | alloys of compound semiconductors | **the composition found matches the lattice of the substrate** |
| `Materials.Viscoelastic` | plastics that creep and relax | **creep never exceeds the elastic strain of the spring**; relaxed stress halves every `τ log 2` |
| `Materials.WoodMoisture` | wood that shrinks as it dries | **no shrinkage above the fibre saturation point**; drying never makes it grow |
