# Materials engineering (4016)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Materials.Fatigue` | repeated loads (Basquin, Palmgren-Miner) | exact damage; **refused outside the tests** |
| `Materials.Fracture` | cracks | exact check bounds the stress intensity |
| `Materials.Elasticity` | elastic solids | energy never negative; heated bars |
| `Materials.Composites` | Voigt (rule of mixtures) and Reuss estimates | `min Eᵢ ≤ E_Reuss ≤ E_Voigt ≤ max Eᵢ` |
| `Materials.Semiconductor` | semiconductors | number of carriers |
| `Materials.Ceramics` | brittle materials | larger parts are weaker |
| `Materials.GrainSize` | stronger metals with smaller grains | **smaller grains, stronger metal**; a quarter of the size doubles the gain |
| `Materials.Viscoelastic` | plastics that creep and relax | **creep never exceeds the elastic strain of the spring**; relaxed stress halves every `τ log 2` |
| `Materials.ThermalShock` | glass under sudden temperature change | **a plate survives a jump exactly up to `σf (1 − ν) / (E α)`** |
| `Materials.WoodMoisture` | wood that shrinks as it dries | **no shrinkage above the fibre saturation point**; drying never makes it grow |
| `Materials.Piezo` | piezoelectric sensors | charge proportional to force; **a stack of `n` layers moves `n` times further** |
| `Materials.Vegard` | alloys of compound semiconductors | **the composition found matches the lattice of the substrate** |
| `Materials.SpaceCharge` | current in organic semiconductors (Mott–Gurney) | **twice as thick, eight times less current** |
| `Materials.Stretchable` | stretchable conductors for wearables | **stretched `s` times at constant volume, the resistance grows `s²` times** |
