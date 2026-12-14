# Building (3302)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Building.Clash` | clash detection in building models (BIM) | **two boxes share a point exactly when they overlap on every axis** |
| `Building.CostIndex` | updating costs with a price index | **updating in two steps is the same as in one** |
| `Building.Crew` | duration of work for a crew | **twice the crew, half the time (when the work can be shared)** |
| `Building.EarnedValue` | cost of a project | **over budget exactly when…** |
| `Building.Egress` | width of exits | **exits let `P` people out exactly when `P w ≤ W`** |
| `Building.HeatLoss` | insulation and heating of buildings | **the heating suffices** whenever it is no colder than planned; warm surfaces |
| `Building.HotWater` | energy to heat water | **a more efficient heater uses less energy** |
| `Building.Lighting` | number of luminaires (lumen method) | **`⌈E A / (Φ U M)⌉` luminaires give at least the illuminance `E`** |
| `Building.ModelReferences` | references in building models (BIM) | **every reference holds** (storeys, hosts, supports); **every structural element has a load path to a foundation** |
| `Building.Quantities` | bill of quantities | **stays in the budget** |
| `Building.RainHarvest` | rainwater collected by a roof | **a larger roof collects more** |
| `Building.Reverberation` | echo time of a room | **twice the absorption, half the reverberation time** |
| `Building.SolarGain` | solar gain through a window | **shading never adds gain** |
| `Building.Ventilation` | ventilation rate of a room | **a fresh air flow meets both the air change and the per-person rate exactly when it meets each** |
