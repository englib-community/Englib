# Building (3302)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Building.HeatLoss` | insulation and heating of buildings | **the heating suffices** whenever it is no colder than planned; warm surfaces |
| `Building.EarnedValue` | cost of a project | **over budget exactly when…** |
| `Building.Quantities` | bill of quantities | **stays in the budget** |
| `Building.Reverberation` | echo time of a room | **twice the absorption, half the reverberation time** |
| `Building.Clash` | clash detection in building models (BIM) | **two boxes share a point exactly when they overlap on every axis** |
| `Building.ModelReferences` | references in building models (BIM) | **every reference holds** (storeys, hosts, supports); **every structural element has a load path to a foundation** |
| `Building.Lighting` | number of luminaires (lumen method) | **`⌈E A / (Φ U M)⌉` luminaires give at least the illuminance `E`** |
| `Building.CostIndex` | updating costs with a price index | **updating in two steps is the same as in one** |
| `Building.Crew` | duration of work for a crew | **twice the crew, half the time (when the work can be shared)** |
| `Building.Ventilation` | ventilation rate of a room | **a fresh air flow meets both the air change and the per-person rate exactly when it meets each** |
| `Building.Egress` | width of exits | **exits let `P` people out exactly when `P w ≤ W`** |
