# Resources engineering and extractive metallurgy (4019)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Resources.Nuclear.Multiplication` | neutron generations with factor `k` and a source | a margin below 1 **bounds the population for ever**; at `k ≥ 1` it grows without bound |
| `Resources.Nuclear.KEff` | discrete criticality problem `F φ = k M φ` | an importance vector **brackets `k`**, whatever program found it |
| `Resources.Nuclear.PointKinetics` | point kinetics with delayed neutrons, power feedback | inhour solutions solve the equations; power grows **exactly** when reactivity is positive; a negative coefficient self-corrects |
| `Resources.Nuclear.FuelRod` | pellet temperature, coolant heating, boiling margin (DNBR) | heat balance; hottest at the centre; margin survives a bounded correlation error |
| `Resources.Nuclear.DecayHeat` | decay heat after shutdown | never rises: cooling that suffices once **suffices ever after** |
| `Resources.Nuclear.Validation` | code against benchmark experiments | bias bound; validated subcriticality, **only with a proof of being in range** |
| `Resources.Nuclear.CoreCooling` | emergency core cooling criteria, country as data; United States: 10 CFR 50.46(b) | exact checks leave only the criteria that need evidence |
| `Resources.Nuclear.PublishedBenchmarks` | three published critical experiments and a calculation of each | the worst bias, exactly |
| `Resources.Nuclear.CoreDesign` | feedback coefficients and shutdown, country as data; France: ASN guide 22 (a recommendation) | checks leave only evidence; negative coefficients make reactivity **fall** with power |
| `Resources.Nuclear.Xenon` | iodine and xenon | equilibrium and saturation; xenon rises after a shutdown **exactly** when `γ_X λ_X < γ_I s` |
| `Resources.Nuclear.FuelUse` | fissile stock at constant power | cycle length; breeding |
| `Resources.Nuclear.ThermalBenchmarks` | 140 published experiments with low-enriched uranium in water | the worst bias; refused for applications, since no range was published |
| `Resources.Nuclear.LatticeBenchmarks` | 34 published experiments, with their range | worst bias; **anything outside the range is refused** |
| `Resources.Nuclear.RodBenchmarks` | 25 published experiments with light water reactor rods | worst bias; **refused outside the range** |
| `Resources.Nuclear.ContainmentTests` | three steam tests of a real containment | the model never gives less than measured; other sizes refused |
| `Resources.Nuclear.SteamGenerator` | hot water boils water through tubes | heat bounds; **fewer tubes never transfer more heat** |
| `Resources.Nuclear.Containment` | pressure after a steam release; leaks | within the design pressure; bound of the loss |
| `Resources.Nuclear.Decay` | waiting for radioactivity to fall below a limit | **what is left is at most the limit** (safe-side bound) |
| `Resources.Nuclear.PressureEquipment` | pressure equipment rules by country (France: orders of 1999 and 2015) | compliance, with the evidence left visible |
| `Resources.Nuclear.Plant` | fuel pool, supplies, safety trains, net power; France: ASN guide 22 (a recommendation) | time to boil; a store lasts; checks leave only the failure assumptions |
| `Resources.Nuclear.Shielding` | attenuation through layers, build-up factor | a thickness test that meets a target |
| `Resources.Nuclear.CriticalitySafety` | criticality regulations, country as data; France: ASN decision 2014-DC-0462, articles 2-3, 2-4, 3-2.2 | exact checks plus explicit evidence give compliance; **compliance implies subcriticality** if the uncertainties are right |
| `Resources.Nuclear.DoseLimits` | dose limits of workers, country as data; France: Code du travail R. 4451-6 to R. 4451-8 | monthly totals bound **every** period of consecutive months; compliance for a named reading of the law |
| `Resources.Mining.Balance` | separating ore | share and recovery from samples |
| `Resources.Petroleum.Inflow` | oil or water flowing into a well | the rate is proportional to the drawdown; a larger drainage area gives less per bar |
| `Resources.Geomechanics.Slope` | long natural slopes | **a dry sand slope stands exactly when it is no steeper than its friction** |
| `Resources.Mining.Cutoff` | which rock is worth processing | **ore pays exactly from the cut-off grade** |
| `Resources.Electrowinning` | metal plated by a current | Faraday: the time found gives the mass asked; **energy per kilogram does not depend on the current** |
| `Resources.Washing` | washing a solution out of solids | **each wash leaves less**; more wash water leaves less |
| `Resources.Ellingham` | when a metal oxide can be reduced | **the reaction runs exactly above `ΔH / ΔS`** when the entropy grows |
| `Resources.Blending` | grade of blended ore | **the blend grade lies between the lowest and the highest grade** |
