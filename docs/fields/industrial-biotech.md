# Industrial biotechnology (3106)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `IndustrialBiotech.Growth` | growth of cells | logistic curve; **largest harvest** |
| `IndustrialBiotech.EnzymeKinetics` | Michaelis–Menten kinetics, competitive inhibition | `v < V_max`, `v(K_m) = V_max / 2`, substrate for a given fraction, **Lineweaver–Burk**, inhibition never increases the rate |
| `IndustrialBiotech.Aeration` | oxygen for cells in a fermenter | **the cells get enough oxygen exactly when their demand is below `kLa C*`** |
| `IndustrialBiotech.Biosensor` | binding in an affinity biosensor (Langmuir) | **half the sites are bound when the concentration equals `K_D`** |
| `IndustrialBiotech.Monod` | microbial growth (Monod) | **growth never exceeds `μmax`; half of it at `S = Ks`** |
| `IndustrialBiotech.PCR` | copies made by PCR | **at full efficiency each cycle doubles the DNA** |
| `IndustrialBiotech.Nanocarrier` | drug loading of nanocarriers | **the drug content is always below 1** |
| `IndustrialBiotech.Fermenter` | productivity of batch fermenters | **a shorter turnaround between batches raises the productivity** |
| `IndustrialBiotech.Recovery` | overall yield of a purification train | **the overall yield of a train of steps is at most the yield of any one step** |
| `IndustrialBiotech.Sterilization` | decimal reductions in sterilization | **after `n` decimal reductions `N₀ / 10ⁿ` survive; more reductions, fewer survivors** |
