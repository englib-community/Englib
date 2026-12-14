# Parallel speed-up certificates

| `kind` | Claim |
|---|---|
| `"amdahl-speedup"` | a program speeds up at least by a factor on a number of processors |

An `amdahl-speedup` certificate claims that running a program with a parallel share `p` on `n`
processors speeds it up at least by a given factor (`Englib.Electronics.Parallel`, Amdahl's law):
the speed-up is `1 / ((1 − p) + p / n)`, never above `n` nor above `1 / (1 − p)`. Units: none.

**What it does not prove**: a fixed problem size and perfect sharing of the parallel part (Amdahl's
law); communication and memory contention lower the real speed-up.

Schema: [`schemas/amdahl-speedup.schema.json`](../../schemas/amdahl-speedup.schema.json);
authoritative definitions: `Englib/Electronics/Parallel.lean`,
`Englib/Cert/Electronics/Amdahl.lean`.
