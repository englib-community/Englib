# Buckling certificates

| `kind` | Claim |
|---|---|
| `"buckling"` | a structure is stable for every load factor up to a given value |

A `buckling` certificate gives the stiffness `K`, the geometric stiffness `KG` of the reference load, the `factor` claimed stable, and optionally a `trial` buckling shape and a `required` factor. An optional second-order check gives a load factor `level`, an extra `load` (a side load, or the forces that stand for an initial crookedness), the `displacement` of the solver and a `limit`. Schema:
[`schemas/buckling.schema.json`](../../schemas/buckling.schema.json).

**What it proves**: `K − μ KG` is positive definite for every `μ` from 0 to `factor` (the energy criterion), by an exact `LDLᵀ` factorisation the checker computes itself. With a trial shape, the structure is also shown not stable at its Rayleigh quotient, so the critical factor is bracketed. With the second-order check: `(K − level KG) displacement = load` exactly and every displacement is at most `limit` in size; since the structure is stable at `level`, this displacement is the only solution. Not covered: yielding, cracking, large rotations, loads that turn with the structure.

**Higher buckling factors** (optional `modes`): claims `{"mode": k, "lo": a, "hi": b}`, "buckling
factor number `k` lies in `[a, b)`" (1 is the lowest; repeated factors count once each; `0 < a`).
The checker factorises `K − a KG` and `K − b KG` exactly. The number of negative pivots is the
number of buckling factors below that value (Sylvester's law of inertia,
`ModeCount.card_buckle`). It needs `K` positive definite and `KG` symmetric. Definitions:
`Englib/Cert/Core/Modes/Buckling.lean`. The Python helper `buckling_brackets` finds the ranges.
This says where the factors of the model lie, not how the structure behaves after buckling.

**Buckled shapes**: a claim can also carry a computed `shape` and a lowest `mac`. The checker then
needs the factor to be alone in its range (exactly `k − 1` factors below `lo`, `k` below `hi`).
It proves that the MAC between `shape` and the true buckled shape is at least `mac`. The MAC
here weighs by the stiffness: `(φᵀ K v)² / (vᵀ K v)` with `φᵀ K φ = 1`. The proof is the one for
vibration shapes (`ModeShape`), applied to the pair `(−KG, K)`. The Python helper
`buckling_shapes` gives such claims.
