# Quantum gate error budget certificates

| `kind` | Claim |
|---|---|
| `"gate-budget"` | a quantum circuit succeeds with at least a probability, and so does any shorter one |

A `gate-budget` certificate claims that a quantum circuit of `n` gates, each failing with a
probability `p`, succeeds with at least a given probability, and so does any shorter circuit
(`Englib.Electronics.QuantumGates`): the success is `(1 − p)ⁿ ≥ 1 − n p`, so `n p ≤ 1 − s` is
enough. Units: probabilities.

**What it does not prove**: independent gate errors, each failing the run; correlated errors,
leakage and error correction are not covered.

Schema: [`schemas/gate-budget.schema.json`](../../schemas/gate-budget.schema.json);
authoritative definitions: `Englib/Electronics/QuantumGates.lean`,
`Englib/Cert/Electronics/GateBudget.lean`.
