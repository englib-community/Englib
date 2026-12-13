# Controllability certificates

| `kind` | Claim |
|---|---|
| `"controllability"` | the inputs can steer every state; the sensors can see every state |

A system moves in whole steps: `x(k+1) = A x(k) + B u(k)`, and the sensors read
`y(k) = C x(k)`. Here `x` holds the `n` states, `u` the inputs, `y` the sensor readings.

A `controllability` certificate gives `A` (`n × n`) and at least one of:
- `B` (`n × m`, one column per input): asks whether the inputs can steer every state;
- `C` (`p × n`, one row per sensor): asks whether the sensors can see every state.

`states` (optional) names the states for the messages.

**What it proves.**
- **Controllable** (`VerifiedControllability.reach`): starting from rest, the inputs can bring
  the system to any state in `n` steps.
- **Observable** (`VerifiedControllability.recover`): a fixed formula turns the first `n` sensor
  readings into the starting state (with the inputs at zero).
- **Not controllable**: the checker names a combination of states that the inputs can never
  change (`StateSpace.stuck`): `the inputs can never change the combination level of tank 1 −
  level of tank 2`.
- **Not observable**: the checker names a change of the starting state that the sensors can never
  see (`StateSpace.same_outputs`): `the sensors cannot tell apart two starting states that differ
  only in position`.

The "never" parts hold for all time, not only for `n` steps. The proof uses the Cayley–Hamilton
theorem.

**How.** These are the usual (Kalman) rank tests on `[B, AB, …, Aⁿ⁻¹B]` and on
`[C; CA; …; CAⁿ⁻¹]`. The checker finds the answer itself, and Lean checks it:
- To show full rank, it works with whole numbers modulo the prime `2³¹ − 1`. If the matrix has
  full rank modulo that prime, it has full rank over the fractions too: its determinant is not a
  multiple of the prime, so it is not 0 (`StateSpace.inputFormula_of_mod`). The numbers stay
  small, where exact fractions in `Aᵏ B` grow to thousands of digits.
- To refuse, it uses exact fractions and finds the combination that cannot move.

Sensors are handled as inputs of the transposed system (`Aᵀ`, `Cᵀ`).

**Limits.** The proofs are for steps (discrete time). For `ẋ = A x + B u` (continuous time), the
same matrices give the usual rank test, but Englib does not prove its meaning in continuous
time. Large dense systems take longer: about 12 s for 80 states and 76 s for 160 (one input,
one sensor).

Schema: [`schemas/controllability.schema.json`](../../schemas/controllability.schema.json);
definitions: `Englib/Core/Dynamics/Controllability.lean`,
`Englib/Cert/Core/Dynamics/Controllability.lean`.
