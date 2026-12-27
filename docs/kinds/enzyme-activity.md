# Enzyme stability certificates

| `kind` | Claim |
|---|---|
| `"enzyme-activity"` | an enzyme keeps at least an activity after a time and at every earlier time |

An `enzyme-activity` certificate claims that an enzyme keeps at least an activity after a time, and
at every earlier time (`Englib.IndustrialBiotech.EnzymeStability`): `A₀ e^(−k t)`, with the
exponential bounded exactly. Units: activity units, 1/h, h.

**What it does not prove**: first-order inactivation at one temperature, with the rate measured
under the process conditions.

**Inputs refused**: a negative `time`.

Schema: [`schemas/enzyme-activity.schema.json`](../../schemas/enzyme-activity.schema.json);
authoritative definitions: `Englib/Core/Elementary/Exp.lean`,
`Englib/Cert/IndustrialBiotech/EnzymeStability.lean`.
