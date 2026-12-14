# Repetition code certificates

| `kind` | Claim |
|---|---|
| `"repetition-code"` | sending each bit three times with a majority vote fails at most with a probability, never more than one copy |

A `repetition-code` certificate claims that sending each bit three times with a majority vote fails
at most with a probability, never more than one copy alone (`Englib.Communications.Repetition`): the
error is `3 p² − 2 p³`. Units: probabilities.

**What it does not prove**: independent flips of the three copies; bursts flip them together.

Schema: [`schemas/repetition-code.schema.json`](../../schemas/repetition-code.schema.json);
authoritative definitions: `Englib/Communications/Repetition.lean`,
`Englib/Cert/Communications/RepetitionCode.lean`.
