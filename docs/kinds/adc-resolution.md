# ADC resolution certificates

| `kind` | Claim |
|---|---|
| `"adc-resolution"` | an analogue-to-digital converter has a step at most a size, and every reading is within one step below the input |

An `adc-resolution` certificate claims that an analogue-to-digital converter with `b` bits over a
full scale `F` has a step (one least significant bit) at most a given size, and so does any
converter with more bits (`Englib.Electronics.Quantizer`): the step is `F / 2ᵇ`, and the error of
rounding down is below one step. Units: the unit of the full scale (V).

**What it does not prove**: an ideal converter: noise, offset and nonlinearity give fewer effective
bits; the input must stay within the full scale.

Schema: [`schemas/adc-resolution.schema.json`](../../schemas/adc-resolution.schema.json);
authoritative definitions: `Englib/Electronics/Quantizer.lean`,
`Englib/Cert/Electronics/AdcResolution.lean`.
