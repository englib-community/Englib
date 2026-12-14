# Far-field distance certificates

| `kind` | Claim |
|---|---|
| `"far-field"` | a point lies in the far field of an antenna, and so does every point farther away |

A `far-field` certificate claims that a measurement or a link point lies in the far field of an
antenna of size `D` at the wavelength `λ`, and so does every point farther away
(`Englib.Communications.Antenna`): the far field starts at the Fraunhofer distance `2 D² / λ`.
Units: m.

**What it does not prove**: the Fraunhofer criterion (a phase error of at most π/8 across the
antenna) for antennas large against the wavelength; small antennas also need a few wavelengths of
distance, and the method of a measurement standard may ask for more.

Schema: [`schemas/far-field.schema.json`](../../schemas/far-field.schema.json);
authoritative definitions: `Englib/Communications/Antenna.lean`,
`Englib/Cert/Communications/FarField.lean`.
