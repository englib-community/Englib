# Ultrasound echo certificates

| `kind` | Claim |
|---|---|
| `"ultrasound-echo"` | at the border of two materials at most a given share of the ultrasound energy is sent back |

At a flat border between materials of acoustic impedances `y` and `z`, the share of the energy
sent back is `((z − y) / (z + y))²` and the rest passes (`Englib.Biomedical.Imaging.echo`,
`echo_add_pass`). The check is exact; the theorem gives both the echo and the share that passes.
A refusal suggests a matching layer (`Imaging.match_layer`: the best single layer has the
geometric mean of the two impedances).

**What it does not prove**: waves straight at a flat border, one frequency; absorption and
scattering are not counted. The impedances are inputs. A model only, **not medical advice**.

Schema: [`schemas/ultrasound-echo.schema.json`](../../schemas/ultrasound-echo.schema.json);
authoritative definitions: `Englib/Biomedical/Imaging.lean`, `Englib/Cert/Biomedical/Echo.lean`.
