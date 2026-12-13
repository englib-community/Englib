# Joint group certificates

| `kind` | Claim |
|---|---|
| `"joint-group"` | a group of bolts or welds carries its load (no standard is checked) |

A certificate of kind `joint-group` gives
`pieces`, `fx`, `fy`, `moment`, `allowed`. A piece has `area`, `x` and `y`, from the centre.
Schema: [`schemas/joint-group.schema.json`](../../schemas/joint-group.schema.json); definitions:
`Englib/Mechanical/Machine/Group.lean`, `Englib/Cert/Mechanical/Machine/Group.lean`.

**What it proves**: a group of bolts or welds carries its load (no standard is checked).
