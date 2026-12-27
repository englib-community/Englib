# Torsion box certificates

| `kind` | Claim |
|---|---|
| `"torsion-box"` | the shear stress in a closed thin-walled section under torque is within an allowed stress |

A `torsion-box` certificate gives the `torque` (N·m), the enclosed `area` (m²), the wall `thickness` (m) and the `allowable` shear stress (Pa). Schema:
[`schemas/torsion-box.schema.json`](../../schemas/torsion-box.schema.json).

**What it proves**: the stress `T / (2 A t)` is at most the allowed one (Bredt). Buckling of the wall is not checked.

**Sign**: a negative `torque` is held to the same allowable stress.
