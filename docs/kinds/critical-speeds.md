# Critical-speeds certificates

| `kind` | Claim |
|---|---|
| `"critical-speeds"` | a rotor has no critical speed in a range, or all its critical speeds are located |

A shaft with discs does not only vibrate: its centre line **whirls**. A disc that tilts while it
spins pushes back with a gyroscopic moment, so the whirl frequencies change with the speed. A
speed is **critical** when a whirl frequency equals the speed itself, or a multiple of it: a small
unbalance then bends the shaft more and more. The usual tool is the Campbell diagram: whirl
frequencies computed at many speeds, and a line to cross them. This certificate decides for
**every** speed of a range, and counts, so that no crossing is missed.

Schema: [`schemas/critical-speeds.schema.json`](../../schemas/critical-speeds.schema.json);
definitions: `Englib/Mechanical/Rotor/CriticalSpeed.lean`, `Englib/Core/Modes/Pencil.lean`,
`Englib/Cert/Mechanical/Rotor/CriticalSpeed.lean`.

| Field | Type | Meaning |
|---|---|---|
| `planes` | `"same"` or `"different"` | are the supports the same in both planes? |
| `M`, `K` | `n × n` | mass and stiffness matrices (symmetric, positive definite) |
| `G` | `n × n` | gyroscopic matrix for the speed 1 rad/s |
| `uncertain` | list, optional | support stiffnesses from `lo` to `hi`: a value `p` adds `p K` |
| `unit` | `"rad/s"`, `"Hz"` or `"rpm"` | unit of the speeds |
| `multiple` | number `s`, optional | `Ω` is critical when a whirl has the frequency `s Ω` (1 if left out) |
| `claims` | list | see below |

**The same supports in both planes.** Give the matrices of one plane. A coordinate is a
displacement or a slope of the shaft at a disc. `G` is symmetric and holds the polar moment of
inertia of each disc at its slope; `M` holds its mass and its transverse moment. With `x` and `y`
the coordinates in the two planes, the motion is `M ẍ + Ω G ẏ + K x = 0`, `M ÿ − Ω G ẋ + K y = 0`.
A whirl is then a circle, run **forward** (with the rotation) or **backward**. An unbalance excites
only the forward ones.

**Different planes.** Give the matrices of all coordinates, `M q̈ + Ω G q̇ + K q = 0`, with `G`
skew. Forward and backward are then mixed, and `whirl` is `"any"`.

**Claims.** Each has `whirl` (`"forward"`, `"backward"` or `"any"`) and one of:

* `"clear": [low, high]`: no speed of the range is critical;
* `"critical": [[a, b], ...], "upTo": top`: every critical speed from 0 to `top` lies in one of the
  ranges, and each range holds at least one.

**What it proves**, for every value of the uncertain stiffnesses in their ranges:
`VerifiedCriticalSpeeds.clear` (at every speed of the range, the only free whirl at `s` times the
speed is rest), `none_missed` and `each_holds_one`.

**How.** A whirl at the frequency `s Ω` obeys `K φ = Ω² N φ`, with a matrix `N` that does not depend
on the speed. The checker factors `K − Ω² N = L D Lᵀ` with exact fractions at the two ends of a
range, and counts the negative entries of `D`. This count can only change at a critical speed.
Stiffer supports raise every critical speed, so for uncertain supports the lowest stiffness at one
end and the highest at the other are enough.

**Refusals.** When a range is not clear, the message gives a critical speed in it, found by
halving.

**Limits.** Small motions of a linear model without damping. Damping lowers the peak at a critical
speed; it can also make a rotor unstable (oil whip, damping inside the shaft), and this
certificate says nothing about that. The stiffness of the supports must not depend on the speed.
`π` is bounded by 20 digits when the unit is `"Hz"` or `"rpm"`.

**Producing one.** The Python helper `critical_speeds` lists the critical speeds,
`whirl_frequencies` gives the points of a Campbell diagram, and `critical_speeds_certificate` writes
the certificate. `examples/python/critical_speeds.py` has a Jeffcott rotor, solved by hand, and an
overhung disc.
