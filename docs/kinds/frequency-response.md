# Frequency-response certificates

| `kind` | Claim |
|---|---|
| `"frequency-response"` | vibrations stay within limits at every frequency of a band, not only at sampled ones |

A `frequency-response` certificate asks one question: when a machine `M ẍ + C ẋ + K x = f(t)` is
shaken at any frequency of a band, do its vibrations stay within limits? A computed curve shows the
answer at the frequencies that were tried. A lightly damped part has a peak so narrow that it can
stand between two of them. The checker answers for **every** frequency.

Schema: [`schemas/frequency-response.schema.json`](../../schemas/frequency-response.schema.json);
definitions: `Englib/Mechanical/Vibration/Response.lean`,
`Englib/Cert/Mechanical/Vibration/Response.lean`.

| Field | Type | Meaning |
|---|---|---|
| `M`, `C`, `K` | `n × n` | mass, damping and stiffness matrices, in consistent units |
| `band`, `unit` | two numbers; `"rad/s"`, `"Hz"` or `"rpm"` | lowest and highest frequency |
| `loads` | list | each load, acting alone: `force`, `velocity`, `acceleration` (`n` numbers each, optional) |
| `outputs` | list | what is limited: `displacement`, `velocity`, `acceleration` (`n` factors each, optional) and `limit` |
| `uncertain` | list, optional | values known only from `lo` to `hi`: a value `p` adds `p M`, `p C`, `p K` |
| `pieces` | whole number, optional | how many boxes the checker may use (20000 if not given) |

**Loads.** With the reference motion `s(t) = cos(ω t)`, a load is
`force · s + velocity · s' + acceleration · s''`.

* A force of constant amplitude: `force`.
* A rotating unbalance (mass `m` at radius `r`): its force grows as `m r ω²`; give `m r` in
  `acceleration`.
* A floor that shakes with amplitude 1 under a spring `k` and a damper `c`: `force` = `k`, `velocity`
  = `c`.

**Outputs.** An output is `Σ (displacementᵢ xᵢ + velocityᵢ xᵢ' + accelerationᵢ xᵢ'')`. The force that a
mount sends into the floor is an output with `k` in `displacement` and `c` in `velocity`.

**What it proves** (`VerifiedFrequencyResponse.within`), over the real numbers: for every frequency of
the band, and for every value of the uncertain parts in their ranges, under each load

* there is exactly one steady motion `x(t) = Re (z e^{iωt})` that obeys the equation of motion;
* along it, each output stays within its limit at every time.

It also proves that any other motion under the same load differs from the steady one by a free
vibration whose energy never grows (`VerifiedFrequencyResponse.settles`).

**How.** The checker cuts the band into boxes. In the middle of a box it computes, in floating
point, an inverse of `K + iωC − ω²M` and the response as a cubic polynomial in the frequency. These
are guesses. With exact fractions it then proves that the inverse is good enough for the whole
box, and bounds the error of the polynomial. Boxes are narrow at the peaks and wide elsewhere: the
number of boxes grows with the number of modes in the band, and very little with how light the
damping is. A chain of 30 masses with all its 30 resonances in the band (damping 1 %) takes 223 boxes
and about 2 seconds, one of 50 masses about 8 seconds.

**Refusals.** When an output goes over its limit, the message gives the frequency, the amplitude
and the uncertain values at the top of that peak, confirmed with exact fractions. When the
largest amplitude almost touches the limit, or when there is no damping at a resonance, the search
stops and the refusal starts with `not proved`.

**Conditions.** `M` must be symmetric and positive definite, `K` symmetric and positive semidefinite,
and `C` must never give energy (its symmetric part positive semidefinite; a gyroscopic, that is
skew, part is allowed). What an uncertain value adds must also be positive semidefinite, so write it
so that a larger value adds mass, damping or stiffness.

**Limits.** Linear model with viscous damping. One frequency at a time, and each load alone: two
loads that act together at the same frequency are one load. The start of the motion is not covered:
while it settles, the vibration can be larger than the steady one. The proof is about the matrices,
not about the built machine.

**Producing one.** The Python helper `frequency_response_certificate` writes the certificate and first
looks at sampled frequencies: if one already breaks a limit, it says so. `response_amplitude` gives the
amplitude at one frequency, for a drawing. `examples/python/frequency_response.py` has a mass on a
spring, solved by hand, and a pump on its mounts.
