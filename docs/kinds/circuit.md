# Circuit certificates

| `kind` | Claim |
|---|---|
| `"circuit"` | currents and voltages of a linear circuit stay within limits |

A `circuit` certificate gives `ground` (the node with voltage zero), `branches` and `nodes`. A
branch goes from `u` to `v` with resistance `r > 0`, reactance `x` (positive for a coil, negative
for a capacitor), a voltage source `eRe`, `eIm` pushing current from `u` to `v`, the current `iRe`,
`iIm` and its `limit`. A node has the current fed in from outside `jRe`, `jIm`, the voltage `vRe`,
`vIm` and its `limit`. Pairs are real and imaginary parts; all values are peak values. In direct
current, reactances and imaginary parts are zero. Schema:
[`schemas/circuit.schema.json`](../../schemas/circuit.schema.json); definitions:
`Englib/Electrical/Circuits/Network.lean`, `Englib/Cert/Electrical/Circuits/Network.lean`.

**What it proves** (`VerifiedElectricCircuit.abs_current_le`, `voltage_le`): in every real solution
of Kirchhoff's and Ohm's laws, currents (at every moment) and voltages are within their limits.
Not checked: that the parts are linear and have the stated values, switching on, other frequencies.

**From SPICE.** `spice_circuit_certificate` reads a SPICE netlist with resistors, inductors,
capacitors and independent voltage and current sources. It solves the circuit exactly and writes
this certificate. Every branch needs a resistance, so an inductor, capacitor or voltage source
must give its series resistance with the LTspice keyword `Rser=`.
- `"dc"` analysis: inductors become shorts, capacitors are left out (open), sources use their
  `DC` value.
- `("ac", f)` analysis: sources use their `AC` value at the frequency `f`. The reactances are
  rounded to fractions (π to 15 digits), and the proof is about those reactances.
- Refused, with the reason: diodes, transistors, sub-circuits, controlled sources and `.param`.

Example: [`spice_filter.py`](../../examples/python/spice_filter.py), a voltage divider in DC and an
RC low-pass filter at 1 kHz.
