# Electronics, sensors and digital hardware (4009)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Electronics.Diode` | diodes | **exactly one operating point** |
| `Electronics.Amplifier` | amplifiers with feedback | **gain within limits** despite tolerances |
| `Electronics.Filter` | filters and resonance | peak of a resonance; sharper with a higher order |
| `Electronics.Logic` | logic circuits | **two circuits do the same**; the adder adds |
| `Electronics.Netlist` | logic schematics (netlists) | **one driver per net, no loop without a flip-flop, so the inputs and the state fix every net**; fan-out within a limit; **each row of the truth or state table holds** |
| `Electronics.Equivalence` | equivalence of two netlists | **the same outputs and next state for every input and state**, from a SAT solver's proof checked by Lean's verified LRAT checker |
| `Electronics.SeqEquivalence` | equivalence after reset | **the same outputs at every clock step after reset, for every input sequence** (k-induction, two checked SAT proofs, with an invariant if needed); the flip-flops need not match |
| `Electronics.Arithmetic` | arithmetic circuits (multipliers, adders) | **the outputs compute the formula (for example `p = a · b`) for every input**, by algebra: gate polynomials rewritten from the outputs to the inputs, with adder rules checked on small cones |
| `Electronics.Property` | assertions and covers of circuits with flip-flops | **every property signal is 1 at every clock step after reset, for every input sequence**, by k-induction with checked SAT proofs; covers: an input sequence that makes an event happen |
| `Electronics.ArithAdder` | fast adders inside arithmetic circuits | **a group of gates claimed to be an adder adds** (`s + 2^n · cout = a + b + cin`), by a checked SAT proof against a ripple-carry adder that is itself proved by algebra; then multipliers with a carry look-ahead or prefix final adder are proved |
| `Electronics.Converter` | power converters | output voltage; ripple |
| `Electronics.Sensor` | measuring bridges | when they read zero |
| `Electronics.Matching` | cables and loads at radio frequency | **a passive load never reflects more than it receives**; no reflection exactly when matched |
| `Electronics.Parallel` | running a program on many processors | **Amdahl: the serial part caps the speed-up** |
| `Electronics.Quantizer` | analogue-to-digital converters | **the error is less than one step**; one more bit halves the step |
| `Electronics.Switching` | power of digital chips | half the voltage, a quarter of the power |
| `Electronics.CurrentLoop` | industrial 4–20 mA signals | reading back the value is exact; **a broken wire reads below the range** |
| `Electronics.Photodiode` | light sensors | **same efficiency, longer wavelength, more current per watt** |
| `Electronics.SolarCell` | efficiency of a solar cell | **efficiency = fill factor × Voc × Isc / (G A)**; the fill factor is at most 1 |
| `Electronics.TestCoverage` | chips that pass the test but are bad | **full test coverage, no bad chip shipped**; more coverage, fewer escapes |
| `Electronics.Divider` | voltage dividers with resistor tolerances | **worst-case output bounds from the resistor tolerances** |
| `Electronics.LogicLevels` | logic levels between chips (TTL, CMOS) | **every high read as high, every low as low, no overvoltage** |
| `Electronics.Components` | common parts (1N4007, 2N2222A, NE555, …) and their maximum ratings (catalog) | catalog data; secondary source, to be checked |
| `Electronics.ESeries` | the resistor values sold (E6 to E96, IEC 60063) | catalog data; values from a secondary source, to be checked |
| `Electronics.QuantumGates` | error budget of a quantum circuit | **`n` gates with error `p` succeed with probability at least `1 − n p`** |
