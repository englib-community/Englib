# Electrical engineering (4008)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Do the currents of a resistor network obey the limit?* `pip install "englib-cert[check]"`, then:

```python
from englib_cert import Branch, check, circuit_certificate

from fractions import Fraction as F

def bridge(limit):
    pairs = [(1, 2, 10), (1, 3, 20), (2, 0, 30), (3, 0, 40), (2, 3, 50)]
    return circuit_certificate([Branch(0, 1, 1, limit, source=(12, 0))] +
                               [Branch(u, v, r, limit) for u, v, r in pairs], [0, 12, 12, 12])

good = bridge(limit=2)
bad = bridge(limit=F(1, 10))
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A 12 V battery of 1 Ω and a bridge of five resistors. No branch carries more than 2 A; a limit of 0.1 A is exceeded. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Electrical.Cable.VoltageDrop` | voltage drop in a cable | **the cable is within the drop limit exactly when its section is at least `minSection`** |
| `Electrical.Circuits.MaxPower` | most power a source can give a load | **never more than `V²/(4r)`**, reached when the load equals the source |
| `Electrical.Circuits.Network` | linear circuits in direct and alternating current | **only one answer** when resistances are positive; power balance; limits hold in every real answer |
| `Electrical.Circuits.Transient` | switching on and off: capacitor, coil, RLC loop | exponential approach, settling time, **stored energy never grows** |
| `Electrical.Circuits.Waveform` | from phasors to values in time | Kirchhoff's and Ohm's laws **at every moment**; coils and capacitors |
| `Electrical.Electromagnetics` | capacitors and coils | two in series hold less than either; twice the turns, four times the inductance |
| `Electrical.Generation.Hydro` | water turbines | **best flow: the pipe then loses a third of the head** |
| `Electrical.Machines.DCMotor` | direct current motors | energy; largest power |
| `Electrical.Machines.Transformer` | transformers, induction motors | **best load**; largest torque |
| `Electrical.Power.ACGrid` | grids in alternating current | **powers add up to the losses**; limits |
| `Electrical.Power.Cascade` | cascading outages of a power grid in the DC model, stage by stage | **the flows of a stage are unique**, so the lines that trip are the grid's; a checked cascade **stops within the limits, with a bounded load shed** |
| `Electrical.Power.CircuitTopology` | one-line diagrams: fed, protected, no loops | **every load fed and behind a breaker or fuse**; **in a radial network each cable carries at most the sum of the loads it feeds**, for any phase angles; every cable rated at least the nearest device upstream |
| `Electrical.Power.DCPowerFlow` | transmission grids in the DC approximation: susceptances, line limits, slack bus, line and generator outages, redispatch | **slack balance**, `Σ θ P = Σ f²/b ≥ 0`; exact checking of flows and line limits; **N−1 security** for line and generator outages |
| `Electrical.Power.Line` | lines and ideal transformers | exact voltage and losses; **a higher voltage, less loss** |
| `Electrical.Power.Photovoltaic` | solar modules in a string | **the string stays below the inverter limit on the coldest day** |
| `Electrical.Power.PowerFlow` | the AC power-flow equations of a grid as formulas: slack, PQ and PV buses, loads given as ranges | **for every load in its range, exactly one set of voltages in the box solves the equations** (Krawczyk test); the formulas are the powers of `ACGrid` |
| `Electrical.Power.Storage` | solar power and batteries | **demand met, battery within its limits** at every step; round trip |
| `Electrical.Power.ThreePhase` | balanced three-phase power | the phases sum to zero; **constant power** |
