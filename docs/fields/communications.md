# Communications engineering (4006)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*How many lines does a telephone centre need?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, erlang_certificate

good = erlang_certificate(traffic=5, lines=11, target=F(1, 100))
bad = erlang_certificate(traffic=5, lines=8, target=F(1, 100))
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

5 erlangs in the busy hour, at most 1 call in 100 blocked. Eleven lines are enough, eight are not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Communications.Aloha` | throughput of pure ALOHA | **never more than `1 / (2e)`** |
| `Communications.Antenna` | antenna size and radiated power | twice the frequency, half the dipole; **EIRP adds in decibels** |
| `Communications.Diffusion` | molecules as messengers (diffusion) | **twice the distance, four times the time** |
| `Communications.ErlangB` | how many lines a telephone exchange or call centre needs | **more lines, fewer blocked calls**; the blocking stays between 0 and 1 |
| `Communications.FibreLink` | power budget of an optical fibre link | **the link works exactly when it is no longer than `maxLength`** |
| `Communications.Nyquist` | Nyquist bit rate | **a noiseless channel of bandwidth `B` with `2ᵏ` levels carries up to `2 B k` bit/s** |
| `Communications.Orbit` | orbits of communication satellites | **gravity holds a satellite on a circle exactly when `r³ = μ T² / (4π²)`** |
| `Communications.Queue` | delay in a single-server queue | **Little's law; more traffic, more delay** |
| `Communications.Radio` | radio links | range; twice as far, a quarter of the power |
| `Communications.Repetition` | error of the triple repetition code | **never worse than one copy for `p ≤ 1/2`** |
| `Communications.Routing` | shortest routes | **no route is shorter** |
| `Communications.Signal.Digital` | rounding and error correction | **few errors are corrected** |
| `Communications.Window` | keeping a data link busy | **a window of `1 + 2a` frames keeps the link fully busy** |
