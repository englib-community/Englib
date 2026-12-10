# Communications engineering (4006)

[Back to the overview](../../README.md#what-is-in-englib)

| Module | Contents | Key proved results |
|---|---|---|
| `Communications.Signal.Digital` | rounding and error correction | **few errors are corrected** |
| `Communications.Radio` | radio links | range; twice as far, a quarter of the power |
| `Communications.Routing` | shortest routes | **no route is shorter** |
| `Communications.FibreLink` | power budget of an optical fibre link | **the link works exactly when it is no longer than `maxLength`** |
| `Communications.Window` | keeping a data link busy | **a window of `1 + 2a` frames keeps the link fully busy** |
| `Communications.Orbit` | orbits of communication satellites | **gravity holds a satellite on a circle exactly when `r³ = μ T² / (4π²)`** |
| `Communications.Antenna` | antenna size and radiated power | twice the frequency, half the dipole; **EIRP adds in decibels** |
| `Communications.ErlangB` | how many lines a telephone exchange or call centre needs | **more lines, fewer blocked calls**; the blocking stays between 0 and 1 |
| `Communications.Diffusion` | molecules as messengers (diffusion) | **twice the distance, four times the time** |
| `Communications.Nyquist` | Nyquist bit rate | **a noiseless channel of bandwidth `B` with `2ᵏ` levels carries up to `2 B k` bit/s** |
