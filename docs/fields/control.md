# Control engineering, mechatronics and robotics (4007)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is a PID loop stable?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, pid_certificate

good = pid_certificate(mass=(1, 2), damping=F(1, 2), stiffness=2, kp=20, ki=10, kd=5)
bad = pid_certificate(mass=(1, 2), damping=F(1, 2), stiffness=2, kp=20, ki=100, kd=5)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A mass-spring-damper with a PID controller. With an integral gain of 10 the closed loop is stable; with 100 it is not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Control.Adaptive` | model-reference adaptive control with unknown constant parameters and the update law `θ̂̇ = −γ e φ` | **`V = e² + (b/γ)|θ̂ − θ*|²` never increases** (`V̇ = −2 a e²`), so the tracking error and the parameter errors stay bounded, whatever the true parameters (convergence is not proved) |
| `Control.Contraction` | contraction of Lur'e systems whose nonlinearities have slopes within bounds; the metric is a sector certificate's `P` | **any two motions with the same input approach each other exponentially**, `V(x[k] − y[k]) ≤ ρᵏ V(x[0] − y[0])`, for every nonlinearity with slopes in the bounds (it may change with time); a derivative in `[a, b]` gives such slopes |
| `Control.Delay` | sampled-data loop with a computation or transport delay of one or `d` samples, or a delay that changes at every step (jitter, `1` to `D` samples) | augmented-state models (a buffer of states, or of the last commands), stability of the delayed loop, **stability whatever the delay at each step** (one certificate common to every delay), per-state bounds |
| `Control.DiffDrive` | steering a robot with two wheels | **the wheel speeds found give the motion asked** |
| `Control.Drift` | how far a controlled machine can drift | **a state that starts in the box stays in it**, tolerances and disturbances included; integral action |
| `Control.Feedback` | series, parallel, output feedback, a plant and a controller in a loop (also when outputs read inputs directly, `D ≠ 0`) | realisations agree with block-diagram semantics; with `D ≠ 0` the loop has **exactly one** solution |
| `Control.FeedbackLinearization` | feedback linearization of a polynomial system `ẋ = f(x) + g(x) u`: a feedback `u = α(x) + β(x) v` and coordinates `z = T(x)` | **along every motion, `ż = A z + B v` exactly** (a polynomial identity); with `v = K z` and a Lyapunov certificate of `A + B K`, **`z(t)` decays exponentially** |
| `Control.FixedPoint` | state feedback computed with integers: readings with a step, integer gains, an integer accumulator, a scaled and rounded command | the rounding is a bounded disturbance of the exact loop; with an invariant ellipsoid, **the states, readings, accumulators and commands stay within bounds at every step** (no overflow); certificates checked with fractions hold over the reals |
| `Control.Flexure` | lever amplification in micro-manipulators | **the lever trades force for motion: the work is the same** |
| `Control.GearRatio` | choosing a gear ratio for a motor | **the ratio `n` with `n² Jm = JL` gives the fastest acceleration** |
| `Control.GravityBalance` | arm balanced by a spring at every angle | **with `k a b = m g l`, the arm is balanced at every angle** |
| `Control.HInfinity` | performance: how much a system amplifies a disturbance (energy gain, `H∞`), bounded-real certificates | **dissipation inequality**; from rest, `Σ |z|² ≤ γ² Σ |w|²` for every disturbance and horizon |
| `Control.HInfinity.Continuous` | the same in continuous time, `ẋ = A x + B w` | `V̇ + |z|² ≤ γ² |w|²`; from rest, `∫₀ᵀ |z|² ≤ γ² ∫₀ᵀ |w|²` for every continuous disturbance |
| `Control.HTwo` | performance under random disturbances: the `H₂` norm (energy of the impulse responses, mean square output under white noise) | free motions: `Σ |z|² ≤ V(x₀)`; impulse responses: **total energy `≤ ν`** for every horizon |
| `Control.HTwo.Continuous` | the same in continuous time (`D = 0`) | `∫₀ᵀ |C x|² ≤ V(x(0))`; `Σ_j ∫₀ᵀ |z_j|² ≤ ν` |
| `Control.Interlock` | a guard interlock on a machine | **whatever the buttons, the machine never runs with the guard open** |
| `Control.InvariantEllipsoid` | a safe operating region: an ellipsoid of starting states, kept under bounded disturbances, with limits on commands (actuator saturation) and states | `V(x⁺) ≤ λV(x) + κ|w|²`; from `V(x₀) ≤ 1`, **every limit `(h · x[k])² ≤ b²` at every step** |
| `Control.InvariantEllipsoid.Continuous` | the same in continuous time | `V̇ ≤ −αV + κ|w|²`; **`(h · x(t))² ≤ b²` for every `t ≥ 0`** |
| `Control.InvariantEllipsoid.DwellTime` | a closed loop that switches between modes at least `τ` steps apart, with bounded disturbances | from `V(x₀) ≤ ℓ`, **`V(x[k]) ≤ jump · ℓ` and `xᵢ² ≤ (P⁻¹)ᵢᵢ jump ℓ` at every step** |
| `Control.InvariantEllipsoid.Switched` | the same for a closed loop that changes among several modes at every step, with disturbances | **the ellipsoid and every limit hold for every switching sequence** |
| `Control.Kalman` | mixing prediction and measurement | **no mix is better** |
| `Control.LQR` | optimal state feedback (linear-quadratic regulator): the cost `Σ xᵀQx + uᵀRu` of a gain `u = F x`, bounds from three matrix inequalities | the gain costs **at most `x₀ᵀPx₀`**; **no input sequence costs less than `x₀ᵀPl x₀`** (with its end state); so **within `1 + gap` of the best** |
| `Control.MotionProfile` | moving a robot axis from A to B | **the trapezoidal move covers exactly the distance**; it needs `d ≥ v²/a` |
| `Control.MotionScaling` | motion scaling in surgical robots | **the tremor at the tool is within `ℓ` exactly when the scale is at least `a / ℓ`** |
| `Control.Myoelectric` | muscle-signal control of a prosthesis | **a stronger muscle signal never gives a weaker command** |
| `Control.NeuralLoop` | a linear plant steered by a neural network, with bounded disturbances, command errors and measurement errors | with a chain of regions proved step by step, **the state stays in them at every time**, and every limit on the state holds |
| `Control.NeuralLoop.Flow` | a nonlinear differential equation steered by a neural network that samples the state and holds its command, with disturbances that change at every instant | **the state is in proved regions at every real time**, not only at the samples, with the error of the discrete step counted |
| `Control.NeuralLoop.Plant` | a plant given by a formula (products, sines, exponentials, quotients) steered by a neural network, with bounded disturbances, command errors and measurement errors | with a chain of regions proved step by step, **the state stays in them at every step** |
| `Control.PID` | controllers with three actions | **stable for every plant within limits** |
| `Control.Passivity` | passivity: a system that cannot create energy (force in, velocity out), with input and output excesses `ν`, `ρ` | `V(x⁺) ≤ V(x) + 2 w·z − ν|w|² − ρ|z|²`; from rest, **`0 ≤ Σ w · z`** for every input and horizon |
| `Control.Passivity.Continuous` | the same in continuous time (the positive-real lemma) | `V̇ ≤ 2 w·z − ν|w|² − ρ|z|²`; from rest, `0 ≤ ∫₀ᵀ w · z` for every continuous input |
| `Control.PurePursuit` | steering a robot or car to a point | **the arc chosen passes exactly through the goal** |
| `Control.RateLimiter` | rate limiter | **each step moves by at most `d`; a target within `d` is reached at once** |
| `Control.ResponseTime` | from a bound on the response time of a control task to the delays of the loop: the latest command ready is applied at each sample | **a response time in `(0, R]` gives a delay of `1` to `⌈R / h⌉` samples at every step**, also when commands overtake each other; **a certificate for those delays bounds every state** for every sequence of response times |
| `Control.Robotics.Arm` | robot arm with two links | reach; lost directions |
| `Control.Robotics.Inertia` | mass, centre and inertia matrix of a robot link | a real body can have them exactly when the test passes; masses within a box |
| `Control.Robotics.Motion` | chains of turning and sliding joints; capsules and boxes that they carry | clearance of two bodies at every time of a polynomial motion |
| `Control.Robotics.Pose` | a point of a tool carried by joints that each have an error | its greatest distance from a target, for every combination of the errors |
| `Control.Robotics.Separation` | a robot that slows in steps while a person comes nearer | the least distance between them until the robot has slowed down or stopped |
| `Control.Robotics.Speed` | the velocity of a point carried by turning and sliding joints | a bound of its speed at every time of a polynomial motion |
| `Control.Robotics.Torque` | the torque of each joint for a motion of a chain of links with mass | a bound at every time of a polynomial motion; the balance of energy |
| `Control.Sector` | a loop with a nonlinear part known only by a sector (saturation, dead zone, uncertain gain): `x⁺ = A x + B φ`, `y = C x` | `V(x⁺) ≤ ρV(x)` **for every nonlinearity in the sector**, decay, per-state bounds, convergence (circle criterion) |
| `Control.Sector.Continuous` | the same in continuous time, `ẋ = A x + B φ(t)` | `V̇ ≤ −2αV` **for every nonlinearity in the sector**, decay, per-state bounds, convergence (circle criterion) |
| `Control.Sector.Popov` | a loop with a fixed, continuous nonlinearity `f(y)` in the sector `[0, k]`: `ẋ = A x + B f(C x)` | Lur'e–Postnikov function `xᵀPx + 2Σηᵢ∫₀^{yᵢ}fᵢ`; `V̇ ≤ −2αV`, decay, per-state bounds, convergence (Popov criterion) |
| `Control.Servo` | position control: a servo follows a planned motion of its model with feedforward and a correction `F (x − r)`, under loads and feedforward errors | **the reference drops out of the error** (`e⁺ = (A + BF) e + B δ + E d`); with an invariant ellipsoid, **the following error and the correction stay within their limits at every step, for every planned motion** |
| `Control.SlidingMode` | sliding-mode control of a second-order plant with a bounded model error, with a boundary layer | **the layer is reached by `(s0 − φ)/η` and never left**; **the tracking error stays within `max(e0, max(s0, φ)/λ)`** and tends to within `φ/λ`, for every model error within the bound |
| `Control.SmallGain` | robust stability of a loop of two systems with proved energy gains (a model and its unmodelled dynamics) | **small-gain theorem**: with `γ₁γ₂ < 1`, `(1 − γ₁²γ₂²) Σ |z₁|² ≤ V₁ + γ₁² V₂` (from rest, outputs stay zero); with outside inputs, **a finite energy gain** over every horizon |
