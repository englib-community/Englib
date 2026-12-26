- **New kind `neural-loop`** (`Englib.Control.NeuralLoop`): a linear plant steered by a neural network stays in a
  chain of regions at every step, for ever, whatever the disturbance, the error of the command and the error of the
  measured state within their bounds. `NeuralLoop.gEval_ops` (a step of the loop is a network graph), `step_mem`,
  `stays`, `limits`; `Cert.VerifiedNeuralLoop.stays`, `limits_hold`. Python: `neural_loop_certificate`,
  `neural_loop_regions`; example `examples/python/neural_pendulum.py`, an inverted pendulum.
