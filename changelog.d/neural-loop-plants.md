- **Nonlinear plants in `neural-loop`**: `plant` gives the next state of the plant as operations of a network graph
  (products of states, sines, exponentials, reciprocals), after the controller in the same graph
  (`Control.NeuralLoop.Plant.stays`). Old certificates are read as before.
- **Differential equations in `neural-loop`, at every real time**: with `period`, `plant` is the speed of the state,
  and the command of each sample is held until the next one. The state is proved to stay in the regions between the
  samples too, with the error of the discrete step counted and a disturbance that may change at every instant
  (`Control.NeuralLoop.Flow.stays`, `limits`).
- **`Core.NeuralNet.Tangent`**: the slope of a network graph along a motion of its input, written as more operations
  of the graph, with the proof that it is the derivative (`Tangent.go_spec`).
- Examples: `neural_pendulum_instant.py` (a pendulum with its true sine) and `neural_vehicle.py` (a vehicle in its
  lane, with products of states).
