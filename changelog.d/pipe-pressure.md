- **The pressure at the nodes of a water network** (`pipe-network`): with `elevations` and `minPressureHead`,
  `maxPressureHead` or both (one number, or one entry per node), the checker proves that the network has exactly one
  exact steady state and that its pressure heads `H − z` keep the limits. The certified heads are within (junctions ×
  tolerance) of the exact ones (`PipeNetwork.SteadyState.head_dist_le`, `PipeNetwork.exists_steadyState`), and that is
  taken off the margin. A refusal names the node and the missing pressure. New verdict `pressure-ok`; certificates
  without these fields keep their answers.
