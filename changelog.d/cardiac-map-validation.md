- `paired-comparison`: validation of simulated against measured values at the same sites (an
  activation or APD map, for example) by the RMS error and Pearson's correlation, as in
  Pathmanathan and Gray (2018); both decided exactly with the square roots squared out
  (`Englib.Core.Validation.Paired`). Python `paired_comparison`,
  `paired_comparison_certificate`; example `cardiac_map_validation.py` (synthetic measurements;
  a model with its fibres turned is refused).
