- `variety-reduction`: optional tolerances on extra cost (`lightest`, `perUseTolerance`,
  `totalTolerance`): each use at most a share of the lightest design's parts cost above its own
  cheapest type, all uses together at most another share; checked on the chosen assignment
  (`VerifiedVarietyReduction.within_tolerance`, `light_le`, `Problem.partsCost_light_le`).
  Python: `tolerance=(per_use, total)` in `reduce_variety` and the certificate, defaults
  `PER_USE_TOLERANCE` (1 %) and `TOTAL_TOLERANCE` (3 %), `tolerance=None` for none;
  `lightest_types`. The bolt example now keeps 62 kinds within 1 % and 3 %.
