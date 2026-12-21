- Variety reduction (`Core.VarietyReduction`): few part types for many uses (bolts, profiles,
  bar sizes). New kind `variety-reduction`: every use is served by a kept type that meets its
  rules (`atLeast`, `atMost`, `equal`), at most `maxTypes` types are kept, and no choice of as
  many types costs less than a bound proved by weak duality. Python: `reduce_variety`
  (sequentially thresholded relaxation, as in SINDy, or a mixed-integer program),
  `variety_bound`, `variety_reduction_certificate`; example `variety_reduction.py`.
  `Frame.StrengthOK.mono`: stronger members pass a frame strength check too.
