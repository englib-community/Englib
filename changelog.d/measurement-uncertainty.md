- Core: measurement uncertainty (`Core.Formula.Uncertainty`, kind `measurement-uncertainty`),
  following the GUM (JCGM 100:2008) but without its first-order approximation: the mean square
  deviation of a result is at most `(Σ Lᵢ uᵢ)²` whatever the correlations, with `Lᵢ` the exact
  slope bounds of the model over the input ranges; for a linear model with independent inputs,
  the GUM formula `Σ cᵢ² uᵢ²` exactly. Producer `measurement_uncertainty_certificate`, example
  `examples/python/measurement_uncertainty.py`.
