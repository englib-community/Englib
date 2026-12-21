- Sparse models from data (`Core.SparseModel`): new kind `sparse-model`. A model made of a few
  monomials of the measured variables fits every data point within a tolerance (checked
  exactly, the terms computed by the checker from the data); excluded sets of terms carry
  Farkas weights proving that no model using only their terms fits, which proves the model
  irreducible (no term can be dropped) or the sparsest of its library. Python: `monomials`,
  `stlsq` (the thresholded least squares of SINDy), `exclusion`, `sparse_model_certificate`;
  example `sparse_model.py`.
