- New kind `elastic-brick-error`: a bound on the error in energy of a finite element displacement
  for 3D linear elasticity on a solid made of bricks (a linear material per brick, loads per
  volume, fixed parts and tractions on the boundary), from a balanced stress (the constitutive
  relation error; `Englib.ElasBrick.Sol.energy_le`). Python: `elastic_brick_fem`,
  `elastic_brick_error_certificate` (balanced stress from Maxwell stress functions on tricubic
  Hermite bricks), `elastic_isotropic`, `elastic_brick_faces`; example `elastic_block_error.py`.
