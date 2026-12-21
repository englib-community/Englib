- New kind `elastic-tri-error`: a bound on the error in energy of a finite element displacement
  for plane elasticity (plane stress or plane strain, a linear material, loads per area, fixed
  parts and pressures and shears on the edge), from a balanced stress (the constitutive relation
  error; `Englib.ElasTri.Sol.energy_le`). Python: `elastic_fem`, `elastic_tri_error_certificate`
  (balanced stress from an Airy stress function on Argyris' element), `elastic_plane_stress`,
  `elastic_plane_strain`; example `elastic_cantilever_error.py`.
