- **New certificate kind `linkage-forces`**: velocities, accelerations, pin forces, guide forces and
  motor torque of a planar mechanism (slider-crank, four-bar linkage, several loops) stay within
  limits at every angle of the crank and every speed of a range, from the equations of Newton and
  Euler; the forces are proved to exist and to be unique. New in `Core`: `Poly.Track`, quantities
  followed by polynomials with an error (Taylor models). Python: `linkage_forces_certificate`,
  `linkage_forces`.
