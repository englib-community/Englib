- **`manufactured-solution`**: a new kind for code verification by the method of manufactured
  solutions. The certificate gives a linear differential operator with polynomial coefficients
  (terms `coefficient`, `derivative`), a polynomial solution and the source term given to the
  code, in any number of variables; the checker differentiates the solution itself and proves
  `L u = f` coefficient by coefficient, so a source with a sign error is refused. Optional:
  Dirichlet, Neumann and Robin data on faces of a box (`box`, `boundary`), proved as identities
  on each face, and mesh studies (`convergence`) checked by the `order-of-accuracy` function.
  Proved: the formal partial derivative of a polynomial is the derivative of its values
  (`Manufactured.hasDerivAt_ev_update`, `Manufactured.multiDeriv_ev`), hence
  `(L u)(x) = f(x)` at every real point (`Manufactured.Solves.eq`,
  `Cert.VerifiedManufacturedSolution.solves_eq`, `boundary_eq`, `order_mem`). New module
  `Englib.Core.Verification.Manufactured`. Python: `manufactured_source`,
  `manufactured_boundary`, `manufactured_solution_certificate`, `poly_derivative`,
  `poly_product`, `poly_restriction`, `poly_value` (`englib_cert.manufactured`); example
  `examples/python/manufactured_solution.py`.
