- Physical constants: new module `Core.Constants` with the seven defining constants of the SI as
  exact fractions (BIPM, SI Brochure, 9th edition, Table 1), the Faraday and molar gas constants
  (exact products), standard gravity (3rd CGPM, 1901), and the Stefan–Boltzmann constant, exact
  over `ℝ` with rational bounds on both sides. The speed of light and the Boltzmann constant are
  proved equal to Physlib's. Checks that took a constant as input now use these values, and their
  certificates no longer carry it: `clock-bias` (`lightSpeed`), `particle-diffusion`
  (`boltzmann`), `reverse-osmosis` (`gasConstant`), `electrowinning-mass` (`faraday`),
  `confinement-energy` (`planck`), `coulomb-blockade` (`charge`, `boltzmann`) and
  `planet-temperature` (`sigma`).
- Fix: `radiation-loss` used the rounded CODATA value of `σ`, which is slightly below the exact
  one, so a claimed upper bound on the loss could be too low by a few parts in 10¹¹. It now checks
  the claim at both bounds of the exact `σ`, and its theorem is about the exact value.
  `Radiation.stefanBoltzmann` is deprecated.
