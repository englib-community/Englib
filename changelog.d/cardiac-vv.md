- Cardiac simulation verification and validation, four new kinds:
  - `cardiac-bath-convergence`: the bidomain test problems with a bath of the FDA cardiac
    electrophysiology test suite (2023, Section 3.3). Their exact solution is proved in
    `Biomedical.CardiacTestProblems` (voltage, extracellular potential in tissue and bath,
    interface continuity and current balance, flux and ground). The checker checks the order of
    convergence of `V` in the tissue and of the extracellular potential everywhere, grounded or
    up to a constant.
  - `activation-times`: activation times (first crossing of a threshold, 0 mV in Niederer et
    al. 2011), action potential durations `APD_x` and conduction velocities, recomputed from the
    voltage traces (new model `Biomedical.ActionPotential`).
  - `guccione-stress`: a unit test of the material routine of a cardiac mechanics code for the
    Guccione law of the benchmark of Land et al. (2015). The new model `Biomedical.Guccione`
    proves `∂W/∂E_ij = C e^Q B_ij E_ij`.
  - `risk-informed-credibility`: a credibility plan or assessment following the FDA guidance of
    2023 (after ASME V&V 40). It checks the model risk from influence and consequence (Figure 2,
    or the project's grid), a rationale for every level below the one commensurate with the
    risk, and that every assessed level reaches its goal.
- Python: `cardiac_bath_certificate`, `fda_bath_exact`, `activation_time`,
  `action_potential_duration`, `activation_times_certificate`, `guccione_stress`,
  `guccione_stress_certificate`, `LAND_2015_GUCCIONE`, `fda_2023_model_risk`,
  `risk_informed_credibility_certificate`; four examples with valid and invalid certificates.
