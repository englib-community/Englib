- `guccione-uniaxial` (new kind): the uniaxial fibre test of a cardiac mechanics code. An
  incompressible block of Guccione material is stretched along its fibres, its lateral faces
  free. `Biomedical.Guccione` proves the closed-form nominal stress
  `λ C e^Q (b_f E₁₁ − b_t E₂₂/λ³) + λ T_a` (`nominal_eq`), and the checker compares the code's
  stresses with it. The example shows the error of a quasi-incompressible penalty that is too
  soft.
- `guccione-stress`: optional `activeTension`, the active stress `T_a f fᵀ` of Land et al.
  (2015, Eq. (2.13)).
- Python: `guccione_uniaxial_stress`, `guccione_uniaxial_certificate`; `guccione_stress` and
  `guccione_stress_certificate` take an active tension.
- Slides "Englib for research simulation" (`docs/slides/research-vv.tex` and its text version):
  four new frames on cardiac V&V. They cover the bidomain with bath, the Guccione law
  (material routine and uniaxial test), quantities of interest read off traces, and the FDA
  2023 risk-informed credibility framework. Every output shown is the checker's.
