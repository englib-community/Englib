- `niederer-benchmark` (new kind): the N-version cardiac electrophysiology benchmark of Niederer
  et al. (2011). `Biomedical.NiedererBenchmark` states its set-up (Table 3) and proves the
  monodomain conductivities `527/3950` and `114/6475` S/m and the `√458 ≈ 21.4` mm line from P1
  to P8. The checker compares a code's set-up with Table 3, naming the classic slips
  (intracellular conductivities, χ or C_m per cm), and checks the grid convergence index of the
  activation time at P8 against the claimed uncertainty. Python
  `niederer_benchmark_certificate`, `NIEDERER_2011_SETUP`; example `niederer_benchmark.py`.
