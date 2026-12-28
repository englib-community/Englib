- **A smaller checker that starts faster**: 23.2 MB for 484 kinds, 14 MB of memory and not 28 for a small
  certificate, 3.3 ms of CPU time per start and not 5.7 (the release archives and wheels for Linux; the
  part of a start that is Lean's own is 1.9 ms). The readers of arrays and fields are compiled once for
  all kinds, catalogs are computed on first use, and the code that runs at start lies side by side
  (`scripts/startup.ld`).
- **Control, `linear-system`, `potential-network` and `frequency-bands` certificates of larger models**:
  the products of matrices that the check stores are now really computed once. A discrete Lyapunov
  certificate with 16 states takes 0.06 s, not 32 s.
