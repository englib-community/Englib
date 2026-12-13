- Tests: the 3,292-line `Tests/Smoke.lean` is split into one file per topic (`Tests/LQR.lean`,
  `Tests/SlidingMode.lean`, …; sections that use each other's definitions stay together), so
  separate teams add tests without editing one shared file, and each file builds in parallel.
