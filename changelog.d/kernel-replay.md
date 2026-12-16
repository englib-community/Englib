- CI replays every declaration of Englib and of everything it imports (Mathlib included)
  through Lean's kernel, from scratch (`leanchecker --fresh Englib`, a job of its own of about
  10 minutes): the build files are no longer simply trusted when they are imported. Without
  `--fresh`, `leanchecker` crashes on modules that import Mathlib's tactics (`Mathlib.Tactic.Ring`
  itself, with Lean 4.36), which is why the first attempt failed.
