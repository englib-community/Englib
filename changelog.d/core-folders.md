- Core grouped by method into folders (`Core/Formula/`, `Core/Equations/`, `Core/Linear/`,
  `Core/ODE/`, `Core/FiniteElement/`, `Core/Modes/`, `Core/Structure/`, …), and the checkers
  of `Cert/Core/` with them; modules renamed accordingly (for example `Core.ODECheck` is now
  `Core.ODE.Check`, `Core.Hypercircle` is `Core.FiniteElement.Bar`). Certificate kinds and JSON
  are unchanged.
