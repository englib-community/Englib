- `Englib.Core.Parallel`: `Par.sum` and `Par.all` run a sum or a check in chunks on several
  cores (Lean tasks), proved equal to the plain ones (`Par.sum_eq`, `Par.sum_range`,
  `Par.all_eq`). `tri-error` uses them for the checks on every triangle and for the error bound
  (`Mesh.okPar`, `Mesh.eta2Par`), and no longer runs the checks on every triangle twice (the
  messages are worked out only when one fails): a mesh of 2,560 triangles checks in 7 s instead
  of 15 s on four cores.
- Faster refusals, with the same messages: `queue` finds the number of places that would be
  enough with a recurrence instead of a new sum of powers for each try (a busy line: 3.9 s to
  start-up time), and `robust` looks for a fix on every input at once (about 40 % faster on four
  cores).
- `trajectory` starts each step's search for the number of cuts from that of the step before,
  instead of from none (a stiff system: 50 s to 36 s; some bounds come out tighter).
