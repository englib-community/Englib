# State machines: deterministic, free of deadlock, every state reachable

| `kind` | Claim |
|---|---|
| `"state-machine"` | a state machine with integer variables is deterministic, has no deadlock, and reaches every state |

The logic of a controller or a protocol is often a state machine whose transitions depend on
variables: a level, a counter, a mode. Three mistakes are common and hard to see by testing,
because they show only for some values: two transitions of a state and an event both enabled
(the behaviour depends on the order they are tried), a state where some values enable no
transition (the machine is stuck), and a state that no run reaches (dead code, or a missing
path). The certificate covers every value of the variables.

The certificate gives the `states` (and the `final` ones, which may have no way out), the
`initial` state, the `events`, the `variables` (each with `low` and `high`, or the `values` of an
enumeration, and an `initial` value) and the `transitions`: `from`, `event`, `to`, a `guard` (each
condition keeps a variable between `low` and `high`; a variable not mentioned may take any value
of its range) and an `effect` (assignments `variable := const + Σ coefficient · variable`, all on
the values before the transition). A guard with a disjunction is written as several transitions.
Then the `claims`, and their evidence:

* `deterministic`: nothing more. The checker sorts the transitions by state and event and
  compares the guards within each group: two guards whose intervals are disjoint on some variable
  cannot hold together.
* `no-deadlock`: for each state that is not final, a `tree` that splits the values, variable by
  variable (`{"split": "level", "at": 89, "le": …, "gt": …}`), until each piece lies inside the
  guard of one transition leaving the state (`{"leaf": 4}`, the number of the transition in the
  order given). One test per node of the tree.
* `reachable`: `runs`, a list of steps, each with its `state` and `values`: the start (no
  `parent`), or one `transition` from an earlier step (`parent`). The checker replays each step:
  the transition leaves the parent's state, is enabled by its values, leads to this state and
  gives these values, all within their ranges. Each state must appear in some step.

The work is linear in the size of the certificate, apart from comparing the guards of one
state and event pairwise. A machine of 20 000 states and 160 000 transitions with all three
claims (22 MB of JSON) checks in under 3 seconds on a laptop, most of it reading the JSON.

Proved:

* `deterministic` (`Englib.StateMachine.Machine.deterministic_sound`,
  `Englib.Cert.VerifiedStateMachine.deterministic`): **no values within the ranges enable two
  transitions that leave one state on one event**.
* `no-deadlock` (`Englib.StateMachine.Machine.no_deadlock`,
  `Englib.Cert.VerifiedStateMachine.no_deadlock`): **in every state that is not final, all values
  within the ranges enable some transition leaving it**.
* `reachable` (`Englib.StateMachine.Machine.all_reachable`,
  `Englib.Cert.VerifiedStateMachine.reachable`): **every state is reached by a run from the
  initial state and values**, each transition enabled when taken and the values within their
  ranges throughout (`Englib.StateMachine.Machine.Reachable`).

When a claim fails, the message says where: `not deterministic: transitions 4: filling --tick-->
filling and 5: filling --tick--> full can both be enabled, for example with level = 89, mode =
auto`, or for a deadlock the piece of values that the guard of a leaf misses.

What it does not say:

* The machine is the one given: that it describes the model or the code is not checked.
* No deadlock is shown for all values within range, reachable or not: a stronger claim than
  needed, which may refuse a machine that never reaches the values in question.
* That the assignments keep the values within range is checked only along the runs given.
* Timing, and properties of whole runs (that a state is reached again, that a request is always
  answered), are not claimed.

The Python producer `state_machine_certificate` checks determinism, builds the trees, and finds
runs by a breadth-first search over states and values; a false claim raises `NotDeterministic`,
`Deadlock` (with values that enable nothing) or `Unreachable`. Example:
`examples/python/state_machine_tank.py`.

**Inputs refused**: a transition that assigns one variable twice.

Schema: [`schemas/state-machine.schema.json`](../../schemas/state-machine.schema.json);
authoritative definitions: `Englib/Core/StateMachine/Defs.lean`, `Englib/Core/StateMachine.lean`,
`Englib/Cert/Core/StateMachine.lean`.
