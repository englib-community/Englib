- New kind `state-machine`: a state machine whose transitions have interval guards and affine
  assignments on integer variables (or enumerations) is deterministic, has no deadlock outside
  its final states, and reaches every state, for every value of the variables
  (`Englib.Core.StateMachine`; theorems `Machine.deterministic_sound`, `Machine.no_deadlock`,
  `Machine.all_reachable`). Evidence: nothing for determinism (guards compared within each
  state and event), a tree of splits per state for no deadlock, and runs replayed by the checker
  for reachability. Python producer `state_machine_certificate`; example `state_machine_tank.py`.
