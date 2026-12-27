- **New kind `fatigue-history`**: the fatigue damage of an irregular load history. The checker counts the
  cycles by the four-point rainflow method, corrects their mean stress (Goodman) and adds the
  damages by Miner's rule with an S–N curve (power law or points), **for every stress per unit of load in a
  range**. Proved: every turning point is counted exactly once, and the damage grows with the
  load. Python: `fatigue_history_certificate`, `rainflow_cycles`, `fatigue_history_damage`.
