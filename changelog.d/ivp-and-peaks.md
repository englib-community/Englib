- `englib.ivp` proves motions that swing, such as a pendulum: it chooses by itself new coordinates, cubic steps, and
  how many points of the path to use.
- `englib.within` and `englib.proved` find inputs that break a limit at a narrow peak, such as a resonance, and then
  say `Disproved` with these inputs in place of "not proved".
