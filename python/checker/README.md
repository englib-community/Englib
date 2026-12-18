# englib-check

The [Englib](https://englib-community.github.io/Englib/) certificate checker, compiled to a native
program for your platform: it checks certificates written by any program (exact fractions in
JSON) against theorems proved in Lean, and needs no Lean, Mathlib or container to run. The program
is a few megabytes and starts in milliseconds.

```bash
pip install englib-check                # or: pip install "englib-cert[check]"
englib-check --json my_certificate.json  # exit status 0 verified, 1 rejected, 2 usage error
```

From Python, `englib_cert.check(...)` uses it as soon as it is installed:

```python
from fractions import Fraction as F
from englib_cert import cash_flow_certificate, check

print(check([cash_flow_certificate([-12000] + [900] * 20, discount_rate=F(1, 25))])[0])
```

`englib_check.path()` gives the path of the program, to call it from elsewhere.
