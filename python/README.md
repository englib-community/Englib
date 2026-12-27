# englib-cert

Check engineering calculations from Python, with rules that are proved in Lean. You need no Lean. This package is part of
[Englib](https://englib-community.github.io/Englib/).

```bash
pip install "englib-cert[numpy,check]"
```

It holds two Python packages.

**`englib`** checks the results of numpy and scipy, and design formulas, in one line. It needs numpy and scipy (`[numpy]`):

```python
import numpy as np, englib

u = np.linalg.solve(K, f)
englib.solve(K, f, u, limit=0.018)     # proved, or raises englib.NotProven
```

From release 0.9.5, a claim can stand beside a function. It is proved once, for every input in the ranges, and then
guards each call:

```python
@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2), ensures=lambda s: s <= 235e6)
def stress(w, L):
    return w * L**2 / 8 / 557e-6
```

[Daily usage](https://englib-community.github.io/Englib/daily-usage.html) shows the usual problems, with their answers.

**`englib_cert`** writes certificates: files with a claim, and the numbers that show why it is true, for
[every kind of problem](https://englib-community.github.io/Englib/certificate-kinds.html) that Englib knows. It needs only the
standard library.

```bash
pip install englib-cert            # producers only (standard library)
pip install "englib-cert[check]"   # also the compiled checker: check() needs nothing else
```

```python
from fractions import Fraction as F
from englib_cert import cash_flow_certificate, check

cert = cash_flow_certificate([-12000] + [900] * 20, discount_rate=F(1, 25))
# With englib-cert[check], the compiled checker is used:
print(check([cert])[0])
# Or the checker's container image: only docker (or podman) is needed
print(check([cert], image="ghcr.io/englib-community/englib-check:latest")[0])
# Or a built Englib checkout: export ENGLIB_HOME=/path/to/Englib, then check([cert])
```

`check(certs, report=True)` also returns, in each result's `raw`, the SHA-256 of the
certificate file, the Englib version and commit, and the Lean function and type that the
verdict rests on, so that a signed record can name exactly what was checked and by what.

Certificates can also be checked in GitHub Actions without a local Lean
installation:

```yaml
- uses: englib-community/Englib@v0.9.4
  with:
    certificates: certificates/*.json
```

Nobody has to trust the functions that write certificates: only the checker decides. A verified
certificate is a statement about the stated mathematical model, not about the
safety of a real structure or system; read the
[disclaimer](https://englib-community.github.io/Englib/disclaimer.html).
