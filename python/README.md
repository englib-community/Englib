# englib-cert

Python producers for [Englib](https://englib-community.github.io/Englib/)
certificates: exact rational JSON that the Lean checker verifies. Standard
library only.

The package also holds `englib`, which checks numpy and scipy results in one
line (it needs numpy and scipy: `pip install "./python[numpy]"`):

```python
import numpy as np, englib
u = np.linalg.solve(K, f)
englib.solve(K, f, u, limit=0.018)     # proved, or raises englib.NotProven
```

See [daily usage](https://github.com/englib-community/Englib/blob/main/docs/daily-usage.md).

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
- uses: englib-community/Englib@v0.5.0
  with:
    certificates: certificates/*.json
```

The producers are untrusted: only the Lean checker decides. A verified
certificate is a statement about the stated mathematical model, not about the
safety of a real structure or system; read the
[disclaimer](https://englib-community.github.io/Englib/disclaimer.html).
