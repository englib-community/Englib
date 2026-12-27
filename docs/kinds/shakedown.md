# Shakedown certificates

| `kind` | Claim |
|---|---|
| `"shakedown"` | a ductile structure settles into an elastic answer under loads that vary again and again in a range, with a bound of its total plastic work; or it never stops yielding |

A ductile structure may yield a little the first times it is loaded, and then answer elastically for
ever: the first plastic strains leave internal forces that help it. It *shakes down*. If it does not,
every cycle adds plastic strain, always the same way (ratcheting, the structure gets longer or leans
more and more) or to and fro (alternating plasticity, which breaks a part after few cycles). This can
happen at loads that the structure carries once without any danger of collapse
([`plastic-collapse`](plastic-collapse.md), [`frame-collapse`](frame-collapse.md)).

Schema: [`schemas/shakedown.schema.json`](../../schemas/shakedown.schema.json); definitions:
`Englib/Core/Structure/Shakedown.lean`, `Englib/Core/Structure/Shakedown/Discrete.lean`,
`Englib/Cert/Core/Structure/Shakedown/Meaning.lean`.

## The model

The structure is made of `parts`: a bar with its force, a beam with its end moments, a point of a body
with its stresses. Each part has its coefficients in the equations of equilibrium, a flexibility
matrix, and linear limits on its internal forces. The loads vary in the polytope of the `corners`, in
any order and at any speed. A corner has nodal loads and strains imposed on the parts, so heating and
cooling are loads too. The elastic answer to each corner is part of the certificate, and the checker
verifies it exactly.

A *history* (`Shakedown.History`) is a life of the elastic, perfectly plastic structure in real time:
at every moment equilibrium, compatibility, the limits and the flow rule (maximum plastic work) hold.

## What it proves

| Verdict | Evidence | Claim |
|---|---|---|
| `shakes-down` | `residual`, `factor` | in every history whose loads stay in `required` times the range, however long, the total plastic work is at most the bound shown |
| `no-shakedown` (bad news) | `mechanism` with a bound below `required` | in every history that keeps coming back to each corner of `required` times the range, the plastic strain changes again after any time |

**Static side (Melan).** The certificate gives one constant field of self-balanced forces `ρ`. At every
corner, `factor` times the elastic answer plus `ρ` is within the limits. With `required < factor`, the
total plastic work of every history is at most

`factor / (factor − required) · (required / factor)² · ½ ρ · F ρ`

(`Cert.VerifiedShakedown.work_le`, from `Shakedown.History.work_le`). This is more than the usual
statement that shakedown "will occur": it is a number, the same after ten cycles or ten million. The
plastic strain itself is bounded too: a bar that yields at `± c` never has a plastic stretch above this
work divided by `c` (`Shakedown.History.abs_dot_plastic_le`).

**Kinematic side (Koiter).** Plastic strains at the corners, whose sum fits a displacement of the nodes,
give an upper bound of the factor. Beyond it the plastic flow never ends
(`Cert.VerifiedShakedown.keeps_yielding`). With both kinds of evidence, the checker shows a bracket of
the shakedown factor; the Python search usually finds both ends equal.

A bound of the plastic work means that the work done after a time tends to 0. It does not say after how
many cycles the structure is elastic.

## Two bars by hand

Two equal bars side by side carry 9 kN together and yield at 10 kN each. Bar a is heated and cooled
again and again: the thermal strain, if it were held back, would need 12 kN. The elastic answer is
(4.5, 4.5) cold and (−1.5, 10.5) hot. A constant field (r, −r) keeps both within the limits when
`4.5 k + r ≤ 10` (bar a, cold) and `10.5 k − r ≤ 10` (bar b, hot), so `k ≤ 20 / 15 = 4 / 3` with
`r = 4`. For the mechanism, bar a yields when cold and bar b when hot, by the same amount: the pair gets
longer in each cycle, and the plastic work 10 + 10 over the elastic work 4.5 + 10.5 gives 4 / 3 again.
At a factor of 1.5 the bars ratchet, with 13.5 kN on a pair that collapses at 20 kN.

## Fields

| Field | Meaning |
|---|---|
| `equations` | number of equations of equilibrium |
| `parts` | `name`, `equilibrium` (per internal force, a list of `equation` and `value`), `flexibility` (symmetric, positive definite), `limits` (`normal · forces ≤ limit`, `limit` above 0) |
| `corners` | `name`, `load`, `imposed` (optional), and the elastic `forces` and `displacement` |
| `required` | the load factor of the claim |
| `factor`, `residual` | the static evidence |
| `mechanism` | the kinematic evidence: `displacement` and, per corner, part and limit, `multipliers` |

## Not covered

- **The plastic flow rule is assumed**: perfect plasticity with maximum plastic work, as for steel in
  small strains. Hardening usually helps and is not used. Soil and friction
  ([`friction-contact`](friction-contact.md)) do not follow this rule: for them the theorem fails, as
  [Antoni and Nguyen, 2008](https://doi.org/10.1016/j.crme.2007.11.021) say for contacts that slip.
- Ductility must be enough for the plastic strains; fatigue under the elastic cycles that remain;
  buckling; large displacements; inertia; creep; strengths that fall with temperature (give the lowest
  one).
- The structure is discrete. A finite element model is covered as a model, not as the body it stands
  for. Loads between the nodes of a frame need a node there.
- The limits are linear. For a curved yield surface use planes inside it: `shakes-down` holds for every
  convex strength that contains them. For `no-shakedown` use planes around it.
- The theorem is about histories that satisfy the equations; it does not prove that one exists.

Statements of the two theorems: [Rad, 2018](https://doi.org/10.3311/PPci.11696) (free to read).

## Example

[`shakedown_bars.py`](../../examples/python/shakedown_bars.py) solves the two bars, and a load that goes
to and fro, by hand and by certificate;
[`shakedown_portal.py`](../../examples/python/shakedown_portal.py) compares collapse and shakedown of a
crane frame. `truss_parts` and `frame_parts` write the parts of a truss or a plane frame.

```python
from englib_cert import ShakedownCorner, check, shakedown_certificate, truss_parts

# three bars hold a node; the load pulls down, and a side load comes and goes
parts, eq = truss_parts([(0, 0), (-3, 4), (0, 5), (4, 3)],
                        [("left", 0, 1, 1000, 10), ("middle", 0, 2, 1000, 10),
                         ("right", 0, 3, 1000, 10)],
                        supports={1: (True, True), 2: (True, True), 3: (True, True)})
corners = [ShakedownCorner("still", [0, -12]), ShakedownCorner("side", [6, -12])]
print(check([shakedown_certificate(parts, corners)])[0].verdict)      # shakes-down
```
