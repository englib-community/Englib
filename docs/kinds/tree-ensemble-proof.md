# Decision trees, random forests and boosted ensembles: claims for every input of a box

| `kind` | Claim |
|---|---|
| `"tree-ensemble-proof"` | for every input in a box, the outputs of an ensemble of decision trees meet linear claims, one output stays above another, or raising one input never lowers (or raises) an output |

Most models of tabular data in industry are sums of decision trees: random forests and gradient boosting
(XGBoost, LightGBM). Tests show what such a model does on some inputs. This certificate shows what it does on
**all the inputs of a box**, however many trees it has. The program that searched for the proof is not trusted.

```json
{ "kind": "tree-ensemble-proof",
  "comparison": "<",
  "cuts": [ [0.5, 1.5], [20] ],
  "base": [0.5],
  "trees": [ { "nodes": [[0, 1], [1, 0, 1], -0.25, 0.5, 1] },
             { "nodes": [[0, 0], 0, 0.75] } ],
  "inputLow": [0, null], "inputHigh": [1, 30],
  "claims": [ { "objective": [1], "bound": 2, "proof": [[0, 0], 0, 0] } ],
  "trends": [ { "input": 0, "direction": "up", "eachTree": true } ] }
```

**The model**

- `cuts` lists the thresholds of each input, in increasing order. `comparison` says how an input is compared
  with a threshold: it goes left when it is `"<"` the threshold (the rule of XGBoost,
  `src/predictor/predict_fn.h`, version 3.5.0), or `"<="` (the rule of LightGBM, `include/LightGBM/tree.h`,
  version 4.7.0).
- A tree lists its `nodes` in preorder: a node, then its left subtree, then its right subtree. A test is
  `[input, cut]`, where `cut` is the number of the threshold in `cuts`; `[input, cut, 1]` sends a missing value
  left (it goes right otherwise). A leaf is its value. In the example, the first tree reads: if input 0 is below
  1.5, then −0.25 if input 1 is below 20 (or missing) and 0.5 if not; else 1.
- `output` names the output a tree adds to (0 by default): one per class for a classifier.
- Output `c` is `(base[c] + Σ leaves) / divisor`. The divisor is 1 by default; for the average of a
  random forest it is the number of trees.

**The box**: `inputLow` and `inputHigh`, with `null` for no bound. An input is a number unless it is listed in
`mayBeMissing` (a number of the box, or missing) or `alwaysMissing`.

**The claims**, all proved for every input of the box:

- `objective · output ≤ bound` (`<` with `"strict": true`). For a lower bound, negate both.
- `"above": [a, b]`: output `a` is greater than output `b`, by more than `margin` (0 by default). One such claim
  for each other class shows that class `a` always wins.

**The trends**: raising `input` never lowers (`"up"`) or never raises (`"down"`) `output`, or a weighted sum
`objective`, whatever the other inputs in the box, which stay as they are. The input that rises must be a number
before and after.

**The program as run**

- `format`: the program adds the base value and the leaves in this format (`binary32` for XGBoost, `binary64`
  for LightGBM), in any order, each addition rounded to nearest, then divides. Without it, the claims are about
  exact sums. The checker bounds the rounding error itself and takes it off the room of each claim.
  `"subnormals": "flush"` covers hardware that flushes subnormal numbers to zero.
- `inputFormat`: the program rounds each input to this format before it compares it (`binary32` for XGBoost). The
  ends of the box must be numbers of the format; then an input of the box, once rounded, is still in the box.
- `baseError`: how far each base value of the program may be from `base`. XGBoost computes it with a logarithm
  for some objectives; its accuracy is an assumption.
- `tolerance`, in a trend: the room for rounding. Two computed outputs may both be off, so with `format` a
  trend holds only up to this number, unless `eachTree` is given.

## The proof

**A claim.** In a box, each tree can reach only some of its leaves. The sum of the largest ones bounds the sum of
the trees. It is a loose bound, as no input need reach them all together. So the proof cuts the box: a split
`[input, cut]` has two sides, and on each the trees lose the branches that cannot be reached. `proof` lists this
tree of splits in preorder, with `0` for a leaf, where the bound is good enough. (`[input, cut, 1]` puts missing
values on the left.) Without `proof`, the whole box is one leaf. Any splits are sound: they can only fail to prove.

**A trend.** When an input rises past one threshold, only the trees that test this threshold change. The change
of each is again a tree, over the other inputs. So for each threshold inside the box the checker forms these
changes and bounds their sum, as above. The box is never split along the input that rises. `proofs` gives the
splits for the thresholds that need some.

With `"eachTree": true`, every tree must follow the trend by itself. That holds for models trained with monotone
constraints, and needs no proof in the certificate. The trend then also holds **as run with no tolerance**, for a
program that adds the trees in one fixed order: rounding never reverses the order of two numbers.

## What is proved

- `Cert.VerifiedTreeEnsemble.claims_hold`: every input of the box meets every claim, for every output that the
  program may give (any order of the sums).
- `Cert.VerifiedTreeEnsemble.above_holds`: output `a` exceeds output `b` by more than the margin.
- `Cert.VerifiedTreeEnsemble.trends_hold`, `trends_run`, `trends_monotone`: the trends, in exact arithmetic, as run
  within the tolerance, and as run without tolerance for `eachTree`.
- `Cert.VerifiedTreeEnsemble.rounded_mem`: inputs that are rounded first stay in the box.

## Producing one

The Python package reads the model files of the two libraries, without needing them:

```python
from englib_cert import (read_xgboost, tree_ensemble_bound, tree_ensemble_proof_certificate)

model = read_xgboost("model.json")          # booster.save_model("model.json"); or read_lightgbm
high, value, x = tree_ensemble_bound(model, low, high, gap=0.01)
cert = tree_ensemble_proof_certificate(
    model, low, high,
    claims=[{"output": 0, "bound": high}],  # or {"wins": 2}, for class 2
    trends=[{"input": 3, "direction": "up"}])
```

`tree_ensemble_bound` finds the largest output in a box and an input that reaches it, within a gap. When a claim
or a trend is false, `tree_ensemble_proof_certificate` raises `TreeCounterexample` with an input that breaks it.

Measured on invented data (XGBoost 3.5.0, depth 6; every input varies by ± a part of its range; CPU time on a
shared machine, rounded; the producer is pure Python):

| Model | Box | Gap | Cases | Certificate | Search | Check |
|---|---|---|---|---|---|---|
| 300 trees, 20 inputs | ± 10 % | 0 | 38 | 0.6 MB | 0.6 s | 0.1 s |
| 300 trees, 20 inputs | ± 25 % | 0.04 | 3464 | 0.6 MB | 3 s | 0.2 s |
| 300 trees, 20 inputs | the whole range | 1.8 | 20001 | 0.8 MB | 38 s | 2 s |
| 500 trees, 30 inputs | ± 15 % | 0.01 | 3081 | 1.0 MB | 1.3 s | 0.1 s |
| 500 trees, 30 inputs | ± 25 % | 0.66 | 20000 | 1.1 MB | 23 s | 1 s |
| 500 trees, 30 inputs | the whole range | 11.6 | 20001 | 1.1 MB | 121 s | 14 s |

The gap is the distance between the proved bound and a value that the model reaches (the target has a standard
deviation of 5.3). Nearly all of the file is the model. The check of a trend over the whole range, for a model
trained with a monotone constraint, took 0.1 s (300 trees) and 0.2 s (500 trees). The checker needed at most
57 MB of memory.

## Limits

- The outputs are the sums (the *margins* or *raw scores*), before the sigmoid, softmax or exponential of the
  objective. The sigmoid and the exponential are increasing: a claim on a probability is a claim on the sum, at
  another bound. For a softmax, use `above`.
- The splits needed grow fast with the size of the box: finding the largest output of an ensemble is an
  NP-complete problem (Kantchelian et al., arXiv:1509.07892). When no proof is found, take a smaller box or cut
  it in several certificates, accept a looser bound, or train a smaller model.
- Not covered: categorical splits (give the categories as 0/1 inputs), linear leaves, vector leaves, relations
  between inputs (such as `x₁ ≤ x₂`: the box contains more inputs than the plant will see, so what is proved
  is still true), and a bound that depends on the inputs.
- The trees are those given: whether they are those of the deployed model, and whether the model is accurate,
  is outside the proof.

Schema: [`schemas/tree-ensemble-proof.schema.json`](../../schemas/tree-ensemble-proof.schema.json);
authoritative definitions: `Englib/Core/TreeEnsemble/Defs.lean`, `Englib/Core/TreeEnsemble.lean`,
`Englib/Cert/Core/TreeEnsemble.lean`.
