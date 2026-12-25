# Neural networks: a property proved by case splits on neurons

| `kind` | Claim |
|---|---|
| `"relu-proof"` | every input in a box (cut by linear constraints, if given) gives an output `y` of a feed-forward ReLU network with `objective · y ≤ bound` (and each further claim; or at least one of several claims), proved by case splits, lemmas and Farkas multipliers |

Interval propagation ([`relu-bounds`](relu-bounds.md)) is sound but loose, and may never prove a
property that holds. Complete search-based verifiers split the cases of the neurons
(`max(0, z)` is `z` when `z ≥ 0`, active, and `0` when `z ≤ 0`, inactive) until a linear
argument works in each case. Such a search can write down its proof: a tree of case splits,
with evidence at each leaf: a Farkas vector, or the slopes of linear bounds. This kind checks a proof of
that shape. The verifier is not trusted.

The network is a list of affine layers `x ↦ W x + b`, with ReLU between them and none after the
last, as for `relu-bounds`. The variables are the inputs `x` of each layer (for layer 0, the
inputs of the network) and the outputs `z` of its affine map; `a = max(0, z)` is the input of
the next layer. Each variable lies in an interval: at the root, the input box and interval
propagation; below a node of the tree, narrowed by it:

- a **split** on a variable at a value (by default the `z` of a neuron at 0, its two phases)
  has two subtrees, one where the variable is at most the value and one where it is at least;
- a **lemma** proves a bound on a variable (`atMost` or `atLeast`) by Farkas multipliers, like a
  leaf, and its subtree uses it (a bound learned during the search). A bound
  proved once serves every leaf below it.

Narrowing the `z` of a neuron narrows its `a` too (an inactive neuron, `z ≤ 0`, gets `a = 0`);
the checker propagates nothing further by itself, which is what lemmas are for. A leaf or a
lemma lists multipliers `m` of facts that hold there, where `[l, u]` is the interval of `z`:

| `fact` | Fact | Multiplier |
|---|---|---|
| `[0, ℓ, j]` | output `j` of layer `ℓ`: `z = W x + b` | any sign |
| `[1, ℓ, j]` | `a ≥ z` | `m ≥ 0` |
| `[2, ℓ, j]` | the triangle `a ≤ u (z − l) / (u − l)`, for `l < 0 < u` | `m ≥ 0` |
| `[3, ℓ, j]` | `a = z`, for `l ≥ 0` (an active neuron) | any sign |
| `[4, 0, i]` | input constraint `i` of `inputConstraints`: `a_i · x ≤ b_i` | `m ≥ 0` |
| `[5, 0, i]` | claim `i` of `anyOf` is broken (below) | `m ≥ 0` |

For the form to prove, `t` (`bound − objective · y` at a leaf; `atMost − v` or `v − atLeast` for
a lemma on `v`), the checker forms `t − Σ m · fact`, a linear form in the variables, and bounds
it from below over their intervals (each coefficient takes the end of the interval that makes it
least). If that is at least 0, then `t ≥ 0`: Farkas' lemma for a linear program whose variables
are bounded. Theorem `Cert.VerifiedReluProof.holds`: **every
input in the box gives `objective · y ≤ bound`**. Any multipliers are sound, so a producer may
compute them in floating point; only their quality depends on it.

```json
{ "kind": "relu-proof",
  "layers": [ { "weights": [[...], ...], "bias": [...] }, ... ],
  "inputLow": [...], "inputHigh": [...],
  "objective": [1], "bound": 0.02,
  "nodes": [ {"lemma": [1, 3], "atMost": 0.7, "proof": [...]},
             {"split": [0, 5]},
             {"leaf": [{"fact": [0, 0, 0], "m": "3/7"}, ...]},
             {"split": [0, 0], "var": "x", "value": 0.5},
             {"leaf": [...]},
             {"leaf": [...]} ] }
```

`nodes` lists the tree in preorder: a split (`"split": [ℓ, j]`; `"var": "x"` for the input of
layer `ℓ` instead of `z`; `value`, default 0) is followed by the subtree of its case `≤ value`
(for `z` at 0, the inactive neuron), then that of its case `≥ value`; a lemma
(`"lemma": [ℓ, j]`, `atMost` or `atLeast`, `proof`) is followed by its subtree. A lower bound
`objective · y ≥ L` is the claim `(−objective) · y ≤ −L`.

**Backward bounds.** A leaf may leave the arithmetic to the checker. To bound a linear form of the
outputs from below, the checker goes back through the layers. At a neuron it replaces
`A · max(0, z)`, with `z` in `[l, u]`, by a line `d z + k` that lies below it:

- `k` is the least of `A · max(0, z) − d z` over `[l, u]`; the function is linear on each side of 0, so
  the least is at `l`, at `u` or at 0 (`NeuralNet.Farkas.reluConst_le`);
- **any slope `d` gives a true bound**. The triangle, the split of a neuron and a slope found by
  optimisation are all this one fact.

At the inputs it takes the ends of the box. Two nodes use this:

```json
"nodes": [ {"ranges": true},
           {"split": [1, 4]},
           {"backward": [{}]},
           {"backward": [{"neurons": [[3, 7], [1]], "slopes": [[0.25, -1.5], [0.5]]}]} ]
```

- `{"ranges": true}`, followed by its subtree, narrows the intervals of all the hidden neurons of unknown
  sign, layer by layer, by their own backward bounds. No evidence is needed;
- `{"backward": [...]}` is a leaf, with one entry per claim (one entry with `anyOf`). An empty entry
  uses the checker's slopes: `A` for an active neuron, 0 for an inactive one, the upper line of the
  triangle when `A < 0`, else `z` or 0, the nearer to the ReLU. `neurons` and `slopes` list, for each hidden
  layer, neurons that need another slope. `constraints` gives multipliers of the input constraints and
  `weights` those of the claims of `anyOf` (1 each by default), all at least 0.

The slopes are rounded to multiples of `2^(−40)` and the sums are done in integers, so the numbers stay
short whatever the depth. Such a proof is small: often the splits alone. The theorems are the same, for
trees that mix the two kinds of leaves.

**Polytopes and several claims.** The input set may be the box cut by linear constraints, given
as `"inputConstraints": [{"a": [...], "b": r}, ...]`, each `a · x ≤ b` (a diamond
`|x₁| + |x₂| ≤ 1`, a simplex, a region where some inputs are ordered). Leaves and lemmas then use
the fact `[4, 0, i]`, `b_i − a_i · x ≥ 0`. The box stays required: the checker bounds every
variable by an interval, and the constraints do not narrow those intervals by themselves (a
producer proves the narrower bounds as lemmas, with `"var": "x"` for an input). Several claims
on the output, all to hold (a conjunction, such as "output 0 exceeds each other output by a
margin"), are given as `"claims": [{"objective": [...], "bound": r}, ...]`, after `objective`
and `bound` if those are given. They share the tree: each leaf is then
`{"leaves": [[...], [...], ...]}`, one list of multipliers per claim, in order (`"leaf"` gives
those of the first claim only: the other claims must then hold over the intervals with no
multipliers). Theorem `Farkas.sound_all`: **if the check passes, every input of the box that
meets the constraints meets every claim**.

**At least one of several claims.** With `"anyOf": [...]` in place of `objective`, `bound` and
`claims`, the certificate proves that every input meets **at least one** claim of the list, which
one depending on the input ("output 0 or output 1 wins"; a forbidden set of outputs is never
reached). A claim is

```json
{ "objective": [1, -1], "inputs": [0, 2], "bound": 0.5, "strict": true }
```

that is `inputs · x + objective · y ≤ bound`, or `<` when `strict`; either of `objective` and
`inputs` may be left out. The proof is by contradiction. Every leaf and every lemma may suppose
that the input breaks all the claims, by the fact `[5, 0, i]`:
`inputs · x + objective · y − bound ≥ 0`. A `leaf` then lists multipliers for which `Σ m · fact`,
which cannot be negative, is

- below 0 over the intervals, or
- at most 0, with a positive multiplier on a broken claim that is not strict (it is broken only by
  *more* than its bound, so its fact is above 0).

A single multiplier on one broken claim shows that this claim holds in that case; several show
that they cannot all be broken together, without saying which one holds. Theorem
`Cert.VerifiedReluProof.holds_any`: **every input of the box that meets the constraints meets at
least one of the claims**. `Cert.VerifiedReluProof.unsafe_empty` states the same of a forbidden
set: no input gives a pair of input and output that breaks them all. This is how
VNN-LIB properties are proved ([`vnnlib-proof`](vnnlib-proof.md)). When
the multipliers are allowed but do not suffice, the refusal is `"not-proved"` (better multipliers or
more splits may prove the claim).

The Python producer `relu_proof_certificate` searches for the tree. By default (`search="auto"`) it uses
backward bounds when numpy is installed, with slopes improved by a few steps of ascent, and splits the
neuron whose triangle costs the most. When the claim holds by very little, linear programs may need fewer
leaves. A claim that holds with equality, and `input_constraints`, go to
the second way, `search="lp"`. That one, at each node, solves a
linear program over the facts (with HiGHS when SciPy is installed, else a simplex in pure
Python) and keeps its dual values as a leaf when the checker's exact computation accepts them;
otherwise it splits the neuron whose ReLU the solution violates most, or an input when no neuron
is left. With `lemmas="root"` or `"all"` it first tightens the interval of each neuron of
unknown sign by a linear program, at the root or at every node, and writes the bounds as lemmas.
On random networks with 2 to 4 hidden layers that gave fewer splits but more to check (with 4
hidden layers of 8: 240 leaves and 1.5 s without lemmas; 41 leaves, 3447 lemmas and 16 s with
lemmas at every node), since each leaf already uses every fact; so the default is
`lemmas="none"`. Lemmas pay where a bound is cheap to prove and serves many leaves, as with the
bounds that a verifier learns while it searches. When the claim is false the producer reports an
input that breaks it. With `input_constraints` and `claims` it writes the fields above; with
constraints it first proves, as lemmas, the bounds they give to the inputs and to the neurons of
the first layer, by the same linear programs. With `any_of` it looks at each node for the input
that breaks every claim by the most: if there is none, the dual values of that program are the
leaf.

**What it does not prove**: the network in exact arithmetic is checked, while inference in
floating point rounds at every operation (leave a margin; a proved margin is on the roadmap);
the weights are those given; whether the network is an accurate model of anything is a
validation question.

Schema: [`schemas/relu-proof.schema.json`](../../schemas/relu-proof.schema.json);
authoritative definitions: `Englib/Core/NeuralNet/Farkas/Defs.lean`,
`Englib/Core/NeuralNet/Farkas.lean`, `Englib/Cert/Core/NeuralNetProof.lean`.

Slides on machine learning in Englib: [text version](https://englib-community.github.io/Englib/slides/ml-validation.html)
and [PDF](https://englib-community.github.io/Englib/slides/ml-validation.pdf).
