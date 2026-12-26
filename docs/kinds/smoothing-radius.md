# A classifier of any size keeps its answer within a radius, at a confidence

| `kind` | Claim |
|---|---|
| `"smoothing-radius"` | at a confidence `1 − risk`, the most frequent answer of a classifier to noisy copies of an input stays the same for every input within a radius |

A proof of a network looks at its weights, and does not reach networks of industrial size. This kind only looks at
answers: the classifier is asked many times about an input `x` with Gaussian noise added, `x + σ z`. The *smoothed*
classifier gives the most frequent answer. If one class comes often enough, no input close to `x` can have another
most frequent answer (randomized smoothing, [arXiv:1902.02918](https://arxiv.org/abs/1902.02918)).

```json
{ "kind": "smoothing-radius", "samples": 10000, "hits": 9700, "sigma": 0.5, "radius": 0.9,
  "bound": 0.03565, "risk": 0.001 }
```

| Field | Type | Meaning |
|---|---|---|
| `samples`, `hits` | integers | noisy copies of the input that were classified, and how many got the class |
| `sigma` | rational above 0 | the standard deviation of the noise on each coordinate |
| `radius` | rational above 0 | the claimed radius, in Euclidean distance |
| `bound` | rational below 1/2 | a bound of the probability of another answer to a noisy copy |
| `risk` | rational between 0 and 1 | the confidence is `1 − risk` |
| `cells` | integer (default 200) | the cells of the computation of `Φ`, the normal distribution function |

**What the checker computes.**

1. The samples show the `bound`: if another answer came with probability `bound`, at most `samples − hits` other
   answers would have a probability at most `risk`. This is the exact test of
   [`error-rate-bound`](error-rate-bound.md); above 2000 samples, with an upper bound in integers.
2. The `bound` gives the `radius`: `Φ(radius / sigma) ≤ 1 − bound`, with a fraction above `Φ`.

**What it proves**, for every classifier `f` (measurable for the class) in any finite dimension:

- `Cert.VerifiedSmoothing.needs`: **if the class comes with probability at least `1 − bound` at `x`, it comes with a
  probability above 1/2 at every input closer than `radius`**, so it is the most frequent answer there;
- `Cert.VerifiedSmoothing.rejects`: if some input within the radius lost the class, so many hits had a probability at
  most `risk`. So, at confidence `1 − risk`, there is no such input.

The first rests on `Smoothing.stdGaussian_shift_ge` (`Englib/Core/Statistics/Smoothing.lean`): when a Gaussian is
shifted, a half-space loses the most probability among the sets that have as much of it.

**What it does not prove**:

- that the samples are independent and Gaussian: a pseudorandom generator is trusted to look so;
- that the class was chosen without looking at the counted samples. Choose it from other samples;
- anything about the classifier without noise: the claim is about the smoothed one, and that one is to be deployed;
- that several certificates hold together: each has its own risk;
- anything about changes that are small in another sense (a rotation, another light).

**Producer.** `smoothing_radius_certificate` in `python/englib_cert/smoothing.py` finds the least bound and the largest
radius from the counts. `smoothing_counts` asks a classifier, given as a function (it needs numpy). Example:
`examples/python/smoothed_classifier.py`. Schema:
[`schemas/smoothing-radius.schema.json`](../../schemas/smoothing-radius.schema.json); authoritative definitions:
`Englib/Core/Statistics/Smoothing/Defs.lean`, `Englib/Cert/Core/Statistics/Smoothing.lean`.
