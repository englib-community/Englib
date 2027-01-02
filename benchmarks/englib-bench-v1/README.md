---
license: apache-2.0
language:
- en
tags:
- lean4
- theorem-proving
- engineering
---

# englib-bench-v1

21 proof tasks in Lean 4 about engineering models of [Englib](https://github.com/englib-community/Englib):
rounding, trusses, beams and frames, control, power flow, circuits, an orbit transfer and a graph.

`tasks.jsonl` has one task per line: `id`, `field`, `difficulty`, `prompt` (the question in words),
`statement` (a Lean file that ends with `sorry`) and `reference_imports`.

## Try it

```bash
lake exe cache get && lake build Englib
python3 benchmarks/verify.py my_proofs/        # one file ID.lean per task
```

A file passes when it is the statement with `sorry` replaced by a proof, and the theorem uses only
the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What it measures, and what not

* This is a first, small version. Many tasks are concrete instances that `decide +kernel` settles;
  they test reading the statement more than finding a proof.
* Several others follow from one theorem of Englib: finding it is the task.
* Each task has a reference proof, compiled with Lean 4.37.1; the proofs are not published.
  The statements are public, so a model trained later may have seen them.
* The word filter of `verify.py` is not a sandbox: run untrusted proofs in a container.

The difficulty labels are the authors' judgement, not a measurement.
