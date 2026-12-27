# Networks in ONNX files: a VNN-LIB query

| `kind` | Claim |
|---|---|
| `"onnx-vnnlib-proof"` | no input of the networks in some ONNX files, with the values they give, meets all the assertions of a VNN-LIB file (the query is `unsat`) |

The certificate names the files that a verification tool takes, with their SHA-256, and holds a proof.
**The checker reads both files itself**: between them and the verdict there is no tool to believe, neither
the verifier nor a converter.

```json
{ "kind": "onnx-vnnlib-proof",
  "networks": [ { "onnx": { "file": "net.onnx", "sha256": "…" } } ],
  "property": { "file": "prop.vnnlib", "sha256": "…" },
  "proofs": [ [ {"ranges": true}, {"split": [2, 17]}, {"backward": [{}]}, {"backward": [{}]} ], … ] }
```

- `networks`: with several networks, each has the `name` of its declaration in the property.
- `property`: a reference to the file, or its text.
- The files are found beside the certificate ([Arrays in files](../certificate-format.md#arrays-in-files)).
  Each reference needs only `file` and `sha256`.
- `proofs` gives, for each disjunct of the assertions, a tree as in [`net-graph-proof`](net-graph-proof.md)
  with `anyOf`. The claims are the atoms of the disjunct that do not bound one input alone, negated, in
  order. The empty list is enough when the box of the disjunct is empty.

**What it proves.** `Cert.VerifiedOnnxVnnlib.unsat`: for every vector of real inputs, some assertion is false of
it and of the values that the networks give. The parts of that statement can be read one by one:

- the meaning of each operator, `Onnx.Op.evalR` in `Englib/Core/NeuralNet/Onnx.lean`, written as the
  [ONNX specification](https://onnx.ai/onnx/operators/) writes it;
- the meaning of an assertion, `GraphVnnlib.HoldsR`;
- the reader of the ONNX file, `OnnxFile.read`, and of the query, `Cert.readQuery`: definitions, tested against
  other tools and not proved, since ONNX has no formal definition to compare with. `OnnxFile.floats_spec`
  proves that the weights have the exact values of their bytes, by IEEE 754.

Between them everything is proved: the network graph used by the check has the values of the ONNX operators
(`Onnx.run_eq`), also with several networks side by side (`Onnx.graphOf_eval`), and the box and the claims of
each disjunct follow from the assertions.

## The ONNX files

Versions 7 to 28 of the standard operator set. Anything not in this table is refused with the name of the
operator and of the attribute.

| Operator | Supported | Refused |
|---|---|---|
| `Gemm` | `alpha`, `beta`, `transA`, `transB`; `C` broadcast | `B` or `C` that depends on the input |
| `MatMul` | a constant matrix or vector on the right; a constant matrix on the left of one column | two tensors that depend on the input |
| `Add`, `Sub`, `Mul`, `Div` | a constant, with broadcasting; the sum and the difference of two tensors, with broadcasting | products and quotients of two tensors; a constant divided by a tensor |
| `Conv` | two dimensions, strides, dilations, groups, any `pads`, `auto_pad` | other numbers of dimensions; a kernel that is not constant; `SAME_UPPER` or `SAME_LOWER` with a dilation, which runtimes compute differently |
| `BatchNormalization` | inference | training |
| `Relu`, `LeakyRelu`, `Sigmoid`, `Tanh`, `Neg` | all | |
| `Softmax` | over all the entries | along one dimension of several |
| `MaxPool`, `AveragePool` | two dimensions, strides, dilations, `pads`, `auto_pad` | the same dilation; `ceil_mode` when it changes the result; an average over padding with `count_include_pad = 0`; the output `Indices` |
| `GlobalMaxPool`, `GlobalAveragePool` | all | |
| `Reshape`, `Flatten`, `Squeeze`, `Unsqueeze`, `Transpose`, `Slice`, `Concat` | constant shapes and indices | negative steps |
| `Constant`, `Identity`, `Dropout` (inference) | tensors, numbers and lists | sparse and text values; training |

- Weights are `FLOAT`, `DOUBLE`, `FLOAT16` or `BFLOAT16`, in the file itself (external data is refused), each with
  its exact value. Infinities and NaNs are refused.
- One image at a time for convolutions and poolings: the first dimension is 1. A first dimension without a value in
  the file (the batch) is taken as 1, unless the property gives the shape.
- The factor `1 / √(var + epsilon)` of a batch normalisation is no fraction in general. It is taken within `2^(−64)`
  below its value (`OnnxFile.invSqrt_close`), and the report says so.

## The queries

**Version 1**: the form on the page [VNN-LIB properties](../vnnlib.md), for one input and one output.

**Version 2.0** ([arXiv:2605.07451](https://arxiv.org/abs/2605.07451)) declares its networks:

```smt2
(vnnlib-version <2.0>)
(declare-network f (declare-input X real [1,2]) (declare-output Y real [1,1]))
(declare-network g (equal-to f) (declare-input U real [1,2]) (declare-output V real [1,1]))
(assert (and (>= X[0,0] 0.0) (<= X[0,0] 1.0)))
(assert (== U[0,1] X[0,1]))
…
(assert (< V[0,0] Y[0,0]))
```

| Read | Refused, with the line |
|---|---|
| several networks, several inputs and outputs, inner tensors (`declare-hidden`) | products of variables |
| `equal-to`: the same file; `isomorphic-to`: the same operations and shapes | networks that are isomorphic only after a reordering |
| the comparisons `<`, `<=`, `>`, `>=`, `==`, `!=`, with `and` and `or` | a comparison with more than two terms |
| the element types `real`, `float16`, `float32`, `float64`, `bfloat16`, one in the whole query | integer types; two types in one query |

**The element type matters.** With `real`, the standard gives the query the meaning that is proved here. With a
floating-point type it speaks of the network as a runtime computes it, with rounding. The proof is still over the
real numbers, and the verdict is then `unsat-over-reals`, not `unsat`.

**Two networks that are nearly the same**, such as a network and its compressed copy, or one before and after a
change. Bounds of each alone lose what the two have in common. With `"twins": [[s, t, n]]` the certificate says
that the nodes `t + i` are nearly the nodes `s + i`, for `i < n` (node `k + 1` is the output of operation `k` of
the graph, as in a `split`). The checker then bounds the difference of each node from its twin as well, from the
difference of the nodes before it (affine maps, sums and ReLUs), and takes the node to be its twin plus the
difference: in `Y_g − Y_f` the twin cancels. `twins` is a hint: any pairs give a true answer.

**Two networks that read the same input.** When an assertion says that two inputs are equal, the checker reads one
of them in place of the other, so that the bounds of the two networks depend on the same number. (The other is
then read by nothing, and stands as 0 in the reduced problem; the theorem is about the original one.) An assertion that
compares two inputs also gives bounds: `X ≤ U` and `U ≤ 1` give `X ≤ 1`. In the end each input needs a bound on each
side, in each disjunct.

## What it does not prove

- Rounding: the networks mean their values over the real numbers. A property that holds by less than the rounding
  of a runtime may fail there.
- That the assertions describe the counterexamples, as in the competition's benchmarks, and not the outputs that
  are wanted ([which way a file is written](../vnnlib.md#the-format-that-is-read)).
- That the files are those of the deployed networks: compare their SHA-256.

A refusal does not say that the query has a solution.

## On instances of the competition

The producer, on instances of the [2026 benchmarks](https://github.com/VNN-COMP/vnncomp2026_benchmarks) that fit in
size. Limits for each instance: 120 s of CPU time on one thread, reading included, and 20 000 leaves for each
disjunct (the default is 4096). "Every 4 of 60" means the rows 1, 5, 9, … of the 60 of `instances.csv`, version 1.0
of the benchmark where there is one.

| Benchmark | Rows taken | Instances | Proved | A solution found | No answer |
|---|---|---|---|---|---|
| `acasxu_2023` (a) | all | 186 | 137 | 45 | 4 |
| `monotonic_acasxu_2026` (one network twice) | all | 50 | 0 | 50 | 0 |
| `isomorphic_acasxu_2026` (two networks) (a) | all | 50 | 14 | 0 | 36 |
| `collins_rul_cnn_2022` (convolutions) | every 2 of 62 | 31 | 24 | 7 | 0 |
| `sat_relu` | every 2 of 100 | 50 | 0 | 40 | 10 |
| `tllverifybench_2023` | every 2 of 32 | 16 | 4 | 4 | 8 |
| `linearizenn_2024` | every 4 of 60 | 15 | 13 | 1 | 1 |
| `cersyve` | all | 12 | 1 | 6 | 5 |
| `safenlp_2024` | every 110 of 1080 | 10 | 2 | 6 | 2 |
| `dist_shift_2023` | every 14 of 72 | 6 | 6 | 0 | 0 |
| `test` | all | 5 | 4 | 1 | 0 |
| **Total** | | **431** | **205** | **160** | **66** |

All rows come from the search described below. Those marked (a) were measured a little before the others, on a busier
computer, without two small later changes: the middle of the box is tried first, and small matrices are kept
dense. The CPU time of a search depends on the load of the computer, so an instance near the limit may change side.

The checker accepted every proof, and each solution was computed exactly. These answers were not compared with those
of the tools of the competition. An ACAS Xu proof has 11 leaves in the middle case and takes the checker 0.35 s of
CPU time; the longest has 4018 leaves and takes 157 s. The proofs of `isomorphic_acasxu_2026` use `twins`, with some
thousand leaves over ten disjuncts: 100 s of CPU time in the middle case, 640 s in the longest. The largest networks
here (`dist_shift_2023`, 340 000 weights) take 4.9 s in the middle case. Not supported:
`adaptive_cruise_control_non_linear_2026` (products of variables in the query) and `lsnc_relu` (products of
tensors).

**Producer.** `onnx_vnnlib_proof_certificate(network, property)` in `python/englib_cert/onnx_vnnlib.py` (it needs
numpy; scipy keeps large sparse layers small) searches for a proof. It raises `OnnxVnnlibCounterexample` when it
finds a solution of the query, computed exactly. With at most 8 free inputs it halves the box of the inputs: it
tries each input, and keeps the one whose two halves lack the least. Near a proof it also looks for better slopes,
and splits on the signs of a few neurons. With more free inputs it splits on neurons only. Two networks with the
same operations are taken as `twins` when that gives a better first bound. `hints` starts from the splits and
slopes of another verifier, one tree for each disjunct, in the form of
[`net-graph-proof`](net-graph-proof.md). Example: `examples/python/onnx_vnnlib_property.py`. Schema:
[`schemas/onnx-vnnlib-proof.schema.json`](../../schemas/onnx-vnnlib-proof.schema.json); authoritative definitions:
`Englib/Core/NeuralNet/Onnx/Defs.lean`, `Englib/Core/NeuralNet/OnnxFile/Defs.lean`,
`Englib/Core/NeuralNet/GraphVnnlib/Defs.lean`, `Englib/Cert/Core/NeuralNetOnnxVnnlib.lean`.
