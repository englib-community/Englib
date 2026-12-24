#!/usr/bin/env python3
"""Write ``small_cnn.onnx``, the invented model of ``examples/python/onnx_import.py``.

Needs the ``onnx`` package (``pip install onnx numpy``); the reader in ``englib_cert`` does not.
A residual CNN of a 1 × 6 × 6 image: Conv 3 × 3 (2 channels, padding 1), BatchNormalization,
Relu, Conv 3 × 3 (padding 1), Add (the residual), Relu, MaxPool 2 × 2, Flatten, Gemm to three
class scores. Its weights are random, of a fixed seed, in float32.
"""

from pathlib import Path

import numpy as np
import onnx
from onnx import TensorProto, helper, numpy_helper

rng = np.random.default_rng(4)


def init(name, shape, scale):
    return numpy_helper.from_array((rng.standard_normal(shape) * scale).astype(np.float32), name)


inits = [
    init("w1", (2, 1, 3, 3), 0.5), init("b1", (2,), 0.1),
    init("bn_g", (2,), 0.2), init("bn_b", (2,), 0.1), init("bn_m", (2,), 0.1),
    numpy_helper.from_array(np.array([0.8, 1.3], dtype=np.float32), "bn_v"),
    init("w2", (2, 2, 3, 3), 0.3), init("b2", (2,), 0.1),
    init("w3", (3, 18), 0.4), init("b3", (3,), 0.1),
]
nodes = [
    helper.make_node("Conv", ["x", "w1", "b1"], ["c1"], kernel_shape=[3, 3], pads=[1, 1, 1, 1]),
    helper.make_node("BatchNormalization", ["c1", "bn_g", "bn_b", "bn_m", "bn_v"], ["n1"],
                     epsilon=1e-5),
    helper.make_node("Relu", ["n1"], ["r1"]),
    helper.make_node("Conv", ["r1", "w2", "b2"], ["c2"], kernel_shape=[3, 3], pads=[1, 1, 1, 1]),
    helper.make_node("Add", ["c2", "r1"], ["s"]),
    helper.make_node("Relu", ["s"], ["r2"]),
    helper.make_node("MaxPool", ["r2"], ["p"], kernel_shape=[2, 2], strides=[2, 2]),
    helper.make_node("Flatten", ["p"], ["f"]),
    helper.make_node("Gemm", ["f", "w3", "b3"], ["y"], transB=1),
]
graph = helper.make_graph(
    nodes, "small_cnn",
    [helper.make_tensor_value_info("x", TensorProto.FLOAT, ["N", 1, 6, 6])],
    [helper.make_tensor_value_info("y", TensorProto.FLOAT, ["N", 3])], inits)
model = helper.make_model(graph, opset_imports=[helper.make_opsetid("", 15)])
onnx.checker.check_model(model)
out = Path(__file__).with_name("small_cnn.onnx")
onnx.save(model, out)
print(f"wrote {out} ({out.stat().st_size} bytes)")
