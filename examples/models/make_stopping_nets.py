#!/usr/bin/env python3
"""Write ``stopping.onnx`` and ``stopping_coarse.onnx``, two networks that estimate the stopping
distance of a vehicle, for ``examples/python/onnx_vnnlib_property.py``. All data are invented.

The inputs, both from 0 to 1, are the speed (up to 40 m/s) and the wetness of the road; the output is
the distance in hundreds of metres: one second of reaction, then braking with a friction from 0.8 (dry)
to 0.4 (wet). The first network, 2-8-8-1 with ReLU, is trained here; the second has its weights
rounded to multiples of 1/64. Needs numpy and the ``onnx`` package:

    python3 make_stopping_nets.py
"""

from pathlib import Path

import numpy as np
import onnx
from onnx import TensorProto, helper, numpy_helper

HERE = Path(__file__).resolve().parent
rng = np.random.default_rng(3)
X = rng.random((4000, 2))
V = 40 * X[:, 0]
D = (V + V ** 2 / (2 * 9.81 * (0.8 - 0.4 * X[:, 1]))) / 100
W = [rng.normal(size=(2, 8)) / 2, rng.normal(size=(8, 8)) / 3, rng.normal(size=(8, 1)) / 3]
B = [np.full(8, 0.1), np.full(8, 0.1), np.zeros(1)]
par = W + B
m1, m2 = [np.zeros_like(p) for p in par], [np.zeros_like(p) for p in par]
for t in range(1, 6001):
    k = rng.integers(0, len(X), 256)
    x, d = X[k], D[k]
    z1 = x @ par[0] + par[3]
    h1 = np.maximum(z1, 0)
    z2 = h1 @ par[1] + par[4]
    h2 = np.maximum(z2, 0)
    e = (h2 @ par[2] + par[5])[:, 0] - d
    g3 = 2 * e[:, None] / len(k)
    g2 = (g3 @ par[2].T) * (z2 > 0)
    g1 = (g2 @ par[1].T) * (z1 > 0)
    grads = [x.T @ g1, h1.T @ g2, h2.T @ g3, g1.sum(0), g2.sum(0), g3.sum(0)]
    rate = 0.005 * 0.9995 ** t
    for i, g in enumerate(grads):
        m1[i] = 0.9 * m1[i] + 0.1 * g
        m2[i] = 0.999 * m2[i] + 0.001 * g * g
        par[i] = par[i] - rate * (m1[i] / (1 - 0.9 ** t)) / (
            np.sqrt(m2[i] / (1 - 0.999 ** t)) + 1e-9)


def write(name, ws, bs):
    nodes, inits, last = [], [], "state"
    for i, (w, b) in enumerate(zip(ws, bs)):
        inits += [numpy_helper.from_array(w.astype(np.float32), f"W{i}"),
                  numpy_helper.from_array(b.astype(np.float32), f"b{i}")]
        out = "distance" if i == 2 else f"z{i}"
        nodes.append(helper.make_node("Gemm", [last, f"W{i}", f"b{i}"], [out]))
        if i < 2:
            nodes.append(helper.make_node("Relu", [out], [f"h{i}"]))
            last = f"h{i}"
    graph = helper.make_graph(
        nodes, name, [helper.make_tensor_value_info("state", TensorProto.FLOAT, [1, 2])],
        [helper.make_tensor_value_info("distance", TensorProto.FLOAT, [1, 1])], inits)
    model = helper.make_model(graph, opset_imports=[helper.make_opsetid("", 13)], ir_version=8)
    onnx.checker.check_model(model)
    (HERE / f"{name}.onnx").write_bytes(model.SerializeToString())


write("stopping", par[:3], par[3:])
write("stopping_coarse", [np.round(64 * w) / 64 for w in par[:3]],
      [np.round(64 * b) / 64 for b in par[3:]])
h = np.maximum(np.maximum(X @ par[0] + par[3], 0) @ par[1] + par[4], 0)
print("largest error on the training points:", np.abs((h @ par[2] + par[5])[:, 0] - D).max())
