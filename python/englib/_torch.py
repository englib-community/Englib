"""PyTorch models as the operations that Englib reads. Imported only for a PyTorch model."""

from __future__ import annotations

import math

_FORMATS = {"torch.float16": "binary16", "torch.bfloat16": "bfloat16", "torch.float32": "binary32",
            "torch.float64": "binary64"}


def nodes_of(model) -> tuple:
    """The operations, the number of inputs, the number format and a function that gives what must
    not change, for a ``Sequential`` (which may hold others)."""
    from torch import nn

    chain = []

    def walk(m):
        if m._forward_hooks or m._forward_pre_hooks:
            raise ValueError(f"the layer {m} has hooks, which Englib does not read")
        if isinstance(m, nn.Sequential) and type(m).forward is nn.Sequential.forward:
            for c in m:
                walk(c)
        else:
            chain.append(m)
    walk(model)
    formats = {str(t.dtype) for t in model.parameters()}
    if len(formats) != 1 or not formats <= set(_FORMATS):
        raise ValueError(f"the weights need one number format, not {sorted(formats) or 'none'}")
    nodes: list[dict] = []
    shape = None                        # (channels, height, width) once a convolution is met
    size = first = None

    def need_image(m):
        if shape is None:
            raise ValueError(f"{m}: the size of its image is not known from the model. Export the "
                             "model to ONNX and give the file to englib.network")

    for m in chain:
        name, plain = type(m).__name__, type(m).__module__.startswith("torch.nn.")
        if not plain:
            name = "other"
        if name in ("Dropout", "BatchNorm1d", "BatchNorm2d") and m.training:
            raise ValueError("the model is in training mode: call model.eval() first")
        if name in ("Identity", "Dropout"):
            continue
        if name == "Flatten" and m.start_dim == 1:
            shape = None
            continue
        if name == "Linear":
            weights = m.weight.detach().cpu().double().tolist()
            bias = [0.0] * len(weights)
            if m.bias is not None:
                bias = m.bias.detach().cpu().double().tolist()
            nodes.append({"op": "dense", "weights": weights, "bias": bias})
            first = first or len(weights[0])
            size = len(weights)
        elif name in ("ReLU", "Tanh", "Sigmoid"):
            nodes.append({"op": name.lower()})
        elif name == "LeakyReLU":
            nodes.append({"op": "leakyRelu", "slope": m.negative_slope})
        elif name == "Softmax" and m.dim in (1, -1):
            nodes.append({"op": "softmax"})
        elif name == "BatchNorm1d" and size and m.affine and m.track_running_stats:
            std = [math.sqrt(v + m.eps) for v in m.running_var.double().tolist()]
            g, b = m.weight.detach().double().tolist(), m.bias.detach().double().tolist()
            mean = m.running_mean.double().tolist()
            nodes.append({"op": "scale", "channels": size, "scale": [x / s for x, s in zip(g, std)],
                          "shift": [y - x / s * u for x, y, s, u in zip(g, b, std, mean)]})
        else:
            need_image(m) if name in ("Conv2d", "MaxPool2d", "BatchNorm2d") else None
            raise ValueError(f"the layer {m} is not read by Englib directly. Export the model to "
                             "ONNX and give the file to englib.network, or write its operations as "
                             "nodes")
    if first is None:
        raise ValueError("the model has no linear layer")

    def state():
        return [[type(m).__name__ for m in model.modules()], list(model.state_dict().values())]
    return nodes, first, _FORMATS[formats.pop()], state
