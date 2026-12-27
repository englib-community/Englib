#!/usr/bin/env python3
"""Runs the verifier α,β-CROWN and writes the sub-problems that it proves, for
``englib_cert.verifier_hints``.

α,β-CROWN (https://github.com/Verified-Intelligence/alpha-beta-CROWN, BSD 3-clause license) keeps
the cases still to be proved and forgets the others, and has no option to write them. This script
stands between: it is run in the folder ``complete_verifier`` of its sources, with its own options,
and notes each case at the moment when it is proved. It was written for version 0.8.1 (commit
f01755042beff35d4937445afe20c93de8e55895) and uses names inside it, which another version may
change. It is no part of the library, and nothing depends on it: other verifiers can write the same
list.

    cd alpha-beta-CROWN/complete_verifier
    python3 …/record_abcrown.py leaves.json --config my.yaml --onnx_path net.onnx \\
        --vnnlib_path property.vnnlib --device cpu

with these settings:

- the complete verifier ``bab`` (not ``mip``), with splits on ReLUs or on inputs;
- ``--disable_pruning_in_iteration``: else some slopes are lost before they are noted;
- splits on inputs without ``clip_input_domain``, whose cuts are no splits: the boxes left do not
  cover the whole.

What is noted: the box or the signs assumed, the slopes α of the last bound, and the claims, with
which ``verifier_hints`` finds the disjunct. Not noted, because the verifier does not keep it: the
order of the splits, except where its history gives the depths. For a run that proves everything the
splits can be ordered again; for one that was stopped, the tree found may be another one, and
larger.
The slopes for the ranges of the inner nodes are left out: the checker takes its own there.
"""

from __future__ import annotations

import json
import sys

LEAVES: list = []


def install():
    """Puts the functions that take notes in the verifier's modules."""
    import torch
    from beta_CROWN_solver import LiRPANet
    from input_split.branching_domains import UnsortedInputDomainList

    nets = []

    def relus(net):
        return [n for n in net.net.nodes() if type(n).__name__ == "BoundRelu"]

    def slopes(net, alphas, batch, spec):
        """The slopes of the lines below the ReLUs in the bound ``spec`` of a sub-problem."""
        out = []
        for k, act in enumerate(relus(net)):
            alpha = (alphas.get(act.name) or {}).get(net.final_name)
            if alpha is None:
                continue
            # (lower or upper bound, specification, sub-problem, ReLUs)
            values = alpha[0][min(spec, alpha.shape[1] - 1)][batch].flatten().tolist()
            shape = list(act.output_shape[1:])
            size = int(torch.tensor(shape).prod())
            if len(values) != size:             # only the ReLUs of unknown sign are kept
                at = [0] * len(values)
                for width, index in zip(shape, act.alpha_indices):
                    at = [a * width + i for a, i in zip(at, index.tolist())]
                full = [None] * size
                for j, v in zip(at, values):
                    full[j] = v
                values = full
            out.append([k, [None if v is None else round(v, 6) for v in values]])
        return out

    def note(net, c, rhs, gap, alphas, batch, **assumed):
        rows = [[float(v) for v in row] + [float(b)] for row, b in zip(c.tolist(), rhs.tolist())]
        spec = assumed.pop("first", 0) + int(gap.argmax())
        LEAVES.append({**assumed, "slopes": slopes(net, alphas, batch, spec), "claims": rows})

    old_init = LiRPANet.__init__

    def init(self, *args, **options):
        old_init(self, *args, **options)
        nets.append(self)

    old_build = LiRPANet.build

    def build(self, x, c, rhs, *args, **options):
        """The bounds before any split: what they prove is a tree with one leaf."""
        bound, result = old_build(self, x, c, rhs, *args, **options)
        if bound.shape[1] != c.shape[1]:
            return bound, result
        lower, limit = bound.cpu(), torch.as_tensor(rhs).cpu().expand(bound.shape)
        alphas = {k: v.get("alpha", v) for k, v in (result.get("alphas") or {}).items()}
        sizes = options.get("or_spec_size")
        sizes = [c.shape[1]] * len(c) if sizes is None else sizes.tolist()
        if len(sizes) == len(c):
            groups = [(b, 0, n) for b, n in enumerate(sizes)]
        else:                                   # several disjuncts side by side
            groups = [(0, sum(sizes[:g]), n) for g, n in enumerate(sizes)]
        for b, first, n in groups:
            rows = slice(first, first + n)
            gap = lower[b, rows] - limit[b, rows]
            if (gap > 0).any():
                note(self, c[b, rows], limit[b, rows], gap, alphas, b, first=first,
                     low=x.ptb.x_L[b].flatten().tolist(), high=x.ptb.x_U[b].flatten().tolist())
        return bound, result

    old_extract = LiRPANet.update_bounds_precompute_extract

    def extract(self, d, *args, **options):
        """After each round of splits on ReLUs."""
        found = options["core_ctx"]
        lower, limit = found.lb.detach().cpu(), found.decision_thresh.detach().cpu()
        layer = {act.inputs[0].name: k for k, act in enumerate(relus(self))}
        alphas = {act.name: act.alpha for act in relus(self) if getattr(act, "alpha", None)}
        for b in (lower > limit).any(1).nonzero().flatten().tolist():
            signs = []
            for name, (index, sign, _, _, depth) in d["history"][b].items():
                index, sign = torch.as_tensor(index).tolist(), torch.as_tensor(sign).tolist()
                depth = [] if depth is None else list(depth)
                if len(depth) != len(index) or None in depth:
                    depth = [-1] * len(index)
                signs += [(float(e), [layer[name], int(j), int(s)])
                          for e, j, s in zip(depth, index, sign)]
            signs.sort(key=lambda t: t[0])
            note(self, found.c[b], limit[b], lower[b] - limit[b], alphas, b,
                 signs=[s for _, s in signs])
        return old_extract(self, d, *args, **options)

    old_filter = UnsortedInputDomainList.filter_verified_domains

    def filter_verified(batch, lower, low, high, alphas, c, limit, *args, **options):
        """After each round of splits on inputs."""
        if options.get("check_dm_lbs", True):
            for b in (lower > limit).any(1).nonzero().flatten().tolist():
                note(nets[-1], c[b], limit[b], lower[b] - limit[b], alphas or {}, b,
                     low=low[b].flatten().tolist(), high=high[b].flatten().tolist())
        return old_filter(batch, lower, low, high, alphas, c, limit, *args, **options)

    LiRPANet.__init__, LiRPANet.build = init, build
    LiRPANet.update_bounds_precompute_extract = extract
    UnsortedInputDomainList.filter_verified_domains = staticmethod(filter_verified)


def main() -> int:
    out, options = sys.argv[1], sys.argv[2:]
    sys.argv = ["abcrown.py"] + options
    sys.path.insert(0, ".")
    install()
    from abcrown import ABCROWN
    ABCROWN(args=options).main()
    for leaf in LEAVES:
        if not leaf["slopes"]:
            del leaf["slopes"]
    with open(out, "w", encoding="utf-8") as f:
        json.dump({"leaves": LEAVES}, f)
    print(f"{len(LEAVES)} sub-problems written to {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
