"""Run one Englib check from a JSON request: the bridge for MATLAB, Octave and Mathematica.

    python3 -m englib REQUEST.json        (or the request on standard input)

``python3 -m englib prove | check | status`` is another thing: the command ``englib``, for the
stored proofs of a project (`englib._command`).

The request is ``{"check": NAME, "args": {...}}`` with NAME one of solve, frequencies,
buckling, within, root, linprog and ivp, and the arguments of the function of that name in
`englib`. Numbers may be JSON numbers or text: "0.1", "1/3" and "2.5e-3" are read exactly.
Formulas are text, such as "w*L^2/8/557e-6".

The answer, on standard output, is one JSON object: ``ok``, ``what``, ``summary``, ``error``,
``evidence``, ``value``, ``failure`` and ``counterexample``. ``failure`` is null when the claim is
proved, else ``"NotProven"``, ``"Disproved"``, ``"CheckerMissing"`` or ``"Request"`` (the request
itself is wrong). A formula of ``within`` that breaks its limit is ``"Disproved"``, and
``counterexample`` gives the inputs, confirmed by the checker. The exit status is 0 when the claim
is proved, 1 when it is not, and 2 when the request itself is wrong or the checker gave no answer.
"""

from __future__ import annotations

import json
import sys

import englib
from englib import _proved, _stored


def _plain(v):
    """A JSON-friendly copy of a result value (numpy arrays become lists)."""
    if hasattr(v, "tolist"):
        return v.tolist()
    if isinstance(v, (list, tuple)):
        return [_plain(x) for x in v]
    if isinstance(v, (int, float, str)) or v is None:
        return v
    return None


def _pairs(v):
    """Ranges sent as two-element lists become tuples; single values stay."""
    return tuple(v) if isinstance(v, list) and len(v) == 2 else v


def _refute(p, text: str, ranges: dict, low, high) -> None:
    """Look for inputs that break the limits of ``within``, as ``englib.proved`` does."""
    names = list(ranges)
    ends = [r if isinstance(r, tuple) else (r, r) for r in map(_pairs, ranges.values())]

    def limits(y):
        if low is None:
            return y <= englib._q(high)
        return y >= englib._q(low) if high is None else \
            (y >= englib._q(low)) & (y <= englib._q(high))
    problem = _proved.FormulaProblem(englib.formula(text, names), names, dict(zip(names, ends)),
                                     limits, None, _proved.CASES)
    # the ranges as given, not widened to doubles: the counterexample must be inside
    problem.domain = _stored.Domain(names, *([englib._q(e[k]) for e in ends] for k in (0, 1)))
    problem.refused(p)


def run(req: dict) -> dict:
    """Do one check; return the answer as a dictionary."""
    check, args = req["check"], dict(req.get("args", {}))
    args["strict"] = False
    for k in ("count", "split", "den"):
        if k in args:
            args[k] = int(args[k])
    if "rel" in args:
        args["rel"] = float(englib._q(args["rel"]))
    if check in ("within", "root"):
        ranges = args.pop("ranges", {})
        for k, v in ranges.items():
            args[k] = _pairs(v)
        if check == "within":
            fn = args.pop("formula")
            p = englib.within(fn, **args)
            if not p.ok:
                try:
                    _refute(p, fn, ranges, args.get("low"), args.get("high"))
                except (ValueError, ArithmeticError):
                    pass                        # no counterexample: the claim is not proved
        else:
            fn, x = args.pop("formula"), args.pop("x")
            p = englib.root(fn, _pairs(x), **args)
    elif check == "ivp":
        t, Y = args.pop("t"), args.pop("y")
        rhs = args.pop("equations")
        for k, v in list(args.pop("parameters", {}).items()):
            args[k] = _pairs(v)
        p = englib.ivp(list(rhs), (t, Y), **args)
    elif check == "frequencies":
        if "avoid" in args:
            args["avoid"] = [tuple(b) for b in args["avoid"]]
        p = englib.frequencies(**args)
    elif check in ("solve", "buckling", "linprog"):
        p = getattr(englib, check)(**args)
    else:
        raise ValueError(f"unknown check {check!r}: use solve, frequencies, buckling, within, "
                         "root, linprog or ivp")
    return {"ok": bool(p.ok), "what": p.what, "summary": p.summary, "error": p.error,
            "evidence": p.evidence, "value": _plain(p.value),
            "failure": None if p.ok else type(p.failure).__name__ if p.failure else "NotProven",
            "counterexample": getattr(p.failure, "counterexample", None)}


def main(argv: list[str]) -> int:
    if len(argv) > 1 and argv[1] in ("prove", "check", "status", "-h", "--help"):
        from englib._command import main as command
        return command(argv[1:])
    try:
        text = open(argv[1]).read() if len(argv) > 1 else sys.stdin.read()
        ans = run(json.loads(text))
    except Exception as e:                     # a wrong request: say what is wrong
        print(json.dumps({"ok": False, "what": "request", "summary": "",
                          "error": f"{type(e).__name__}: {e}", "evidence": [], "value": None,
                          "failure": "CheckerMissing" if isinstance(e, englib.CheckerMissing)
                          else "Request", "counterexample": None}))
        return 2
    print(json.dumps(ans))
    return 0 if ans["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
