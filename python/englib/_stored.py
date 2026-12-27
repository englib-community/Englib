"""Stored proofs: one JSON file for each claim, and its certificates beside it.

The format is described in ``docs/stored-proofs.md``, for all languages. A file that is damaged,
edited or incomplete raises ``StaleProof``: it is never used.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from ._claims import Atom
from ._network import _array, as_nodes, canonical_text, digest, exact_json, network_text, row_label
from ._numbers import exact, inside_doubles, show, text
from ._results import OutsideProof, StaleProof

#: The version of the format, in the field ``englibProof``.
VERSION = 1

#: The kinds of certificate that a stored proof may hold, by where the network is in them.
NETWORK_KINDS = ("relu-bounds", "relu-float-bounds", "relu-proof", "relu-deployed",
                 "net-graph-bounds", "net-graph-float-bounds", "net-graph-proof",
                 "net-graph-deployed")

_FIELDS = {"englibProof", "name", "function", "subject", "parts", "domain", "claim", "arithmetic",
           "evidence", "summary", "checker", "certificates", "networkFile"}
_NEEDED = _FIELDS - {"networkFile"}


@dataclass
class Domain:
    """The proved ranges: a name, a low and a high end (fractions) for each input, in the order of
    the certificate."""

    names: list[str]
    low: list[Fraction]
    high: list[Fraction]
    #: the same ends for doubles: ``low <= x <= high`` exactly when ``a <= x <= b``
    ends: list[tuple[float, float]] = field(default_factory=list)

    def __post_init__(self) -> None:
        for n, a, b in zip(self.names, self.low, self.high):
            if a > b:
                raise ValueError(f"{n}: the range from {show(a)} to {show(b)} is empty")
        self.ends = [inside_doubles(a, b) for a, b in zip(self.low, self.high)]

    def text(self) -> str:
        """The canonical text: a line ``low high name`` for each input."""
        return "".join(f"{text(a)} {text(b)} {n}\n"
                       for n, a, b in zip(self.names, self.low, self.high))

    def words(self) -> str:
        shown = [f"{n} = {show(a)}" if show(a) == show(b) else f"{n} from {show(a)} to {show(b)}"
                 for n, a, b in zip(self.names, self.low, self.high)]
        return ", ".join(shown if len(shown) <= 6 else [*shown[:3], f"… ({len(shown)} inputs)"])

    def require(self, values) -> None:
        """Raise ``OutsideProof`` unless each value (a float, or anything exact) is in its range."""
        for k, (x, (a, b)) in enumerate(zip(values, self.ends)):
            if type(x) is not float:
                try:
                    x = exact(x)
                except (TypeError, ValueError) as e:
                    raise OutsideProof(f"{self.names[k]}: {e}") from None
            if not a <= x <= b and not (type(x) is Fraction and self.low[k] <= x <= self.high[k]):
                raise OutsideProof(self.why(k, x))

    def require_table(self, table, columns) -> None:
        """``require`` for a table of doubles, a column for each input. ``columns``: as they were
        given, to name the row."""
        import numpy as np
        low, high = np.array(self.ends).T
        bad = np.argwhere(~((low <= table) & (table <= high)))
        if len(bad):
            i, k = bad[0].tolist()
            raise OutsideProof(self.why(k, float(table[i, k]), row_label(columns[k], i), len(
                np.unique(bad[:, 0])), len(table)))

    def require_column(self, k: int, column) -> None:
        """``require`` for an array of numbers of the input ``k``."""
        import numpy as np
        v = _array(column)
        if v.size == 0 or v.dtype.kind not in "fiu":
            raise OutsideProof(f"{self.names[k]}: numbers are expected"
                               + (", not an empty array" if v.size == 0 else ""))
        a, b = self.ends[k]
        x = v.astype(np.float64)
        bad = ~((a <= x) & (x <= b))
        if v.dtype.kind in "iu" or v.dtype.itemsize > 8:    # not every number is a double
            bad |= [not a <= y <= b for y in map(exact, v.flat)] if v.ndim == 1 else \
                np.reshape([not a <= y <= b for y in map(exact, v.flat)], v.shape)
        if bad.any():
            i = tuple(np.argwhere(bad)[0].tolist())
            where = row_label(column, i[0]) if len(i) == 1 else f"place {i}"
            raise OutsideProof(self.why(k, float(x[i]), where, int(bad.sum()), v.size))

    def why(self, k: int, x, where: str = "", count: int = 1, of: int = 1) -> str:
        low, high = self.low[k], self.high[k]
        shown = show(x)
        near = "" if x != x or (shown != show(low) and shown != show(high)) else \
            f" (exactly {float(x)!r}: just past the end of the range)"
        many = f" ({count} of {of} are outside)" if of > 1 else ""
        return (f"{self.names[k]} = {shown}{near}{' in ' + where if where else ''} is outside the "
                f"proved range, {show(low)} to {show(high)}{many}: nothing is proved for this call")


@dataclass
class Stored:
    """A stored proof, read and checked for consistency (not checked again by the checker)."""

    path: Path
    data: dict
    domain: Domain
    #: (path, SHA-256, certificate with exact numbers) for each certificate
    certificates: list


def subject_of(parts: dict) -> str:
    """The SHA-256 of the lines ``key value``, sorted by key."""
    return digest("".join(f"{k} {parts[k]}\n" for k in sorted(parts)))


# ---------------------------------------------------------------------------------------------
# Reading
# ---------------------------------------------------------------------------------------------

def fraction(v) -> Fraction:
    """A number of a certificate, in one of the three forms it may have."""
    if isinstance(v, dict):
        return Fraction(v["num"], v["den"])
    if isinstance(v, bool) or not isinstance(v, (int, str, Fraction)):
        raise ValueError(f"{v!r} is not a number")
    return Fraction(v)


def box(cert: dict) -> tuple[list, list]:
    """The input box that a certificate is about, read from the certificate."""
    if cert["kind"] == "robust":
        return [fraction(i["lo"]) for i in cert["inputs"]], \
            [fraction(i["hi"]) for i in cert["inputs"]]
    if cert["kind"] in NETWORK_KINDS:
        return [fraction(v) for v in cert["inputLow"]], [fraction(v) for v in cert["inputHigh"]]
    raise ValueError(f"a certificate of the kind {cert['kind']!r} cannot be in a stored proof")


def arithmetic(cert: dict) -> str:
    """The arithmetic that a certificate is about."""
    kind = cert["kind"]
    if kind == "relu-deployed" and "integers" in cert:
        return "integers"
    run = cert["float"] if kind == "relu-deployed" else cert
    return run["format"] if "float" in kind or "deployed" in kind else "real"


def claim_text(words: str, clauses: list[str]) -> str:
    """The canonical text of a claim: its words, then a line for each clause."""
    return "".join(f"{line}\n" for line in (words, *clauses))


def clause_line(clause: list[Atom]) -> str:
    """The canonical text of a clause: its atoms, of which at least one holds."""
    return " or ".join(a.line() for a in clause)


_TERM = re.compile(r"(-?[0-9]+(?:/[0-9]+)?)\*([xy])\[([0-9]+)\]")


def read_clause(line: str) -> list[Atom]:
    """The clause that ``clause_line`` wrote."""
    out = []
    for part in line.split(" or "):
        left, sign, bound = part.rsplit(" ", 2)
        terms = [_TERM.fullmatch(t) for t in left.split(" + ")]
        if sign not in ("<", "<=") or None in terms:
            raise ValueError(f"the clause {part!r} is not understood")
        out.append(Atom({int(t[3]): Fraction(t[1]) for t in terms if t[2] == "y"},
                        {int(t[3]): Fraction(t[1]) for t in terms if t[2] == "x"},
                        Fraction(bound), sign == "<"))
    if clause_line(out) != line:
        raise ValueError(f"the clause {line!r} is not in its canonical form")
    return out


def proved_clauses(cert: dict) -> list[list[Atom]]:
    """What a certificate claims, as clauses."""
    def atom(c, a, d, strict=False):
        return Atom({k: fraction(v) for k, v in enumerate(c)},
                    {k: fraction(v) for k, v in enumerate(a)}, fraction(d), strict)

    if cert["kind"] == "robust":
        low = [cert["low"]] if "low" in cert else []
        high = [cert["high"]] if "high" in cert else []
    elif cert["kind"].endswith("-bounds"):
        low, high = cert["outputLow"], cert["outputHigh"]
    else:
        out = [[atom(o["objective"], [], o["bound"])] for o in
               ([cert] if "objective" in cert else []) + cert.get("claims", [])]
        if "anyOf" in cert:
            out.append([atom(o.get("objective", []), o.get("inputs", []), o["bound"],
                             o.get("strict", False)) for o in cert["anyOf"]])
        return out
    return [[Atom({k: Fraction(1)}, {}, fraction(v), False)] for k, v in enumerate(high)] + \
        [[Atom({k: Fraction(-1)}, {}, -fraction(v), False)] for k, v in enumerate(low)]


def implies(a: Atom, b: Atom) -> bool:
    """Whether ``a`` says the same as ``b`` or more, in the same words."""
    return a.out == b.out and a.inp == b.inp and (
        a.bound < b.bound or (a.bound == b.bound and (a.strict or not b.strict)))


def covered(clauses, certs) -> bool:
    """Whether each clause is claimed by some certificate."""
    single: dict = {}
    several = []
    for c in (c for cert in certs for c in proved_clauses(cert)):
        if len(c) == 1:
            single.setdefault((tuple(c[0].out.items()), tuple(c[0].inp.items())), []).append(c[0])
        elif c:
            several.append(c)
    return all(any(implies(a, b) for b in want for a in
                   single.get((tuple(b.out.items()), tuple(b.inp.items())), ())) or
               any(all(any(implies(a, b) for b in want) for a in c) for c in several)
               for want in clauses)


def subject_text(cert: dict) -> str:
    """The canonical text of the network or of the formula that a certificate is about."""
    if cert["kind"] == "robust":
        return canonical_text(cert["formula"])
    nodes = cert["nodes"] if cert["kind"].startswith("net-graph") else \
        as_nodes([(o["weights"], o["bias"]) for o in cert["layers"]])
    return network_text(nodes, {k: cert[k] for k in ("integers", "library") if k in cert})


def read(path) -> Stored:
    """The stored proof at ``path``. Raises ``StaleProof`` unless every part of it agrees with the
    others: see "How to read a file" in ``docs/stored-proofs.md``."""
    path = Path(path)
    try:
        raw = path.read_bytes()
    except FileNotFoundError:
        raise StaleProof(f"there is no stored proof {path}: prove the claim first (the mode "
                         "\"auto\" does it)") from None
    except OSError as e:
        raise StaleProof(f"the stored proof {path} cannot be read: {e}") from e
    try:
        return _consistent(path, exact_json(raw))
    except StaleProof:
        raise
    except (ValueError, KeyError, TypeError, AttributeError, IndexError, ZeroDivisionError,
            RecursionError, OverflowError) as e:
        raise StaleProof(f"the stored proof {path} is damaged: {type(e).__name__} {e}") from e


def _consistent(path: Path, d: dict) -> Stored:
    def need(ok, why):
        if not ok:
            raise StaleProof(f"the stored proof {path} cannot be used: {why}. Prove the claim "
                             "again")

    need(isinstance(d, dict) and type(d.get("englibProof")) is int, "it is not a stored proof")
    need(d["englibProof"] == VERSION, f"its format is version {d['englibProof']}, and this program "
                                      f"reads version {VERSION}")
    need(set(d) <= _FIELDS and _NEEDED <= set(d), "it has unknown or missing fields")
    need(d["function"] in ("network", "formula"), "it is about neither a network nor a formula")
    parts = d["parts"]
    need(set(parts) == {"arithmetic", "claim", "domain", d["function"]} and
         all(isinstance(v, str) for v in parts.values()), "its parts are not those expected")
    need(d["subject"] == subject_of(parts), "its subject does not agree with its parts")
    need(parts["arithmetic"] == d["arithmetic"], "its arithmetic was edited")
    domain = Domain([o["name"] for o in d["domain"]], [fraction(o["low"]) for o in d["domain"]],
                    [fraction(o["high"]) for o in d["domain"]])
    need(all(text(fraction(o[k])) == o[k] for o in d["domain"] for k in ("low", "high")),
         "its domain is not written in lowest terms")
    need(domain.names and len(set(domain.names)) == len(domain.names), "its inputs have no names")
    need(digest(domain.text()) == parts["domain"], "its domain was edited")
    for o, ends in zip(d["domain"], domain.ends):
        need((float(o["lowDouble"]), float(o["highDouble"])) == ends,
             f"the ends of {o['name']} for doubles were edited")
    need(not any("\n" in n for n in domain.names), "its inputs have strange names")
    claim = d["claim"]
    need(digest(claim_text(claim["text"], claim["clauses"])) == parts["claim"],
         "its claim was edited")
    clauses = [read_clause(c) for c in claim["clauses"]]
    need(clauses, "it claims nothing")
    need(isinstance(d["certificates"], list) and d["certificates"], "it has no certificate")
    certs = []
    for c in d["certificates"]:
        name = c["file"]
        need(isinstance(name, str) and name == Path(name).name and name not in ("", ".", "..") and
             "\\" not in name and ":" not in name, f"{name!r} is not the name of a file beside it")
        try:
            raw = (path.parent / name).read_bytes()
        except OSError as e:
            need(False, f"its certificate {name} cannot be read ({e.strerror})")
        need(hashlib.sha256(raw).hexdigest() == c["sha256"], f"its certificate {name} was changed")
        cert = exact_json(raw)
        need(cert["kind"] == c["kind"], f"its certificate {name} is of another kind")
        low, high = box(cert)
        need(len(low) == len(high) == len(domain.names) and
             all(a <= b for a, b in zip(low, domain.low)) and
             all(a >= b for a, b in zip(high, domain.high)),
             f"its domain is wider than that of its certificate {name}")
        need(arithmetic(cert) == d["arithmetic"], f"its certificate {name} is about another "
                                                  "arithmetic")
        need(digest(subject_text(cert)) == parts[d["function"]],
             f"its certificate {name} is about another {d['function']}")
        certs.append((path.parent / name, c["sha256"], cert))
    need(covered(clauses, [c for _, _, c in certs]), "its certificates do not claim what it claims")
    return Stored(path, d, domain, certs)


# ---------------------------------------------------------------------------------------------
# Writing
# ---------------------------------------------------------------------------------------------

def _write(path: Path, data: bytes) -> None:
    """Write a file in one step: another process sees all of it, or the one before."""
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=".englib-", suffix=".tmp")
    try:
        with os.fdopen(fd, "wb") as fh:
            fh.write(data)
        os.chmod(tmp, 0o644)        # mkstemp makes a private file
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def write(path, *, name: str, function: str, parts: dict, domain: Domain, claim: dict,
          evidence: list[str], summary: str, checker: dict, certificates: list[dict],
          network_file=None) -> dict:
    """Store a proof: first the certificates, each named after its content, then the file that
    names them. So a process that reads meanwhile finds a complete proof, the old or the new."""
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    try:
        before = {c["file"] for c in json.loads(path.read_bytes())["certificates"]
                  if c["file"].startswith(path.stem + ".") and c["file"] == Path(c["file"]).name}
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        before = set()
    entries = []
    for c in certificates:
        raw = json.dumps(c).encode()
        sha = hashlib.sha256(raw).hexdigest()
        file = path.parent / f"{path.stem}.{sha[:12]}.cert.json"
        _write(file, raw)
        entries.append({"file": file.name, "sha256": sha, "kind": c["kind"]})
    data = {
        "englibProof": VERSION, "name": name, "function": function, "subject": subject_of(parts),
        "parts": parts,
        "domain": [{"name": n, "low": text(a), "high": text(b), "lowDouble": p, "highDouble": q}
                   for n, a, b, (p, q) in zip(domain.names, domain.low, domain.high, domain.ends)],
        "claim": claim, "arithmetic": parts["arithmetic"], "evidence": evidence,
        "summary": summary, "checker": checker, "certificates": entries}
    if network_file:
        data["networkFile"] = network_file
    _write(path, (json.dumps(data, indent=1, ensure_ascii=False) + "\n").encode())
    for old in before - {e["file"] for e in entries}:
        (path.parent / old).unlink(missing_ok=True)
    return data


class StoredProof:
    """A stored proof as a guard, for a function that runs elsewhere: ``proof(flow=0.5)`` raises
    ``OutsideProof`` when a call is outside the proved ranges, and does nothing otherwise."""

    def __init__(self, stored: Stored) -> None:
        self._stored = stored
        self.name: str = stored.data["name"]
        self.claim: str = stored.data["claim"]["text"]
        self.arithmetic: str = stored.data["arithmetic"]
        self.evidence: list[str] = stored.data["evidence"]
        self.domain = {n: (a, b) for n, a, b in zip(stored.domain.names, stored.domain.low,
                                                    stored.domain.high)}

    def __call__(self, *args, **kwargs) -> None:
        """Raise ``OutsideProof`` unless the inputs, by position or by name, are in the ranges."""
        names = self._stored.domain.names
        values = dict(zip(names, args))
        if len(args) > len(names) or set(values) & set(kwargs) or \
                set(values) | set(kwargs) != set(names):
            raise TypeError(f"the inputs are {', '.join(names)}, each once")
        values.update(kwargs)
        self._stored.domain.require([values[n] for n in names])

    def __repr__(self) -> str:
        return f"<stored proof {self.name}: {self.claim}, for {self._stored.domain.words()}>"
