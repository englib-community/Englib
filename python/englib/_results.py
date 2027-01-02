"""The outcome of a check, the ways it can fail, and the report of a process.

Nothing here decides whether a claim holds: only the Lean checker does, and ``run`` reads its
answer strictly. An answer that is missing, incomplete or not understood is an error, never a proof.
"""

from __future__ import annotations

import json
import subprocess
from collections import deque
from dataclasses import dataclass, field

import englib_cert as _ec

#: Verdicts of accepted certificates that are bad news: the certificate is right, and what it shows
#: is that something is wrong, or not decided. ``require`` does not take them for a success unless
#: asked to. The list, with the reasons, is that of docs/verdicts.json, the same in all languages.
BAD_NEWS = ("ALARM", "ambiguous", "k-bounded", "mechanism", "passive-with-shortage",
            "cannot-balance", "no-shakedown", "supercritical", "unsat-over-reals",
            "requirement-violated", "infeasible",
            "limits-in-conflict", "hypothesis-rejected",
            "probability-too-high")

#: How many lines of each sort the report of a process keeps (a service may run for months).
REPORT_LINES = 1000


class EnglibError(Exception):
    """Any answer of Englib other than "proved": catch it to catch them all."""


class NotProven(EnglibError):
    """The claim was not proved. It may still be true: the search or the checker did not succeed.
    `.proof` holds the details. `.next_test`, after `few_tests`, says where to test next."""

    next_test: dict | None = None

    def __init__(self, proof: "Proof") -> None:
        self.proof = proof
        super().__init__(f"{proof.what}: {proof.error or proof.summary}")

    def __reduce__(self):               # for processes that send exceptions to each other
        return _again, (type(self), self.args, dict(self.__dict__))


class Disproved(NotProven):
    """The claim is false. `.counterexample` gives the inputs that break it, by name, and `.output`
    what comes out there. The counterexample was confirmed: with exact numbers, or by running the
    network in its own number format."""

    def __init__(self, proof: "Proof", counterexample: dict, output=None) -> None:
        super().__init__(proof)
        self.counterexample, self.output = counterexample, output


class NoProof(NotProven, ValueError):
    """The search found no certificate at all. (It is also a ``ValueError``, which is what the older
    functions raised here.)"""


def _again(cls, args, attributes):
    e = cls.__new__(cls, *args)
    e.args = args
    e.__dict__.update(attributes)
    return e


class OutsideProof(EnglibError):
    """This call is not covered by the proof: an input is outside the proved ranges or is not a
    number, or the function returned something else than what was proved."""


class StaleProof(EnglibError):
    """The stored proof cannot be used: it is missing, damaged, or about something else, for example
    the network before it was trained again. Nothing was decided about the claim."""


class CheckerMissing(EnglibError, RuntimeError):
    """The checker is not installed, or it did not give an answer. Nothing was decided."""


@dataclass(repr=False)
class Proof:
    """The outcome of one check.

    `ok` is True when the claim is proved, False when not, and None while it waits inside a
    `with englib.checks()` block. `summary` says what was proved, `error` why not, `evidence`
    what the proof assumes and must be checked by other means. `value` is the numerical result
    (the solution, the frequencies, ...). `certificates` are the JSON certificates checked.
    `verdicts` are the checker's words for them. `how` says where the answer comes from: checked
    now, or a stored proof."""

    what: str
    certificates: list = field(repr=False)
    value: object = field(default=None, repr=False)
    ok: bool | None = None
    summary: str = ""
    error: str | None = None
    evidence: list = field(default_factory=list, repr=False)
    verdicts: list = field(default_factory=list, repr=False)
    how: str = "checked now"
    #: folder of the files that the certificates name
    base: object = field(default=None, repr=False)
    #: what to do with the checker's answers (``CheckResult``), before the proof is given back
    then: object = field(default=None, repr=False)
    #: the exception to raise when the claim failed, if it is not a plain ``NotProven``
    failure: Exception | None = field(default=None, repr=False)

    def __getstate__(self) -> dict:
        return {**self.__dict__, "then": None, "failure": None}

    def __bool__(self) -> bool:
        if self.ok is None:
            raise RuntimeError("not checked yet: the result comes at the end of the "
                               "`with englib.checks()` block")
        return self.ok

    def raise_if_failed(self) -> "Proof":
        """Raise `NotProven` (or `Disproved`) unless the claim is proved; return the proof."""
        if not self.ok:
            raise self.failure or NotProven(self)
        return self

    def save(self, path) -> None:
        """Write the certificate(s) as JSON, to keep with the calculation file."""
        data = self.certificates[0] if len(self.certificates) == 1 else self.certificates
        with open(path, "w") as fh:
            json.dump(data, fh, indent=1)

    def __str__(self) -> str:
        if self.ok is None:
            return f"… {self.what}: waiting for the end of the checks() block"
        word = "PROVED" if self.ok else "FALSE" if isinstance(self.failure, Disproved) \
            else "NOT PROVED"
        return f"{word}  {self.what}: " + (self.summary if self.ok
                                           else (self.error or self.summary))

    __repr__ = __str__

    def _repr_markdown_(self) -> str:
        if self.ok is None:
            return f"⏳ **{self.what}**: waiting for the end of the `checks()` block"
        head = f"{'✅ **Proved**' if self.ok else '❌ **Not proved**'}: {self.what}"
        body = self.summary if self.ok else (self.error or self.summary)
        ev = "".join(f"\n- {e}" for e in self.evidence) if self.ok and self.evidence else ""
        return f"{head}\n\n{body}" + (f"\n\nStill to check by other means:{ev}" if ev else "")


# ---------------------------------------------------------------------------------------------
# The checker
# ---------------------------------------------------------------------------------------------

def ask(certs: list, base=None) -> list:
    """The checker's answers. Raises ``CheckerMissing`` unless there is one clear answer for each
    certificate."""
    try:
        results = _ec.check(certs, base=base, report=True)
        if len(results) != len(certs) or not all(type(r.ok) is bool for r in results):
            raise ValueError("unclear answer")
    except (RuntimeError, ValueError, LookupError, TypeError, AttributeError, OSError,
            subprocess.SubprocessError) as e:
        raise CheckerMissing(f"the checker gave no answer, so nothing was decided: {e}") from e
    return results


def run(proofs: list[Proof]) -> None:
    """Check every certificate of the undecided `proofs` in one run of the checker."""
    todo = [p for p in proofs if p.ok is None]
    for base in dict.fromkeys(p.base for p in todo):
        group = [p for p in todo if p.base == base]
        certs = [c for p in group for c in p.certificates]
        results = iter(ask(certs, base) if certs else [])
        for p in group:
            rs = [next(results) for _ in p.certificates]
            p.ok = bool(rs) and all(r.ok for r in rs)
            p.summary = "; ".join(dict.fromkeys(_clean(r.summary or "") for r in rs if r.ok))
            p.error = None if p.ok else "; ".join(r.error or "refused" for r in rs if not r.ok) \
                or "there is no certificate to check"
            p.evidence = list(dict.fromkeys(
                p.evidence + [e for r in rs for e in (r.evidence_needed or [])]))
            p.verdicts = [r.verdict for r in rs]
            if p.then:
                p.then(p, rs)
    for p in todo:
        note(p)


def _clean(s: str) -> str:
    """The checker's summary without its trailing list of evidence."""
    s = s.split("; evidence still needed")[0].split("evidence still needed")[0]
    s = s.strip().rstrip(";").strip()
    # checkers up to release 0.9.4 leave the closing bracket of the whole text
    unopened = sum(s.count(c) for c in ")]") > sum(s.count(c) for c in "([")
    return s[:-1].rstrip() if s.endswith(")") and unopened else s


_pending: list[list[Proof]] = []


def refused(what: str, error, *, value=None, counterexample=None, output=None) -> Proof:
    """The outcome of a claim for which the search has no certificate for the checker."""
    proof = Proof(what, [], value=value, ok=False, error=str(error), how="refused by the search")
    proof.failure = NoProof(proof) if counterexample is None else \
        Disproved(proof, counterexample, output)
    return proof


def submit(proof: Proof, strict: bool, now: bool = False) -> Proof:
    """Check a proof, or leave it to the end of the `checks()` block around it (unless `now`)."""
    if proof.ok is not None:
        note(proof)
    if _pending:
        _pending[-1].append(proof)
        if not now:
            return proof
    if proof.ok is None:
        run([proof])
    return proof.raise_if_failed() if strict else proof


class checks:
    """Run many checks with one call of the checker.

        with englib.checks() as c:
            englib.solve(K, f, x)
            stress.check()
        print(c)          # one line per check

    At the end of the block every proof is filled in. With `strict=True` (the default) the
    block raises `NotProven` if any check failed."""

    def __init__(self, strict: bool = True) -> None:
        self.strict = strict
        self.proofs: list[Proof] = []

    def __enter__(self) -> "checks":
        _pending.append(self.proofs)
        return self

    def __exit__(self, et, ev, tb) -> bool:
        _pending.pop()
        if et is not None:
            return False
        run(self.proofs)
        bad = [p for p in self.proofs if not p.ok]
        if self.strict and len(bad) == 1:
            bad[0].raise_if_failed()
        if self.strict and bad:
            raise NotProven(Proof(
                f"{len(bad)} of {len(self.proofs)} checks", [], ok=False,
                error=" | ".join(str(p) for p in bad)))
        return False

    def __iter__(self):
        return iter(self.proofs)

    def __str__(self) -> str:
        return "\n".join(str(p) for p in self.proofs)

    def _repr_markdown_(self) -> str:
        return "\n\n".join(p._repr_markdown_() for p in self.proofs)


# ---------------------------------------------------------------------------------------------
# The report of a process
# ---------------------------------------------------------------------------------------------

_proved: deque = deque(maxlen=REPORT_LINES)
_failed: deque = deque(maxlen=REPORT_LINES)
_notes: deque = deque(maxlen=REPORT_LINES)
#: the functions of `englib.proved`, filled by `_proved.py`: pairs (guard or None, name)
guards: list = []


def note(proof: Proof) -> None:
    """Leave a line of the outcome in the report (texts only: the certificates may be large)."""
    if proof.ok:
        _proved.append((proof.what, proof.summary, proof.how, tuple(proof.evidence)))
    else:
        _failed.append(str(proof))


def remark(text: str) -> None:
    """Leave a remark in the report."""
    _notes.append(text)


class Report:
    """What Englib did in this process: `proved`, `failed`, `assumed`, `skipped` and `notes`, lists
    of texts. Print it for a summary. It keeps the last 1000 lines of each sort."""

    def __init__(self) -> None:
        self.proved = list(dict.fromkeys(f"{what} ({how})" for what, _, how, _ in _proved))
        self.failed = list(dict.fromkeys(_failed))
        self.assumed = list(dict.fromkeys(e for *_, ev in _proved for e in ev))
        alive = [(g, name) for ref, name in guards if (g := ref()) is not None]
        self.skipped = [f"{name}: decorated, but neither called nor proved in this process"
                        for g, name in alive if not g._tried]
        self.notes = list(_notes)

    def __str__(self) -> str:
        parts = [("Proved", self.proved), ("NOT proved", self.failed), ("Skipped", self.skipped),
                 ("Assumed: check this by other means", self.assumed), ("Notes", self.notes)]
        return "\n".join(f"{head}:\n" + "\n".join(f"  - {t}" for t in lines)
                         for head, lines in parts if lines) or "Nothing was checked."

    def _repr_markdown_(self) -> str:
        return "\n".join(line if line.startswith("  ") else f"\n**{line}**\n"
                         for line in str(self).splitlines())


def report() -> Report:
    """What was proved, what failed, what was assumed and what was skipped in this process."""
    return Report()
