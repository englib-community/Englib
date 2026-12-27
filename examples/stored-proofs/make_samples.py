#!/usr/bin/env python3
"""Make the sample stored proofs of this folder, which the reader of every language is tested
against.

    python3 examples/stored-proofs/make_samples.py        # needs the checker

``cases.json`` lists the files, whether a reader must take or refuse each, and calls inside and
outside of the proved ranges. The format is described in ``docs/stored-proofs.md``."""

import copy
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "python"))

import englib  # noqa: E402
from englib._stored import claim_text, subject_of  # noqa: E402

monitor = englib.network(
    [([[2, -1], [-1, 3]], [0.5, -0.25]), ([[-1, 0.5], [1, 2]], [3.5, -2])],
    inputs=["flow", "vibration"], outputs=["normal", "alarm"], format="binary32")


@englib.proved(flow=(0, 1), vibration=(0, 0.3), ensures=lambda y: y.normal > y.alarm,
               name="pump", store=HERE)
def pump(flow, vibration):
    return monitor(flow, vibration)


@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2), ensures=lambda s: s <= 235e6, name="beam", store=HERE)
def beam(w, L):
    """Bending stress (Pa) of a beam under a uniform load: w L² / 8 / W."""
    return w * L**2 / 8 / 557e-6


def sha(text) -> str:
    return hashlib.sha256(text if isinstance(text, bytes) else text.encode()).hexdigest()


def main() -> None:
    for f in HERE.glob("*.json"):
        f.unlink()
    for g in (pump, beam):
        g.prove()
    good = json.loads((HERE / "pump.json").read_text())
    cert = HERE / good["certificates"][0]["file"]
    cases = [
        {"file": "pump.json", "read": True, "why": "a network in binary32, two inputs", "calls": [
            {"inputs": {"flow": 0.5, "vibration": 0.2}, "inside": True},
            {"inputs": {"flow": 0, "vibration": 0}, "inside": True},
            {"inputs": {"flow": 1, "vibration": 0.3}, "inside": True},
            {"inputs": {"flow": 1, "vibration": 0.30000001192092896}, "inside": True,
             "why": "the range was widened to hold 0.3 as binary32 stores it"},
            {"inputs": {"flow": 1, "vibration": 0.30000001192092901}, "inside": False,
             "why": "the next double"},
            {"inputs": {"flow": -5e-324, "vibration": 0.2}, "inside": False,
             "why": "the greatest double below 0"},
            {"inputs": {"flow": 0.5, "vibration": 0.4}, "inside": False},
            {"inputs": {"flow": "NaN", "vibration": 0.2}, "inside": False},
            {"inputs": {"flow": "Infinity", "vibration": 0.2}, "inside": False},
            {"inputs": {"flow": 0.5, "vibration": "-Infinity"}, "inside": False}]},
        {"file": "pump.json", "subject": good["subject"], "read": True,
         "why": "the program expects this subject", "calls": []},
        {"file": "pump.json", "subject": "0" * 64, "read": False,
         "why": "stale: the program expects another subject"},
        {"file": "beam.json", "read": True, "why": "a design formula", "calls": [
            {"inputs": {"w": 22000, "L": 6.0}, "inside": True},
            {"inputs": {"w": 25000, "L": 6.2}, "inside": True},
            {"inputs": {"w": 25000, "L": 6.200000000000001}, "inside": False},
            {"inputs": {"w": 20000, "L": 5.8}, "inside": True},
            {"inputs": {"w": 20000, "L": 5.799999999999999}, "inside": False}]}]

    def refuse(name, why, change, consistent=False, optional=False):
        """A file that must be refused. ``consistent``: its hashes are made to agree again.
        ``optional``: only a reader that compares more than the domain finds it."""
        d = copy.deepcopy(good)
        d = change(d) or d
        if consistent:
            d["parts"]["domain"] = sha("".join(f"{o['low']} {o['high']} {o['name']}\n"
                                               for o in d["domain"]))
            d["parts"]["claim"] = sha(claim_text(d["claim"]["text"], d["claim"]["clauses"]))
            d["subject"] = subject_of(d["parts"])
        text = d if isinstance(d, str) else json.dumps(d, indent=1, ensure_ascii=False) + "\n"
        (HERE / f"{name}.json").write_text(text)
        cases.append({"file": f"{name}.json", "read": False, "why": why,
                      **({"optional": True} if optional else {})})

    def wider(d):
        d["domain"][1].update(high="2/5", highDouble=0.39999999999999997)
    refuse("refuse_domain_edited", "the domain was edited", wider)
    refuse("refuse_domain_wider", "the domain is wider than that of the certificate, with hashes "
           "that agree: only reading the certificate shows it", wider, True)
    refuse("refuse_doubles_edited", "the ends for doubles are not those of the domain",
           lambda d: d["domain"][1].update(highDouble=0.5))

    def other_certificate(d):
        c = json.loads(cert.read_text())
        c["bound" if "bound" in c else "name"] = 1
        (HERE / "changed.cert.json").write_text(json.dumps(c))
        d["certificates"][0]["file"] = "changed.cert.json"
    refuse("refuse_certificate_changed", "the certificate was changed after the proof",
           other_certificate)
    refuse("refuse_certificate_missing", "the certificate is missing",
           lambda d: d["certificates"][0].update(file="missing.cert.json"))
    refuse("refuse_certificate_outside", "the certificate is not a file beside the stored proof",
           lambda d: d["certificates"][0].update(file="../stored-proofs/" + cert.name))
    refuse("refuse_no_certificate", "there is no certificate", lambda d: d.update(certificates=[]))
    refuse("refuse_subject", "the subject does not agree with the parts",
           lambda d: d.update(subject="0" * 64))
    refuse("refuse_other_network", "the certificate is about another network, with hashes that "
                                   "agree",
           lambda d: d["parts"].update(network="0" * 64), True, True)
    refuse("refuse_claim_edited", "the claim was edited",
           lambda d: d["claim"].update(text="normal > alarm + 1"))
    refuse("refuse_claim_stronger", "the certificate claims less, with hashes that agree",
           lambda d: d["claim"].update(text="normal > alarm + 9",
                                       clauses=["-1*y[0] + 1*y[1] < -9"]), True, True)
    refuse("refuse_arithmetic", "the arithmetic was "
                                "edited", lambda d: d.update(arithmetic="binary64"))
    refuse("refuse_version", "a later version of the format", lambda d: d.update(englibProof=2))
    refuse("refuse_unknown_field", "a field that the format does not have",
           lambda d: d.update(domian=[]))
    refuse("refuse_damaged", "the end of the file is missing",
           lambda d: json.dumps(d, indent=1, ensure_ascii=False)[:900])
    cases.append({"file": "not_there.json", "read": False, "why": "there is no such file"})
    (HERE / "cases.json").write_text(json.dumps(cases, indent=1) + "\n")


if __name__ == "__main__":
    main()
