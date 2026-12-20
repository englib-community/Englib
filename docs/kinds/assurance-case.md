# Assurance cases (GSN): every claim rests on passing evidence

| `kind` | Claim |
|---|---|
| `"assurance-case"` | an argument in the Goal Structuring Notation has only the links GSN permits, no circular support, and every line of it ends at evidence that passes |

An assurance case argues that a system meets its claims: goals, broken down by strategies into
smaller goals, down to solutions that refer to evidence. The certificate gives the argument in
the Goal Structuring Notation, as defined by the *GSN Community Standard, Version 3* (SCSC-141C,
Assurance Case Working Group of the Safety-Critical Systems Club, May 2021, licensed
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); <https://scsc.uk/SCSC-141C>).

Each item of `elements` has an `id` (unique, clause 1:2.1.2), a `type` (`goal`, `strategy`,
`solution`, `context`, `assumption` or `justification`, clause 1:2.1.1), its statement `text`
and, if any:

- `supportedBy` and `inContextOf`: the ids of the elements it is linked to (clause 1:2.1.3);
- `undeveloped: true`, for a goal or a strategy the argument has not developed yet (Table
  1:2-1);
- for a solution, `evidence`, as in a [`requirements`](requirements.md) certificate: an Englib
  certificate file, relative to this file, **which is checked too**, or a `test`, `analysis`,
  `inspection` or `demonstration` with its `status` (`passed`, `failed` or `open`).

**What it proves** (`Englib.AssuranceCase.Case`, `Englib.Cert.VerifiedAssuranceCase`):

- every link is one Table 1:2-2 permits: a goal is supported by goals, strategies or
  solutions, a strategy by goals; a goal or a strategy is in the context of contexts,
  assumptions or justifications;
- no goal supports itself, directly or not, and no element provides its own context (clause
  1:2.2.2; `acyclic`, `context_ends`);
- every goal and strategy is supported, down a chain of links, by a solution whose evidence
  passes (`supported`), and every line of the argument that goes no further ends at such a
  solution (`lines_end_in_evidence`).

The last rule is Englib's, not the standard's: GSN allows undeveloped goals, and this kind
refuses them, as it refuses a solution whose evidence is still open. A failed piece of evidence
or a failing certificate refuses the whole case. Evidence other than certificates is listed under
"evidence still needed".

**What it does not prove**: that a goal is true, that a strategy's inference is sound, that the
evidence is enough for its claim (the argument asserts it, clause 1:2.2.8, for people to judge),
that the statements follow the language rules of section 1:2.3, or that the system is safe. The
extensions of the standard (patterns, modules, confidence arguments, dialectic) are not
covered.

**Report.** A refusal names the problem: `G2 is supported by C1: a goal cannot be supported by
a context (GSN Table 1:2-2 …)`, `G1 → S1 → G4 → G1: these SupportedBy links go round in a
circle, so a goal supports itself`, or the elements not supported yet: `Sn3 "Bench test report T-7"
(its test T-7 is still open); G5 "The tank never overflows" (undeveloped)`. The work is linear
in the elements and links: 150,000 elements check in under 3 s and 200 MB.

Schema: [`schemas/assurance-case.schema.json`](../../schemas/assurance-case.schema.json);
definitions: `Englib/Practice/AssuranceCase.lean`, `Englib/Cert/Practice/AssuranceCase.lean`.
Example: `examples/python/assurance_case_tank.py`.
