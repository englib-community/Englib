# Requirements certificates

| `kind` | Claim |
|---|---|
| `"requirements"` | every requirement is shown by passing evidence, or split into requirements that are |

A `requirements` certificate lists what a system must do, and for each requirement its proof.
Each item of `requirements` has:

- `id`, unique, and `text`, the requirement in words;
- `parent` (optional): the requirement it is split from, listed before it;
- `evidence` (optional): a list. Each piece has a `method` and a `ref`:
  - `certificate`: an Englib certificate file, relative to this file. **It is checked too**;
  - `test`, `analysis`, `inspection` or `demonstration`: the reference of the report, with
    a `status`: `passed`, `failed` or `open`.

**What it proves**: every requirement leads down to passing evidence: it has some itself, or it
is split into requirements that do, at every level. A failed piece of evidence or a failing
certificate refuses the whole file.

**What it does not prove**: that a test report is right, or that the evidence shows what the
requirement means. Evidence other than certificates is listed under "evidence still needed".

**Report.** On a fail, it lists the requirements not shown yet and why: `2 of 6 requirements
are not shown yet: R3 "The battery lasts 4 hours" (its test T-15 is still open); R4 "The rover
fits in a 2 m box" (no evidence)`.

Schema: [`schemas/requirements.schema.json`](../../schemas/requirements.schema.json); definitions:
`Englib/Practice/Requirements.lean`, `Englib/Cert/Practice/Requirements.lean`.
