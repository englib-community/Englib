# Testability certificates

| `kind` | Claim |
|---|---|
| `"testability"` | every fault is seen by at least one test |

A `testability` certificate lists the `faults` a system should find, and the `tests` (each
with a `name` and the faults it `sees`).

**What it proves**: every fault is seen by at least one test.

**What it does not prove**: that a test really sees what it lists. Show that with the tests
themselves, for example by causing each fault on purpose.

**Report.** On a fail, the faults no test sees: `2 of 6 faults are seen by no test: "heater
wire cut", "door switch broken"`. On a pass, the faults that no test tells apart (the same
tests see them), so a failed test does not say which one happened: `"memory error" and "clock
drift"`. That part is advice, not proved.

**Telling faults apart** (optional `"isolate": true`). The check then also proves that every
two faults are told apart: some test sees one and not the other
(`VerifiedTestability.told_apart`). So when tests fail, the pattern of failed tests points to
one fault. If two faults are seen by exactly the same tests, it refuses and names them: `some
faults cannot be told apart: ... "memory error" and "clock drift". Fix: add a test that sees one
of each group and not the others`. Even without `isolate`, a pass says when this holds, with
its proof. The check does not compare every pair of faults, so it stays fast on large tables.

Schema: [`schemas/testability.schema.json`](../../schemas/testability.schema.json); definitions:
`Englib/Practice/Testability.lean`, `Englib/Cert/Practice/Testability.lean`.
