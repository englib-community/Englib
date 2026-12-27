# @englib/cert

Write [Englib](https://englib-community.github.io/Englib/) certificates from TypeScript or
JavaScript and check them: a certificate is a plain object whose quantities are exact fractions,
and the checker accepts it with a theorem proved in Lean or says what is wrong. The compiled
checker comes with `@englib/check`, an optional dependency installed with this package.

```js
import { assertProved, q } from "@englib/cert";

const result = assertProved({                // or throws NotProvenError
  kind: "noise-dose", country: "US", law: "29-cfr-1910-95",
  periods: [{ level: 90, hours: 4 }, { level: 94.5, hours: q(5, 3) }],
});
console.log(result.verdict);                 // complies
```

`check(certificate)` gives the answer instead, also when it is no: `ok`, `verdict` and `error`.

A proof about a function on ranges of its inputs, made once with Python and stored in a file, guards
each call:

```js
import { loadProof } from "@englib/cert";

const pump = loadProof("englib_proofs/pump.json", { inputs: ["flow", "vibration"] });
const answer = pump.guard(({ flow, vibration }) => network(flow, vibration), { float32: true });
answer({ flow: 0.5, vibration: 0.2 });       // or throws OutsideProofError
```

`float32: true` rounds the inputs first, for a network that computes in binary32. Every failure is an
`EnglibError` with a `code`. In a test, `assertProofs("englib_proofs")` proves every stored proof of a
folder again. A program in service sets `ENGLIB_MODE=stored`, and then needs no checker.
[Other languages](https://englib-community.github.io/Englib/other-languages.html) tells the whole
story.

Every number is read exactly: `0.1` as 1/10 (the decimal JavaScript writes), and `q(n, d)` as the
fraction n/d, written `"n/d"`; nothing is rounded. `check` runs, in this order, the
container image given (or `ENGLIB_IMAGE`), the program in `ENGLIB_CHECK`,
`ENGLIB_HOME/scripts/englib-check`, the program of `@englib/check`, and `englib-check` on the
PATH. Each certificate kind has its page in `docs/kinds/` of the
[repository](https://github.com/englib-community/Englib).

A proved certificate means the stated model and data meet the check of its kind, not that a real
object is safe: see DISCLAIMER.md in the repository.
