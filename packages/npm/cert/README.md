# @englib/cert

Write [Englib](https://englib-community.github.io/Englib/) certificates from TypeScript or
JavaScript and check them: a certificate is a plain object whose quantities are exact fractions,
and the checker accepts it with a theorem proved in Lean or says what is wrong. The compiled
checker comes with `@englib/check`, an optional dependency installed with this package.

```js
import { check, q } from "@englib/cert";

const result = check({
  kind: "noise-dose", country: "US", law: "29-cfr-1910-95",
  periods: [{ level: 90, hours: 4 }, { level: 95.5, hours: q(5, 3) }],
});
console.log(result.ok, result.verdict);   // true complies
```

Every number is read exactly: `0.1` as 1/10 (the decimal JavaScript writes), and `q(n, d)` as the
fraction n/d, written `"n/d"`; nothing is rounded. `check` runs, in this order, the
container image given (or `ENGLIB_IMAGE`), the program in `ENGLIB_CHECK`,
`ENGLIB_HOME/scripts/englib-check`, the program of `@englib/check`, and `englib-check` on the
PATH. Each certificate kind has its page in `docs/kinds/` of the
[repository](https://github.com/englib-community/Englib).

A proved certificate means the stated model and data meet the check of its kind, not that a real
object is safe: see DISCLAIMER.md in the repository.
