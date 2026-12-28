# Stored proofs

A proof is about a function on a **domain** (the ranges of its inputs), not about one call. So it is
searched and checked once, and stored in a file. At each call, a program then only checks that its inputs
are in the domain. This check is called the **guard**.

![Prove once, then guard each call](figures/guard.svg)

This page describes the file, for people who write a reader in another language. To *use* stored proofs, read
[other languages](other-languages.md) or [daily usage](daily-usage.md#on-your-machine-in-tests-in-service). Stored proofs
need release 0.9.5 or later.

In Python, `englib.proved` writes and reads
it, and `englib.load` reads it; see [daily usage](daily-usage.md). The schema is
[`schemas/stored-proof.schema.json`](../schemas/stored-proof.schema.json).

[The files](#the-files) · [Canonical texts](#canonical-texts) · [How to read a file](#how-to-read-a-file) ·
[The guard](#the-guard) · [Modes](#modes) · [Failures](#failures) · [Sample files](#sample-files)

## The files

A stored proof is one JSON file (UTF-8), with one or more certificates beside it, in the same folder:

```text
englib_proofs/
    pump.answer.json                     the stored proof
    pump.answer.2b5b1d515132.cert.json   its certificate
```

Commit both to your repository, with the program. Any `englib-check` can check the certificate again.

```json
{
 "englibProof": 1,
 "name": "pump.answer",
 "function": "network",
 "subject": "94803022…",
 "parts": { "network": "ab1bd4d3…", "domain": "c1a07b68…", "claim": "3aed0ed4…",
            "arithmetic": "binary32" },
 "domain": [
  { "name": "flow", "low": "0", "high": "1", "lowDouble": 0.0, "highDouble": 1.0 },
  { "name": "vibration", "low": "0", "high": "5033165/16777216",
    "lowDouble": 0.0, "highDouble": 0.30000001192092896 } ],
 "claim": { "text": "normal > alarm", "clauses": [ "-1*y[0] + 1*y[1] < 0" ] },
 "arithmetic": "binary32",
 "evidence": [ "whether the network is an accurate model is a validation question" ],
 "summary": "every input in the box gives, run in binary32 …, an output that meets the claim; …",
 "checker": { "englib": "0.9.5", "commit": null, "lean": "4.37.1" },
 "certificates": [ { "file": "pump.answer.2b5b1d515132.cert.json", "sha256": "2b5b1d51…",
                     "kind": "net-graph-deployed" } ]
}
```

| Field | Meaning |
|---|---|
| `englibProof` | the version of this format, the integer 1 |
| `name` | the name of the function, for people |
| `function` | `"network"` or `"formula"`: what was proved |
| `subject` | one SHA-256 for everything that was proved, made from `parts` |
| `parts` | a SHA-256 of the network or the formula, of the domain and of the claim, and the name of the arithmetic |
| `domain` | the range of each input, both ends included, in the order of the certificate's inputs |
| `claim` | the claim as text, and as clauses that all hold |
| `arithmetic` | `"real"` (rounding is not covered), a number format such as `"binary32"`, or `"integers"` |
| `evidence` | what the proof assumes, and must be checked by other means |
| `summary` | the checker's words, for people |
| `checker` | the version, commit and Lean version of the checker; each may be `null` |
| `certificates` | the name of each file, the SHA-256 of its bytes, and its kind |
| `networkFile` | optional: `file` and `sha256` of the model file that was read, such as an ONNX file |

All SHA-256 values are written as 64 hexadecimal digits in lower case.

## Canonical texts

These rules make the SHA-256 values the same in every language. A text is encoded in UTF-8. Every line ends
with one line feed (`\n`), also the last one. A fraction is written in lowest terms with a positive
denominator, `-4/5`, and an integer without denominator, `3`.

- **`subject`**: the four lines `key value` for the four entries of `parts`, sorted by key.
- **`parts.domain`**: a line `low high name` for each input, with `low` and `high` as in the file.
- **`parts.claim`**: a line with `claim.text`, then a line for each clause.
- **`parts.network`**, **`parts.formula`**: the canonical JSON of the network's operations (`nodes`), or of
  the formula. Canonical JSON has its keys sorted, no spaces, letters outside of ASCII as they are, and
  each number, also a number inside a text such as `"1/3"`, as a text with its fraction. A certificate with
  plain `layers` has the operations `dense`, `relu`, `dense`, …. If the certificate has a field `integers`
  or `library` (the assumed accuracy of functions such as tanh), it is an object with this field and `nodes`.

A clause is one or more comparisons joined by ` or `; at least one of them holds. A comparison is a
weighted sum of outputs `y[k]` and inputs `x[j]`, then `<=` or `<`, then a fraction:
`-1*y[0] + 1*y[1] < 0`. The numbers of outputs and inputs start at 0.

## How to read a file

Refuse the file, with an error that says that the proof is **stale**, unless all of this holds:

1. the file exists and is JSON without repeated fields, NaN or infinities;
2. `englibProof` is 1, and there are no fields other than those above;
3. `subject` and `parts.domain` agree with the canonical texts, and so does `parts.claim`;
   `parts.arithmetic` is `arithmetic`;
4. `low` and `high` are in lowest terms, no `low` is above its `high`, and the names are all different;
5. there is at least one certificate. Each `file` is a plain file name, without a folder, and the SHA-256
   of its bytes is the one given;
6. **the domain is inside the domain of each certificate, read from the certificate itself**: for a
   `robust` certificate, `inputs[i].lo` and `inputs[i].hi`; for the others, `inputLow[i]` and
   `inputHigh[i]`. A number in a certificate is a JSON number, read as the decimal that is written, or a
   text `"n/d"` (the older form `{"num", "den"}` is not allowed in a stored proof). The number of inputs is the
   same;
7. the arithmetic of each certificate is the one given: `format` (in `float` for `relu-deployed`),
   `"integers"` if it has that field, and else `"real"`.

The kinds are `robust`, `relu-bounds`, `relu-float-bounds`, `relu-proof`, `relu-deployed`,
`net-graph-bounds`, `net-graph-float-bounds`, `net-graph-proof` and `net-graph-deployed`.

Rule 6 is the important one. A file that was edited to allow more inputs, with new SHA-256 values that
agree, still does not agree with its certificate. A certificate that was edited no longer passes the
checker. The Python reader also compares the network and the clauses with those of the certificate. A reader
in another language may leave this out, and then says so.

A program can also know which `subject` it expects, and refuse another one.

## The guard

A call is covered when `low ≤ x ≤ high` for each input, **compared exactly**. NaN and infinities are never
inside. With exact fractions in the language, compare with them. Without, use the two doubles:

- `lowDouble` is the least double at or above `low`, and `highDouble` the greatest double at or below
  `high`. So for a double `x`, `lowDouble <= x && x <= highDouble` is *the same* as the exact comparison;
- a `float` (binary32) or a smaller format is converted to a double first, which is exact. Do not convert
  the ends to `float`: that would move them;
- write the test so that NaN fails it: `if (!(lowDouble <= x && x <= highDouble)) refuse`.

A reader must not trust the two doubles without a look, because no SHA-256 covers them. With big integers,
compare them exactly with `low` and `high`. Without, calculate `d = n / m` in double from the text `n/m`,
and refuse the file unless `d` is finite and `|lowDouble − d| ≤ 2⁻⁵⁰ |d|` (each of the three roundings, and
the step to the next double, is at most `2⁻⁵³ |d|` or `2⁻⁵² |d|`), and the same for `high`. Then an edited
file can move an end by a relative `2⁻⁵⁰` at most, and an honest one is compared exactly. This holds unless
`|d|` is below `2⁻⁹⁶⁰` and not 0; refuse such a file.

**Round first, then compare.** If the program rounds its input before it uses it, for example from double to
binary32, the guard must look at the *rounded* number: this is the one that the network reads. The writer has
widened the ranges so that the ends that a person wrote are inside after this rounding. This is why the
range up to 0.3 ends at 5033165/16777216 above: it is the binary32 number for 0.3.

## Modes

| Mode | A stored proof that is missing or stale | The checker |
|---|---|---|
| `auto` | is searched again, checked and stored | runs after each search |
| `stored` | is an error | does not run |
| `check` | is an error | runs again on the certificates |

A program chooses the mode by an argument, else by the environment variable `ENGLIB_MODE`, else it is `auto`.
A language without a search has the modes `stored` and `check` only. There, with no argument and no
`ENGLIB_MODE`, or with `auto`, the mode is `check`: a file is trusted only when the user asks for it.

**What is trusted in the mode `stored`?** The file and the certificate, as they are in your repository. Nobody
has checked the certificate again on this machine. A person who changes both the certificate and its SHA-256
is not noticed. So let your continuous integration run in the mode `check`, or run
`englib-check englib_proofs/*.cert.json` there.

## Failures

They are told apart, by an exception or by what the language has in place of it:

| Failure | Meaning |
|---|---|
| `Disproved` | the claim is false, with a counterexample |
| `NotProven` | the search or the checker did not succeed; the claim may be true. `Disproved` is one of these |
| `OutsideProof` | this call is not covered: an input outside of the domain, or NaN |
| `StaleProof` | the stored proof cannot be used; nothing was decided |
| `CheckerMissing` | the checker is missing or gave no clear answer; nothing was decided |

None of them may be ignored by default.

## Sample files

[`examples/stored-proofs`](../examples/stored-proofs) has two proofs, of a network and of a design formula, and
files that must be refused: an edited domain, a changed certificate, a certificate about something else, a
damaged file, and more. `cases.json` lists them:

- `file` and `read`: whether a reader must take the file, and `why`;
- `subject`, if present: the subject that the program expects;
- `calls`: `inputs` and whether they are `inside`. The texts `"NaN"`, `"Infinity"` and `"-Infinity"` stand for
  these numbers. The others are doubles.

`refuse_other_network.json` and `refuse_claim_stronger.json` can only be refused by a reader that compares the
network and the clauses with the certificate. They have `"optional": true`.
