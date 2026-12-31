# Using englib-check as a verification tool in a safety process

Safety standards for software and electronic hardware (aviation, rail, automotive, industrial)
ask that a tool whose output is not itself checked be assessed, and for some tools qualified,
before it is used to take credit for verification. This page says what kind of tool `englib-check`
is, what Englib supplies as evidence, and what stays with you. It does not say that the tool is
qualified, and it does not replace the standard or your certification authority.

## What kind of tool it is

`englib-check` reads a certificate (a claim and its numbers) and accepts or refuses it. It
produces nothing that goes into a product: no code, no data, no configuration. The only thing it
can do wrong is to **accept a claim that is false** (and so fail to detect an error in what it
verifies). Standards usually put such a tool in their lowest class of tools: in DO-330 the tool
that cannot introduce an error in the output of the life cycle but may fail to detect one (the
lowest of its five levels, TQL-5; section 3.1 and the assessment of section 4), and in IEC 61508-3
the offline support tool for test or verification (class T2, clause 7.4.4 of the 2010 edition). Which
class and which level apply to **your** use is your assessment, made with your authority; the
class is decided by how you use the tool in your life cycle, not by the tool.

The tool is not trusted for the answer to be right in the way a solver is: the solver that
produced the certificate is never trusted. What you trust is the small checker, and the
statements it checks. Each verdict names the Lean function and the type, with its theorems, that it
rests on (`--report`: `verifier`, `guarantee`).

## What Englib supplies

1. **Tool operational requirements, at the tool level.** The twelve requirements of the table
   below. They describe what a user may rely on when running the tool.
2. **Operational requirements, per kind.** For each kind of certificate, the claim it checks
   (`docs/kinds/<kind>.md`), the schema of its input (`schemas/`), and the class of the claim
   (`docs/validation.md`: a proof, a law, an empirical formula, a compliance check, a validated
   model).
3. **Requirements-based tests.** For each kind, accepted and refused examples
   (`examples/certificates/valid_*` and `invalid_*`), each with its expected answer.
4. **A run in your environment.** `scripts/qualification.py` runs the tool-level tests and every
   example with the program you will use, and writes the identity of the program (version,
   SHA-256, platform) with each result. Evidence from the environment where the tool is used is
   what standards ask for: run it there.
5. **A comparison with an earlier run** (`--compare`), to see what a new version changed: each
   new version of a tool needs its own evidence.
6. **The gaps, stated:** kinds that have no accepted or no refused example are listed in the
   report.

```bash
python3 scripts/qualification.py --checker englib-check --out qual-0.9.9
python3 scripts/qualification.py --checker englib-check --out qual-next \
    --compare qual-0.9.9/qualification-report.json
```

The examples are in the repository (`examples/certificates/`), and the script needs the
checkout; the archives and wheels contain the program only.

### Tool-level requirements

| Id | A user may rely on |
|---|---|
| TR-1 | a valid certificate is accepted: exit status 0, a line starting `OK` |
| TR-2 | a certificate whose claim is false is refused: exit status 1, a line starting `FAIL` |
| TR-3 | a file that cannot be read gives exit status 2 |
| TR-4 | a misspelt field is refused, naming it (it is never ignored) |
| TR-5 | an unknown kind is refused |
| TR-6 | malformed or empty JSON is refused, and every file gets an answer |
| TR-7 | `--report` gives the SHA-256 of the certificate file |
| TR-8 | `--report` gives the version of the tool, the one `--version` gives |
| TR-9 | `--report` names the function and the type that the verdict rests on |
| TR-10 | the same files give the same answers on a second run |
| TR-11 | a value outside the tests of a `validity` block is refused ([validation](validation.md)) |
| TR-12 | no argument gives exit status 2 and a help text |

## What stays with you

* The **assessment** of the tool in your life cycle, the qualification plan, and the agreement of
  your authority on the level.
* The **representativeness of the environment**: the report is evidence for the machine where
  you ran it.
* That the **model** in the certificate is the right one for your system, and that the numbers
  are the real ones. The checker proves a statement about the data of the certificate (see
  [architecture](architecture.md), "what is trusted"); the `evidenceNeeded` of each verdict lists
  what still has to be shown by other means.
* For formal verification used in place of a test, that the **conditions** of your standard for
  such a replacement are met (for example, that a property shown for a model or for the source
  holds for what runs). Englib does not show this.
* The **accomplishment summary** and the configuration index of your project: the report gives the
  identity of the program (version and SHA-256, and the SHA-256 of each certificate); the archives of
  each release have their own `.sha256` files.

## Known limits of this evidence

* An example that is accepted shows that the tool accepts that example. It does not show that the
  tool accepts no false claim: that is what the theorems of each kind say, and what the weekly
  replay with other proof checkers checks.
* The tool-level tests are black-box tests of the program. Structural coverage of the checker is
  not part of this evidence.
* The tests run on one platform at a time. Run them on each platform you use.
