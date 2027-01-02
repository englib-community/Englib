# Show HN: notes, not a text to paste

Hacker News does not allow text written or polished by an AI in comments, and the Lean Zulip
removes messages that look written by one. So this page holds only facts to check. The title, the
post and every answer must be in your own words.

## Facts

- A program computes a result; it writes a JSON certificate with exact fractions; a checker
  proved in Lean 4 accepts it or says what is wrong. The program that computed is never trusted.
- `englib-check` is a native program of a few MB that needs neither Lean nor Mathlib.
- `pip install "englib-cert[numpy,check]"`.
- A demonstration to show: `benchmarks/solver-results/`. Eight programs solve one heat problem,
  each runs without a warning, and the checker proves which reported numbers are off. Read its
  "Limits" section: the mistakes were chosen by the authors.
- A pass is about the stated model and numbers, not about the safety of a real thing.
- Parts were written with the help of an AI model. Say so.

## Questions to have answers ready for

- Who checks that the model and the specification are the right ones? (A person.)
- Why not interval arithmetic, or a verified solver? (The checker does not depend on the solver.)
- What is in the trusted base? (`docs/architecture.md`.)
- Who reviewed the engineering content? (Answer honestly: which parts had no expert review.)
- Who uses it?

## Before posting

A repository page that shows the demonstration first; installation tried on a clean machine;
a place to ask questions; a few hours free to answer.
