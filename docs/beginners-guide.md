# Beginner's guide: add your own work

You do not need to know Lean to help. This guide starts from zero, and ends with your first contribution.

![The way of a contribution, from an idea to the library](figures/contribution.svg)

[Choose how to help](#choose-how-to-help) · [Words](#words-you-will-meet) · [1 Install](#step-1-install) ·
[2 Your first model](#step-2-your-first-model) · [3 Understand it](#step-3-understand-it) ·
[4 Add it to Englib](#step-4-add-your-model-to-englib) · [5 Go further](#step-5-go-further) ·
[If something fails](#if-something-fails)

## What Englib is, in one minute

1. An engineer writes a **rule**. Example: "the rod must not be pulled too hard".
2. Englib contains a **proof**: if the rule passes, the model gives the promised result.
3. A computer program called **Lean** checks the proof, so nobody has to trust it on faith.

A proof is about a *model*. It never says that a real object is safe: the model can be wrong, or
used in the wrong place. See the [disclaimer](../DISCLAIMER.md).

## Choose how to help

| You know | You can |
|---|---|
| Engineering | Say if a model is right, or propose a new one. An [issue](https://github.com/englib-community/Englib/issues) in plain words is enough |
| Any programming language | Write a program that produces files for the checker ([examples](../examples/README.md)) |
| Lean or mathematics | Add models and proofs |
| None of these | Try the [tutorial](tutorial.md) and report what is unclear |

Finding a wrong or misleading statement is one of the most useful things you can do.
[Open an issue](https://github.com/englib-community/Englib/issues) and say what is wrong.

The first two rows need no Lean, and no other step of this guide. The steps below add a model with its proof.

## Words you will meet

| Word | Meaning |
|---|---|
| **Lean** | The language that checks proofs |
| **Mathlib** | A big library of proved mathematics that Englib uses |
| **theorem** | A statement with a proof |
| **`structure`** | A group of named values |
| **`Prop`** | A statement that can be true or false |
| **`ℚ`** and **`ℝ`** | Exact fractions, and all real numbers |
| **certificate** | A file with a claim, and the numbers that show why it is true |
| **checker** | The program `englib-check`, which verifies certificates |
| **docstring** | The text above a definition that explains it |
| **pull request** | A proposal to change the project, on GitHub |

## Step 1. Install

Follow part B of the [installation](tutorial.md#1-install). It needs about 5 GB of downloads. Do not skip
`lake exe cache get`: without it, your computer works for hours.

## Step 2. Your first model

A rod holds a weight. The **stress** is the force divided by the area of the cut across the rod.
It must stay below an allowed value.

![A rod that holds a weight: the force, the area of the cut and the rule](figures/rod.svg)

Copy this into a new file, `Scratch.lean`, in the main folder:

<!-- The same code is in Tests/Guide.lean; scripts/check_guide.py compares them. -->
```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# A rod that holds a weight

The example of `docs/beginners-guide.md`.
-/

namespace Englib

/-- A straight rod that holds a weight, in consistent units (for example N and mm). -/
structure Rod where
  /-- Largest weight. -/
  load : ℚ
  /-- Area of the cut across the rod. -/
  area : ℚ
  /-- Largest allowed stress (force per area). -/
  allowed : ℚ

/-- The rule: the numbers make sense, and the stress is allowed. -/
def Rod.Check (r : Rod) : Prop :=
  0 < r.area ∧ r.load ≤ r.allowed * r.area

/-- Lean can decide the rule for any given rod. -/
instance Rod.decidableCheck (r : Rod) : Decidable r.Check := by
  unfold Rod.Check
  infer_instance

/-- **Every weight up to the largest one gives an allowed stress.** Simple pull only: bending,
holes, rust and repeated loads are not covered. -/
theorem Rod.stress_le {r : Rod} (h : r.Check) {weight : ℝ} (hw : weight ≤ r.load) :
    weight / r.area ≤ r.allowed := by
  have area_pos : (0 : ℝ) < r.area := by exact_mod_cast h.1
  have strong : (r.load : ℝ) ≤ r.allowed * r.area := by exact_mod_cast h.2
  rw [div_le_iff₀ area_pos]
  exact hw.trans strong

/-- A good rod is accepted, and one that is too thin is refused. -/
example : (⟨1000, 20, 60⟩ : Rod).Check ∧ ¬ (⟨1000, 10, 60⟩ : Rod).Check := by
  decide +kernel

end Englib
```

Check it:

```bash
lake env lean Scratch.lean
```

**Nothing is printed: every line is proved.** Now break it: change `20` to `10` in the last example,
and run it again. Lean refuses.

## Step 3. Understand it

| Part | What it does |
|---|---|
| `structure Rod` | The data: exact fractions, so no rounding |
| `Rod.Check` | The rule |
| `Rod.decidableCheck` | Lets Lean answer yes or no for given numbers |
| `Rod.stress_le` | The promise, for **every** real weight up to the largest |
| `example` | A test: one good rod, one bad rod |

Inside the proof: `have` adds a small fact, `exact_mod_cast` moves a fact from fractions to real
numbers, `rw` rewrites the goal, and `exact` gives the final reason.

Three habits make a model useful:

- **Say what it does not cover.** See "simple pull only" above.
- **Let the user give the numbers.** Here `allowed` is chosen by the user, not hidden in the code.
- **Test a bad case.** A rule that accepts everything proves nothing.

## Step 4. Add your model to Englib

1. Make your own copy of the project (a *fork*) on GitHub, and a new branch.
2. Choose the folder of your field with [this list](organization.md).
3. Put your model in a new file, with the standard header ([rules](../CONTRIBUTING.md)).
   Copy the layout of a nearby file, such as `Englib/Mechanical/Pressure/ThinVessel.lean`.
   Files in `Englib/` are *modules*: they start with `module`, and their imports read
   `public import`. `python3 scripts/to_modules.py` with your file's path adds these lines.
4. Move the `example` to a test file of its own topic in `Tests/` (or a new one).
5. Give your module's docstring two last sections. `## Summary` says what it contains and what it proves: this becomes
   its row in [`docs/fields/`](fields/core.md). `## Field` gives the number of its field, from the
   [classification](classification.md). Add a note in [`changelog.d/`](../changelog.d/README.md).
6. Run:

```bash
python3 scripts/regen.py        # adds your file to all the lists
scripts/check_fast.sh           # the quick checks: folders, documents, Python
lake build --wfail
lake test
lake env lean scripts/Lint.lean
```

7. Save with `git commit -s`. The `-s` says that you have the right to share your work.
8. Open a pull request. The project's computers run the checks again.

A draft is welcome: you can ask for help before everything passes.

## Step 5. Go further

- **Only valid in a tested range?** Use `Core.Validity`: outside the tests, it refuses. Example:
  `Englib/FluidThermal/Fluid/Pump.lean`.
- **A law or a standard?** Give the issuer, edition, clause and country. Never write a rule from
  memory, and do not copy the text of a standard. Example:
  `Englib/Resources/Nuclear/CoreCooling.lean`.
- **Check results of other programs?** Add a kind of certificate. `python3 scripts/new_kind.py OLD-KIND NEW-KIND Field.Module`
  copies a similar one into new files, and [methods](methods.md) helps you to choose it. Example:
  `Englib/Cert/Civil/Beam/Design.lean`.

## If something fails

| Message or problem | Try |
|---|---|
| The build takes hours | Stop it, then run `lake exe cache get` |
| `unknown identifier` | An import is missing, or a name is misspelt |
| `unsolved goals` | The proof is not finished: the message shows what is left |
| `linter` warning | Fix the style: long line, missing description, unused name |
| a file is `stale` or out of date | Run `python3 scripts/regen.py` |

To find facts already proved, search [Loogle](https://loogle.lean-lang.org) or the
[list of everything in Englib](https://englib-community.github.io/Englib/docs/).

To learn Lean itself: the [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4)
is a good start, then
[Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/).
