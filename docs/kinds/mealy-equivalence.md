# Mealy machines: equivalent, or conforming

| `kind` | Claim |
|---|---|
| `"mealy-equivalence"` | two Mealy machines give the same outputs on every sequence of inputs (`equivalent`), or the right one does on every sequence the left one allows (`conforms`) |

A Mealy machine reads inputs and emits one output per input: the logic of a controller, a
protocol, a piece of code seen from outside. Two machines describe the same behaviour when no
sequence of inputs tells them apart: a model and the code generated from it, a model and a
machine learned from existing code, a design before and after it was simplified. Tests try some
sequences; the certificate covers all of them.

The certificate gives the `inputs` and `outputs` (names shared by both machines), the two
machines `left` and `right` (`states`, `initial`, and `transitions`, each `from`, `input`, `to`,
`output`; at most one per state and input, and a transition not listed is not allowed), the
`claim`, and a `relation`: pairs of states, left then right. The checker verifies that the pair
of initial states is in the relation and that from every pair, on every input, both machines
emit the same output and move to a pair of the relation (for `conforms`, the left machine may
not allow the input; for `equivalent`, both must allow it or neither). One step per pair and
input: the work is linear in their product. Two machines of 20 000 states and 16 inputs each
(43 MB of JSON) check in about 7 seconds on a laptop, most of it reading the JSON.

Proved:

* `equivalent` (`Englib.Mealy.Relation.equivalent`,
  `Englib.Cert.VerifiedMealyEquivalence.equivalent`): **from their initial states, every
  sequence of inputs gives the same outputs from both machines, or is allowed by neither**.
* `conforms` (`Englib.Mealy.Relation.conforms`, `Englib.Cert.VerifiedMealyEquivalence.conforms`):
  **every sequence of inputs that the left machine allows gives the same outputs from the right
  one**. Use it with the specification on the left: the implementation may accept more.

When the machines differ, the message gives a shortest sequence of inputs that shows it, for
example `the machines differ: after the inputs [button, timer, button], the left outputs
"none", the right "wait"`. When they agree but the relation is incomplete, it names the pair and
the input that leave it.

What it does not say:

* The machines are those given: that they describe the model and the code (how they were
  generated, extracted or learned) is not checked.
* Timing, and what happens between inputs, are outside a Mealy machine.
* Machines whose states carry integers or other data are better compared as circuits, after
  reset ([`logic-equivalence`](logic-equivalence.md)), where an invariant replaces the list of
  pairs.

The Python producer `mealy_equivalence_certificate` explores the pairs of states reached from
the initial pair; if the machines disagree it raises `MachinesDiffer` with a shortest sequence of
inputs. `mealy_machine` builds a machine from a table and `mealy_run` runs one. Example:
`examples/python/mealy_crossing.py`.

Schema: [`schemas/mealy-equivalence.schema.json`](../../schemas/mealy-equivalence.schema.json);
authoritative definitions: `Englib/Core/Mealy/Defs.lean`, `Englib/Core/Mealy.lean`,
`Englib/Cert/Core/Mealy.lean`.
