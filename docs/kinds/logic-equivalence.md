# Logic-equivalence certificates

| `kind` | Claim |
|---|---|
| `"logic-equivalence"` | two netlists give the same outputs and the same next state, for every input and every state |

A `logic-equivalence` certificate says that two netlists do the same thing: the same outputs
and the same next state, for every input and every state. It is for circuits too large for a
truth table (a 16-bit adder already has 8.6 billion rows). Schema:
[`schemas/logic-equivalence.schema.json`](../../schemas/logic-equivalence.schema.json);
definitions: `Englib/Electronics/Equivalence.lean`, `Englib/Cert/Electronics/Equivalence.lean`.

- `left`, `right`: two netlists, each with the `inputs`, `outputs`, `gates` and `flipFlops`
  fields of a `logic-schematic` certificate. They must have the same inputs (same names, same
  order), the same number of outputs and the same number of flip-flops; outputs and flip-flops
  are matched in order.
- `proof`: an LRAT proof, as text, that the *miter* has no solution. The miter has one
  variable per net, clauses that say each gate does its job, and a clause that says some
  output or next-state bit differs. The checker builds it from the two netlists, so the
  proof must be for exactly that formula (`python/englib_cert/equivalence.py` builds the same
  one).
- `source` (optional): for the record.

The proof is checked by `Std.Tactic.BVDecide.LRAT.check`, which Lean's standard library proves
correct. The solver is not trusted. Only RUP steps are read (what CaDiCaL writes with
`--lrat`).

Inputs are matched by name. Outputs are matched by name when both netlists use the same
output names, else in their order. Flip-flops are matched by `id` when both use the same ids,
else in their order.

**After reset.** Add `depth` (a number `k`) and `stepProof`, and give each flip-flop its value
after reset (`"init": 0` or `1`). The claim is then: started from these reset values, the two
netlists give the same outputs at every clock step, for every sequence of inputs. The
flip-flops need not match, and their numbers may differ. The proof is by k-induction:
- `proof`: the outputs agree in the first `k` clock steps after reset;
- `stepProof`: from any states, `k` clock steps where the outputs agree are always followed
  by one where they agree.

The producer `logic_equivalence_certificate(left, right, depth="auto")` tries k = 1, 2, … .
If the two differ after reset, it raises `NotEquivalent` with an input sequence. If the step
does not close up to `max_depth` (states that are never reached can cause this, even when the
two do agree), it raises `StepFails`.

**Invariants.** Sometimes the step fails for every `k`, because of states that are never
reached. Example: a one-hot counter with no flip-flop on can stay "in agreement" with a binary
counter for as long as the enable input is 0, then differ. The fix is an *invariant*: facts that
are true in every state reached from reset, such as "flip-flop o0 is on only when both binary
bits are 0". Give it in `invariant`, as clauses:

```json
"invariant": [[{"side": "right", "net": "o0", "value": 0},
               {"side": "left", "net": "b0", "value": 0}]]
```

Each clause holds when at least one of its nets has its value. The checker then proves, with the
same two proofs, that at every clock step after reset the outputs agree **and** the invariant
holds (`Netlist.seq_equivalent`). A wrong invariant is refused, like a wrong proof.

The producer can look for one: `logic_equivalence_certificate(..., depth=1,
invariant={"width": 3})`. It simulates both netlists from reset, keeps the facts that held in
every state it saw (constant nets, nets equal or opposite to each other, clauses of up to
`width` flip-flop values), then uses the solver to drop the facts that a counterexample breaks
(the "Houdini" method), until both proofs go through. This search is a heuristic and is not
trusted: the checker proves what it finds. Invariants from other tools (for example IC3/PDR
model checkers) can be given the same way.

Size: every gate gives a number of clauses that grows in step with its number of inputs.
- AND, NAND, OR and NOR: `k + 1` clauses for `k` inputs.
- XOR and XNOR with 3 inputs or more: split into a chain of 2-input XORs, joined by `k - 2`
  helper variables (about `4 k` clauses). Lean proves that the helpers can always be given
  values (`Netlist.encGates_ok`), so the split changes nothing.
- MUX: 3 inputs, 8 clauses.

Speed: the proof is read by the LRAT parser that comes with Lean (compiled, text or binary
format). The gates are sorted in one pass. A pair of 512-bit adders (1025 inputs, a proof of
715 000 lines) is checked in about 20 seconds on a laptop.

Limits:
- without `depth`, flip-flops are matched one to one and every state is compared, reached or
  not;
- with `depth`, the step may not close for designs that agree only thanks to states never
  being reached. An invariant usually fixes this. The built-in search tries clauses of up to
  `width` flip-flop values; their number grows fast with the number of flip-flops, so for large
  designs an invariant from a dedicated tool (IC3/PDR) is the better source;
- reading the netlists from the designs stays under "evidence still needed", as do timing and
  electrical levels.

Example: [`logic_equivalence_adders.py`](../../examples/python/logic_equivalence_adders.py), a
16-bit ripple-carry adder against a Kogge-Stone adder. The refused versions:
- a Kogge-Stone adder with one wrong wire: the solver finds an input where they differ, so no
  certificate is made;
- the right proof put next to the wrong adder: the checker refuses it.

Example after reset:
[`logic_equivalence_counters.py`](../../examples/python/logic_equivalence_counters.py), a 4-bit
binary counter against a 4-bit Gray-code counter that shows the count in binary. Here k = 1.
The refused versions:
- the Gray counter with one flip-flop reset to 1: the solver finds an input where the two
  differ, so no certificate is made;
- the right proofs with a wrong reset value written in the certificate: the checker refuses it.
