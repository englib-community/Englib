# Logic-arithmetic certificates

| `kind` | Claim |
|---|---|
| `"logic-arithmetic"` | a netlist computes a formula over words of bits (for example a multiplier) |

A `logic-arithmetic` certificate says that a netlist computes a formula over words of bits:
for example that the 16 outputs `p` of an 8 × 8 multiplier are the product of the inputs `a`
and `b`. No solver proof is needed: the checker proves the formula itself, by algebra
(`Netlist.Arith.arith_sound`).

```json
{ "kind": "logic-arithmetic",
  "netlist": {"inputs": ["a", "b"], "outputs": ["s", "c"],
              "gates": [{"id": "x", "type": "xor", "inputs": ["a", "b"], "output": "s"},
                        {"id": "y", "type": "and", "inputs": ["a", "b"], "output": "c"}]},
  "lhs": [{"words": [{"nets": ["s", "c"]}]}],
  "rhs": [{"words": [{"nets": ["a"]}]}, {"words": [{"nets": ["b"]}]}] }
```

- `lhs` and `rhs`: each a sum of terms. A term is an integer `coeff` (default 1) times a
  product of `words`. A word lists its nets, least significant bit first; with
  `"signed": true` it is read in two's complement.
- `modulusBits` (optional): the formula holds modulo `2^modulusBits`, for designs that keep
  only the low bits (an adder without its carry out). Left out: the formula holds exactly.
  The checker also works out the smallest and largest value of each side. If the two sides
  always differ by less than `2^modulusBits`, "equal modulo `2^modulusBits`" means "equal",
  and the report says the formula holds exactly (`Netlist.Arith.exact_of_dvd`). Example: an
  8 × 8 multiplier checked modulo `2^16` is exact, since `a · b` is at most `255²`.
- `steps` (optional): the order in which nets are replaced, with *rules*. They only make the
  check fast; they cannot make a wrong formula pass.

**When it fails**, the checker gives an input where the formula is false, the value of each
side and the wrong output bits, for example: `the formula is false when a = 1, b = 2: the
netlist gives p = 4, so the left side is 4 but the right side is 2`.

**How the check works.** Each gate is a small polynomial that is true on 0/1 values: AND is
`a·b`, XOR is `a + b − 2·a·b`, and so on. The checker starts from `left side − right side`
and replaces each gate's output by its polynomial, from the outputs back to the inputs. Each
replacement keeps the value. If the result is 0, the formula holds for every input. With a
modulus, every coefficient left must be a multiple of it.

**Rules, for speed.** Replacing gate by gate makes the polynomial grow very fast on
multipliers. A rule replaces a net by a different polynomial with the same value, for example
the sum of a full adder by `a + b + carry_in − 2·carry_out`. The checker tries every value of
the rule's `leaves` (8 values for a full adder) on the rule's `cone` of gates. A rule that
fails is refused. With one rule per adder, the carries cancel between neighbouring adders and
the polynomial stays at about `2·n²` terms for an `n`-bit multiplier. The Python producer
`logic_arithmetic_certificate(...)` finds the full and half adders by their truth tables
(`adder_steps`).

**Fast final adders.** Synthesis tools end a multiplier with a fast adder (carry look-ahead or
parallel prefix, such as Kogge-Stone). Its polynomials grow too fast for rules. A step can
instead hold an `adder` claim:

```json
{ "adder": { "a": ["x0", "x1"], "b": ["y0", "y1"], "s": ["p[2]", "p[3]"], "cout": "p[4]",
             "cone": ["…the gate outputs between a, b and s…"], "scale": 4,
             "proof": "…LRAT text…" } }
```

It says: the gates in `cone` add the words `a` and `b` (least significant bit first), giving
the sum `s` and the carry out `cout`: `s + 2^n · cout = a + b (+ cin)`. `cin` (a carry in)
and `cout` are optional. The checker copies the cone into a small netlist of its own (checking
each gate against the original), builds a ripple-carry adder of the same width, checks by
algebra that the ripple-carry adder adds, and checks the LRAT `proof` that the copy and the
ripple-carry adder give the same outputs for every input. It then subtracts `scale` times
`s + 2^n · cout − a − b − cin` from the polynomial in one step (`scale`, default 1, is the
weight of the first sum bit in the formula). Without `cout` the relation holds only modulo
`2^n`, so the formula's modulus must divide `scale · 2^n`. The Python producer finds the adder
and runs the SAT solver: `logic_arithmetic_certificate(..., steps="final-adder")`.

Speed, measured on array multipliers (AND gates and rows of adders), through the checker run
in Lean's interpreter: 16 × 16 bits (1,440 gates) in under 5 s; 32 × 32 bits (5,952 gates) in
8 s; 64 × 64 bits (24,192 gates) in 79 s. For comparison, a SAT proof that two 12 × 12
multipliers are equal took 84 s, and SAT does not reach 64 bits.

With adder claims: multipliers synthesised by Yosys (`synth -noabc`) of 8, 16 and 32 bits
(770, 1,534 and 6,277 gates) in 4, 4 and 10 s; a 32 × 32 multiplier with a carry-save array
and a Kogge-Stone final adder (6,264 gates) in 10 s. Without them, Yosys's 8-bit multiplier
did not finish in 5 minutes.

**Limits.**
- Designs that ABC has optimised gate by gate lose the shape of their adders: the producer
  does not find the final adder, and the check does not finish.
- Wide OR and XOR gates give `2^k` terms for `k` inputs.
- Reading the netlist from the design stays under "evidence still needed", as do timing and
  voltage levels.

Example: [`logic_arithmetic_multipliers.py`](../../examples/python/logic_arithmetic_multipliers.py),
an 8 × 8 array multiplier (exact) and a 16-bit ripple-carry adder (modulo `2^16`). The refused
versions:
- the multiplier with two output bits swapped in the formula;
- the multiplier with a wrong rule (carry weight 1 instead of 2): its rule check fails.

**Inputs refused**: `modulusBits` 0 (every formula holds modulo 1).
