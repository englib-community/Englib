# Integer ranges: no overflow, for every input

| `kind` | Claim |
|---|---|
| `"integer-ranges"` | an integer computation, or a loop, keeps every value within its type (or a range claimed), for every input within its range |

Code computes with integers of fixed width. When the exact result of an operation leaves its
type, the program wraps around, saturates or has undefined behaviour, depending on the language;
tests rarely reach the inputs that cause it. The certificate covers every input within its range.

The certificate gives `variables`, each with its range (a `type` such as `int16`, `uint8` or
`int12`; `low` and `high`; or the `values` of an enumeration, coded 0, 1, … in order), and
`nodes`, in order, each with a `name`, an operation `op` and its `args` (names of variables or
earlier nodes, or integers), and optionally the range it must stay within (`type`, `low` and
`high`; all given must hold). Operations:

| `op` | Value |
|---|---|
| `add`, `sub`, `mul` | `a + b`, `a - b`, `a · b` |
| `neg`, `abs` | `-a`, `|a|` |
| `min`, `max` | least, greatest of `a` and `b` |
| `div`, `rem` | `a / k` rounded toward zero, and its remainder `a - k · (a / k)`, for an integer `k > 0` (`/` and `%` of C, Rust and Java) |
| `shl`, `shr` | `a · 2ᵏ`; `a / 2ᵏ` rounded down (an arithmetic shift) |
| `clamp` | `a` saturated to `[lo, hi]` |
| `const` | the integer `value` |

The type of `intN` is `-2ᴺ⁻¹ … 2ᴺ⁻¹ - 1` (two's complement), of `uintN` `0 … 2ᴺ - 1`.

**Loops.** A variable with `next` (a node) is a state variable: its value at the next pass is
that node's value, and its range is an invariant. Its `initial` value, if given, must lie in
that range. The other variables are inputs, read anew at each pass within their ranges.

The checker evaluates an interval for every node in one pass over the nodes. Intervals can be
too wide (in `x - x`, or when a product changes sign); then a tree of splits, `split`, cuts the
ranges of the variables into pieces (`{"split": "x", "at": 0, "le": …, "gt": …}`, down to
`"leaf"`), and each piece is evaluated in turn. The work is the number of nodes times the number
of pieces: a computation of 200 000 nodes (16 MB of JSON) checks in under 4 seconds on a laptop,
most of it reading the JSON.

Proved:

* `no-overflow` (`Englib.IntRange.Program.check_sound`,
  `Englib.Cert.VerifiedIntegerRanges.no_overflow`): **for all values of the variables within
  their ranges, every node with a declared range stays in it, and every next value of a state
  variable stays in that variable's range**. The values are exact integers: a node within its
  type is computed exactly by code that uses that type.
* `loop` (`Englib.IntRange.Program.run_valid`, `Englib.Cert.VerifiedIntegerRanges.loop`): **a
  loop that starts within the ranges, reads its inputs within their ranges and updates its state
  by its nodes stays within its ranges at every pass, and every declared range holds at every
  pass**.

A refusal names a node and the interval it may reach, for example `node p may reach
-393204..393204, outside its range -32768..32767, for error = -32768..32767`. The Python
producer evaluates the nodes exactly at points of a failing piece, so that a real overflow is
reported with the inputs that cause it.

What it does not say:

* The computation is the one given: that it is the code is not checked, nor which type each
  operation computes in (the producer declares it; the integer promotions of C, for instance,
  are its responsibility).
* A refusal after splitting is not a proof of overflow: the ranges may be fine yet beyond the
  pieces given. For a loop, a range that is not an invariant is refused even if no run from the
  initial value reaches the values that break it.
* Division and remainder by a variable, bitwise operations and floating point are not covered.

The Python producer `integer_ranges_certificate` builds the tree of splits, halving the widest
variable where intervals fail; it raises `Overflow` with the values that overflow, or
`RangeUnproved` after `max_pieces` pieces. `integer_type_range` gives the range of a type.
Example: `examples/python/integer_ranges_pi.py`.

Schema: [`schemas/integer-ranges.schema.json`](../../schemas/integer-ranges.schema.json);
authoritative definitions: `Englib/Core/IntRange/Defs.lean`, `Englib/Core/IntRange.lean`,
`Englib/Cert/Core/IntRange.lean`.
