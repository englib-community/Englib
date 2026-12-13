# Budget certificates

| `kind` | Claim |
|---|---|
| `"budget"` | mass, power or cost adds up within every allocation of a tree of subsystems |

A `budget` follows one quantity that adds up, such as mass, power or cost, over a tree of
subsystems. It gives the `quantity` (such as `"mass"`), its `unit` (such as `"kg"`) and the
`items`. Each item has:

- `name`, unique;
- `parent`: the item it belongs to (none for a top item). A parent comes before its parts;
- `own`: its own value, not counting its parts (cables, brackets, the box itself);
- `margin` (optional): a fraction added for what is not yet known (`1/5` adds 20%);
- `allocation` (optional): the most it may use;
- `total` (optional): the total the producer computed. It must match.

**What it proves**:
- every item's total (own value with margin, plus its parts) is within its allocation;
- the shares given to its parts (their allocation, or their total if they have none), plus its
  own value, fit within its allocation;
- nothing is counted twice or missed: the top totals add up to every own value with margin.

The check runs in one pass over the items, so large trees are fine.

**Report.** On a pass: the top totals and the item that uses the most of its allocation, with
the room left. On a fail: each item over its allocation, how much to cut, and its biggest part.
Example: `"power" uses 67.35 kg, more than its 60 kg (12.3% too high): cut 7.35 kg; its biggest
part is "battery" (57.75 kg)`.

Schema: [`schemas/budget.schema.json`](../../schemas/budget.schema.json); definitions:
`Englib/Practice/Budget.lean`, `Englib/Cert/Practice/Budget.lean`.
