# Erlang certificates

| `kind` | Claim |
|---|---|
| `"erlang"` | enough lines: the share of blocked calls stays below a target |

An `erlang` certificate gives `traffic` (erlangs), `lines` (a whole number) and `target` (largest
share of blocked calls). Schema: [`schemas/erlang.schema.json`](../../schemas/erlang.schema.json).

**What it proves**: with these lines, or any more, the share of blocked calls (Erlang B) stays below
the target. When it fails, the checker suggests a number of lines that is enough.
