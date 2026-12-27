# Flow-network-balance certificates

| `kind` | Claim |
|---|---|
| `"flow-network-balance"` | the design flows of a P&ID or duct diagram balance at every part |

A `flow-network-balance` certificate lists the parts and lines of a P&ID (piping and
instrumentation diagram) or an HVAC duct diagram, with the design flows, as exported from the
drawing or model. The checker never sees the drawing. Schema:
[`schemas/flow-network-balance.schema.json`](../../schemas/flow-network-balance.schema.json);
definitions: `Englib/Core/FlowNetwork/Balance.lean`, `Englib/Cert/Core/FlowNetwork/Balance.lean`.

- `nodes`: `{id, type}`. `type` is one of:
  - `source` or `sink`, with the `flow` it gives or takes;
  - `junction`;
  - `vessel`, with its `reliefLoad` from the relief study (optional);
  - `relief`: a safety valve or bursting disc, with its relieving `capacity`;
  - `disposal`: a flare or a vent.
- `lines`: `{id, from, to, flow}`, drawn in the direction of flow. Optional fields:
  - `capacity`;
  - `"isolation": true` for a line with a valve that can be closed. A valve locked or sealed
    open does not count.
- `unit`, `source` (optional): for the record only. Use one unit for every flow.

**What the checker tests**, exactly, with fractions:
- at every part, flow out minus flow in equals what the part gives: plus for a source, minus
  for a sink, zero for the rest;
- every flow is at least zero (it goes the drawn way), and at most its line's capacity;
- for every vessel, the lines with no isolation valve, followed in their drawn direction,
  lead to at least one relief device, and from it on to a disposal place. The capacities of all such devices add up to at
  least the vessel's relief load.

**What it proves**:
- balance at every part (`balance`), so the sources give exactly what the sinks take
  (`total`, from `Core.FlowNetwork`);
- flows within the lines (`within`);
- a relief path for every vessel (`relief_path`) and enough relief capacity (`relief_capacity`).

**Not checked**:
- that the diagram was read correctly (the extraction step);
- the flows themselves (they come from a process or air-flow calculation);
- the relief loads and capacities (they come from the relief study);
- anything but steady state: nothing builds up in a vessel;
- volume flows when the density changes (use mass flows then).

No standard (for example ISO 4126 or API 520/521) is quoted or checked.

The Python producers are `flow_network_certificate` and `flow_network_from_csv` (an equipment
list and a line list). Example: [`flow_network_plant.py`](../../examples/python/flow_network_plant.py),
a separator with two safety valves, and an air-handling unit with four air terminals. The
refused versions:
- a separator that does not balance;
- block valves under the safety valves;
- the line to the flare drawn the wrong way;
- a single safety valve, too small for the relief load;
- a line drawn backwards;
- a feed line too small;
- a duct diagram that does not balance.

**Inputs refused**: a diagram with no part.
