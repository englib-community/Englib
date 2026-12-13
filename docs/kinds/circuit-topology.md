# Circuit-topology certificates

| `kind` | Claim |
|---|---|
| `"circuit-topology"` | every load of a one-line diagram is fed and protected, and no cable or device carries more than its rating for any currents within the design ones |

A `circuit-topology` certificate lists the parts and cables of an electrical one-line diagram or
wiring diagram, as exported from the drawing or model. The checker never sees the drawing.
Schema: [`schemas/circuit-topology.schema.json`](../../schemas/circuit-topology.schema.json);
definitions: `Englib/Electrical/Power/CircuitTopology.lean`,
`Englib/Cert/Electrical/Power/CircuitTopology.lean`.

- `nodes`: `{id, type}`, where `type` is `source` (a supply, transformer or generator), `bus`,
  `device` (a breaker or fuse, with its rated current `rating`, A) or `load` (with its design
  current `current`, A).
- `cables`: `{id, from, to, rating}`, with the current rating of the cable (A) for the way it is
  laid. `"open": true` marks a normally open tie, which is left out.

**What the checker tests**, exactly, with fractions:
- starting from the sources, each cable feeds one new part. A cable between two parts that are
  already fed closes a **loop**, and is refused. A part that no cable reaches is **not fed**;
- with the cables that touch a breaker or fuse cut, no load can be reached from a source
  (every load is **protected**);
- the current in each cable, taken as the sum of the design currents of all the loads it feeds,
  is at most its rating; each breaker or fuse is rated at least the current through it; and each
  cable is rated at least the nearest breaker or fuse upstream of it, so that device can
  protect it.

**What it proves**: every load is fed and protected (`fed`, `protection`). For any currents that
obey Kirchhoff's current law at every part, with each load drawing at most its design current
(as real or complex numbers, so for AC with any phase angles), every cable and device stays
within its rating (`within_ratings`). The key step: in a network with no loop, the current in a
cable is at most the sum of the loads it feeds (`Topo.Net.current_le`). With a loop, currents
can circulate, and no such bound follows from the loads.

**Not checked**: that the diagram was read correctly (the extraction step); the design currents
and the ratings (they depend on how each cable is laid); how fast a device trips on overload or
short circuit; and loops that are meant to be there (ring mains). The rule "each cable rated at
least the nearest device upstream" is a common design rule; no standard is quoted or checked
(see `references/HELP_NEEDED.md` for the standard to cite). A cable between a source and its
first device is protected by the supply, which is not checked here.

The Python producer is `circuit_topology_certificate`. `cable_currents` gives the current in
each cable, and `cables_from_topology` turns them into a `cables` certificate, so the voltage
drop is checked with the same currents. Example:
[`circuit_topology_building.py`](../../examples/python/circuit_topology_building.py): the supply of
a small workshop. The refused versions have a loop, a load before the main breaker, a thin
cable behind a big breaker, an overloaded cable, a breaker too big for its cable, and a load
with no cable.
