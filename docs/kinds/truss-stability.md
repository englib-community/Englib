# Stability certificates

| `kind` | Claim |
|---|---|
| `"truss-stability"` | the truss carries every load (or is a mechanism) |

A stability certificate says whether a supported truss can carry **every**
nodal load (first-order statics of the pin-jointed model, exact coordinates).
Machine-readable schema:
[`schemas/truss-stability.schema.json`](../../schemas/truss-stability.schema.json);
authoritative definition: `Englib/Cert/Civil/Truss/Stability.lean`.

### Fields

| Field | Type | Meaning |
|---|---|---|
| `kind` | `"truss-stability"` | required |
| `dim`, `coords`, `supports` | as above | geometry and supports |
| `elements` | list of `{u, v}` | connectivity only (no force densities) |
| `rightInverse` | `(m + r) × (d·n)` rationals | **exactly one** of these three … |
| `mechanism` | `n × d` rationals | … |
| `assembly` | list of `n` steps | … |
| `base` | list of `d(d+1)/2` `{node, direction}` | optional, only with `assembly` |

Here `m` is the number of elements and `r` the number of distinct restrained
DOFs.

### The statics matrix

`S = [A | E]` has one row per DOF, numbered `node · d + direction`, and one
column per unknown: first the `m` force densities (element order), then the
reactions at the restrained DOFs **sorted by** `node · d + direction`. Column
`j < m` holds the forces of element `j = (u, v)` at unit force density
(`x_v − x_u` in the rows of `u`, `x_u − x_v` in the rows of `v`); a reaction
column is the unit vector of its DOF. Valid equilibrium states are exactly
the solutions of `S (q, r) = −P`.

### What is checked and what it proves

* **`rightInverse` `G`**: rows ordered like the columns of `S`, columns like
  the rows of `S`. Accepted iff `S · G = I` exactly. Proves that every load
  `P` is carried, by `q, r = G(−P)` (`Boundary.loadCarrying_of_submatrix`).
  If moreover `m + r = d·n`, the verdict is **determinate**: the equilibrium
  state is unique for every load (`Boundary.determinate_of_loadCarrying_of_count`;
  over a field, determinate ⇔ carries every load ∧ `m + r = d·n`). Otherwise
  the verdict is **stable** (stable and statically indeterminate, i.e. with
  redundancy).
* **`mechanism` `u`**: displacement of each node. Accepted iff `u ≠ 0`, `u`
  vanishes at every restrained DOF, and no element lengthens to first order:
  `⟨x_v − x_u, u_v − u_u⟩ = 0`. Proves (by virtual work) that some load cannot
  be carried at all (`Boundary.not_loadCarrying_of_mechanism`).

* **`assembly`**: one step per node, in placement order:
  `{"node": v, "constraints": [c₁, …, c_d]}` where each `c` is
  `{"element": j}` (a member joining `v` to a node placed **earlier**) or
  `{"direction": k}` (a fixed direction of `v`). The checker builds the
  `d × d` matrix of constraint directions of each node (member direction
  `x_w − x_v`, or the unit vector `e_k`), inverts it itself and checks the
  inverse exactly. Two variants:
  * **from the ground** (no `base`): fixed directions are restrained
    directions. Every node is then held by supports and earlier nodes, so no
    mechanism exists (`Boundary.eq_zero_of_assembly`).
  * **with a rigid base** (`base` present): for trusses held by their
    supports only as a whole, like a simply supported Warren truss. `base`
    lists `d(d+1)/2` directions (3 in the plane, 6 in space) on which the
    rigid motions (translations, and rotations `x_l e_k − x_k e_l` for
    `k < l`) are independent; fixed directions in the assembly are the base
    directions. The checker also verifies that the rigid motions stretch no
    member and that the supports stop every rigid motion (a left inverse of
    the `r × d(d+1)/2` matrix of rigid motions at the restrained directions).
    Then every displacement that stretches no member is a rigid motion
    (`Mesh.RigidBase.Valid.eq_combination`), and the supports stop it
    (`Boundary.eq_zero_of_rigidBase`).

  Either way the verdict is **stable** or, if `m + r = d·n`, **determinate**,
  as for `rightInverse`. The certificate has `d` small integers per node
  instead of `(m + r)·d·n` rationals, and checking it is cheap. Read
  backwards, the sequence is the method of joints. It is a sufficient
  condition only: some stable trusses have no assembly sequence (they need
  Henneberg's type-II step); use `rightInverse` for those.

The two outcomes exclude each other, and for exact rational data exactly one
certificate exists (both proved: `Boundary.loadCarrying_iff_no_mechanism`).
(of `rightInverse` and `mechanism`). Compute it with
`python/englib_cert` (`stability_certificate`), which uses
`G = Sᵀ(S Sᵀ)⁻¹` or a vector of the left null space of `S`;
`assembly_certificate` searches greedily for an assembly sequence, first from
the ground, then with a rigid base.

**Limits.** This is linear, small-displacement statics of an ideal
pin-jointed model. "Stable" says nothing about strength, buckling, large
displacements, or how close the truss is to a mechanism: a nearly
singular `S` still gets a valid (huge) `G`. See [DISCLAIMER.md](../../DISCLAIMER.md).

### Error messages

| Message | Cause |
|---|---|
| `kind: expected "truss-stability"` | wrong kind |
| `give exactly one of rightInverse, mechanism, assembly` / `missing rightInverse, mechanism or assembly` | certificate field |
| `rightInverse: expected k rows ...` | shape (must be `(m + r) × (d·n)`) |
| `rightInverse: [A \| E] · G ≠ I (entry (…, …) is x, expected y)` | wrong inverse; first mismatch shown |
| `mechanism: displacement field is zero` | `u = 0` |
| `mechanism: moves a restrained DOF` | `u` not zero at a support |
| `mechanism: element j changes length` | `u` stretches element `j` |
| `assembly: expected n steps (one per node), got k` / `assembly step t: node v is placed twice` | every node must be placed exactly once |
| `assembly step t: expected d constraints, got k` / `…: give exactly one of element, direction` | step shape |
| `assembly step t (node v): the d constraints are not independent` | singular constraint matrix |
| `assembly step t (node v): constraint i is neither a member to a node placed earlier nor a restrained direction of node v` | inadmissible constraint (with `base`: "… nor a base direction") |
| `base: expected D directions (the number of rigid motions), got k` | `base` must have `d(d+1)/2` entries |
| `base: the rigid motions are not independent on the base directions` | badly chosen base |
| `supports: they do not stop every rigid motion (the truss can move as a whole)` | the supported truss is a mechanism |

Shape, mesh and support errors are as for equilibrium certificates.
