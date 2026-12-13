# Reinforced concrete interaction certificates

| `kind` | Claim |
|---|---|
| `"rc-interaction"` | planes of strain of a reinforced concrete section, each within the strain limits, give exactly the claimed axial force and moment (points of its interaction diagram; no code rule) |

An `rc-interaction` certificate gives `concrete` (`fc`, `strainPeak`, `strainUltimate`,
`exponent`: the parabola-rectangle law `σ = fc (1 − (1 − ε/strainPeak)^exponent)` up to
`strainPeak`, then `fc`, no tension), `steel` (`fy`, `modulus`, `strainUltimate`: elastic, then
plastic at `± fy`), `layers` of concrete (`top`, `bottom`, `width`: depths from the top; a T- or
I-shape is several layers), `bars` (`depth`, `area`), `reference` (the depth about which moments
are taken) and `points`: planes of strain `ε(d) = strainTop + slope · d` (shortening positive)
with the claimed axial force `N` (compression positive) and moment `M` (positive when the top
is compressed more). Schema: [`schemas/rc-interaction.schema.json`](../../schemas/rc-interaction.schema.json);
definitions: `Englib/Civil/Concrete/Interaction.lean`,
`Englib/Cert/Civil/Concrete/Interaction.lean`.

The checker computes `N` and `M` exactly, with closed forms of the integrals of the law, and
compares; it checks that every concrete strain is at most `strainUltimate` (at the top and bottom
of each layer, hence everywhere) and every bar's strain within `± strainUltimate` of the steel.

**What it proves** (`VerifiedRCInteraction.axial_eq`, `moment_eq`, `strain_le`): each claimed
`N` is `Σ width ∫ σ(ε(d)) dd` over the layers plus the forces of the bars, and each `M` is
`Σ width ∫ σ(ε(d)) (reference − d) dd` plus the moments of the bars: integrals over the real
numbers, proved equal to the closed forms (fundamental theorem of calculus with one-sided
derivatives at the law's kinks, then a change of variables). Evidence: the laws and their
numbers (from a code or tests), plane sections, no slip of the bars, no tension in the concrete;
the concrete where the bars are is not subtracted; a code's rules on the planes of strain (for
example in uniform compression) are not applied.

**Messages** give the exact value: `points[0]: N: the certificate says 816000, but this plane of
strain gives exactly 5780000/7 (about 825714.285714)`; `points[0]: the concrete strain at the top
of layers[0] is 0.0042, above strainUltimate 0.0035`.
