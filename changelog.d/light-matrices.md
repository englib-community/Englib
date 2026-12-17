- Light checker: matrices without Mathlib.
  - New `Core.MatQ`: matrices over `Rat` as functions (the same type as Mathlib's `Matrix`), with
    rows and columns indexed by `Fin n`, `Unit` and sums such as states then inputs. It has
    products, transposes, blocks and `LDLᵀ` certificates, each proved equal to Mathlib's
    (`MatQ.mul_eq`, `MatQ.psdCert_iff`, …). `MatQ.memo` stores a matrix whose entries are read
    many times.
  - `dlti-sector` and `dlti-contraction` run without Mathlib: `Control.Sector.Defs` has the
    system and certificate over `Rat` (`LureQ`, `SectorCertQ`), proved to be the model's
    (`SectorCertQ.valid_iff`). The theorems about verified certificates are in `Meaning`.
  - `dlti-lyapunov`, `ctlti-lyapunov` and `dlti-switched-lyapunov` too: the certificates of
    `Core.Dynamics.Lyapunov` (discrete, continuous, switched) have versions over `Rat` in their
    `Defs`, proved to be the model's (`LyapunovCertQ.valid_iff` and the like).
  - `dlti-lqr`, `dlti-bounded-real`, `dlti-small-gain`, `dlti-passivity`, `ctlti-passivity`
    and the three invariant-ellipsoid kinds (discrete, continuous, switched) too, on a shared
    system over `Rat` (`DLTIQ`, in `Core.Dynamics.StateSpace.Defs`).
- Fix: `cash-flow` results had the key `"npvQ"` and the verdict `npvQ` instead of `npv` since
  the light split. `scripts/lightify.py` no longer renames inside string literals.
