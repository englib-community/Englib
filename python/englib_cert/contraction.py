"""Producer of ``dlti-contraction`` certificates: any two motions of a Lur'e system whose
nonlinearities have slopes within bounds approach each other."""

from __future__ import annotations

from .control import sector_certificate

__all__ = ["contraction_certificate"]


def contraction_certificate(A, B, C, slopes, P=None, tau=None) -> dict:
    """A ``dlti-contraction`` certificate for ``x[k+1] = A x + B φ(C x) + d[k]``: any two
    motions with the same input ``d`` approach each other, for every nonlinearity whose slopes
    lie in ``slopes`` (``(aᵢ, bᵢ)`` per channel; a saturation has slopes in ``(0, 1)``).

    The certificate is a sector certificate for the same bounds (``sector_certificate``, which
    searches for ``P`` and ``tau`` unless given); only the claim differs, and with it the
    evidence needed: bounds on the slopes, not only on the values. Raises ``ValueError`` when
    none is found."""
    c = sector_certificate(A, B, C, slopes, P=P, tau=tau)
    c["kind"] = "dlti-contraction"
    return c
