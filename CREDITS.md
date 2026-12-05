# Credits

The declarations in [COMB](COMB.lean) formalize statements selected in [GAPS.md](GAPS.md). The
mathematical sources are listed in [COMB-bib.md](COMB-bib.md) and cited in the module docstrings.

The Lean development uses Mathlib and the TauCeti revision pinned in
[lake-manifest.json](lake-manifest.json).

- Lagrange inversion uses Mathlib's compositional inverse `PowerSeries.substInvOfIsUnit`, and
  TauCeti's substitution into Laurent series `TauCeti.LaurentSeries.substAlgHom`, with its chain
  rule and the coordinate-change invariance of the residue.
  [Basic.lean](COMB/LagrangeInversion/Basic.lean)
