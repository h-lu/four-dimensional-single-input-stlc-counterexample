# Four-dimensional scalar-input STLC counterexample

This package formalizes Theorem 1.1 of Haibo Lu’s
[paper](https://doi.org/10.5281/zenodo.25440404). One four-state polynomial
control-affine system with one bounded scalar input is small-time locally
controllable at the origin. For each prescribed positive time, finitely
switched bang-bang controls reach a neighborhood of the origin. After adding
an arbitrary positive multiple of x^(2k) to the fourth drift coordinate, the
perturbed system fails small-time local controllability, while maintaining
equality of its derivatives with the fixed system through any order N < 2k.

The [Challenge](Challenge.lean) contains exactly the statement definitions
and imports only Mathlib. The [Solution](Solution.lean) uses the unchanged
proof from the public [original formalization](https://github.com/h-lu/four-dimensional-single-input-stlc-counterexample/tree/387ce0ef99b2dd1f67a105c51deaa5082d7afc99/formalization).
See [the correspondence](https://github.com/h-lu/four-dimensional-single-input-stlc-counterexample/blob/387ce0ef99b2dd1f67a105c51deaa5082d7afc99/formalization/CORRESPONDENCE.md)
and [source and reuse notices](SOURCES.md). The package’s Apache-2.0 applies
to its first-party Lean materials, not the separately published paper.
