# Failure of finite-jet determination for a scalar-input system in dimension four

[![Lean verification](https://github.com/h-lu/four-dimensional-single-input-stlc-counterexample/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/four-dimensional-single-input-stlc-counterexample/actions/workflows/lean.yml)

**Haibo Lu · Shanghai Institute of Technology · 20 December 2026**

[Paper (PDF)](output/pdf/scalar-stlc.pdf) · [LaTeX source](scalar-stlc.tex) · [Reproduction ZIP](output/stlc4-scalar-finite-jet.zip) · [Reproduction instructions](REPRODUCE.md) · [Lean proof](formalization/ScalarSTLC.lean)

**Palomar:** [PALOMAR-2026-12-23-000041 (v1) — Lean-verified registration of Theorem 1.1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000041&version=1).

## The problem and the result

Can finitely many Taylor coefficients at an equilibrium determine whether a nonlinear system can reach every sufficiently nearby state in arbitrarily short time? **The answer is no, even for one scalar input in dimension four.**

**Theorem 1.1.** A fixed polynomial system with one measurable input in `[-1, 1]` reaches a full neighborhood of the origin in every prescribed positive time, using only finitely many constant pieces at the two input endpoints. Adding a positive multiple of a single higher-degree monomial to the fourth component of its drift rules out the negative fourth axis at sufficiently short times for every admissible measurable input. The degree of that monomial can be chosen to leave any prescribed finite Taylor jet unchanged.

The paper also gives two-sided asymptotics for the centered reachable inradius and shows how the minimum number of control pieces changes when intermediate input values are allowed. This is the single-input result, separate from the [earlier two-input construction](https://github.com/h-lu/four-dimensional-stlc-counterexample).

## Lean verification

The entry points `ScalarSTLC.theorem_1_1` and `ScalarSTLC.finite_jet_counterexample` verify exact-time neighborhood reachability, the all-measurable-control exclusion, and equality of the prescribed Taylor jets. [Paper-to-Lean correspondence](formalization/CORRESPONDENCE.md) maps the statements to the manuscript.

The badge links to a single GitHub Actions workflow that runs a clean build with the pinned Lean and Mathlib versions, checks theorem statements and their transitive axiom dependencies, and replays the proof with the Lean kernel. The accepted standard axioms are `propext`, `Classical.choice`, and `Quot.sound`; no custom axioms or `sorry` are used.

```bash
cd formalization
lake exe cache get
bash check.sh
```

See the [formalization guide](formalization/README.md) for the full audit and the [reuse and license notices](formalization/SOURCES.md) for third-party Lean code.
