# Markov constants on real normed spaces

## Preprint and Lean companion v0.9.1

[Release directory](v0.9.1/) · [Preprint (PDF)](v0.9.1/preprint/Markov_Constants_v0.9.1.pdf) · [LaTeX](v0.9.1/preprint/Markov_Constants_v0.9.1.tex) · [Statement-to-Lean coverage](v0.9.1/COVERAGE.md)

The Lean companion covers all 54 numbered proved statements in the v0.9.1 preprint. See the [reproduction instructions](v0.9.1/README.md) and [verification summary](v0.9.1/verification/RELEASE-VERIFIED.txt).

## Earlier v0.7 companion

### Sharp Markov asymptotics on real normed spaces (Lean 4)

**Preprint v0.7:** [PDF](preprint/FHKL_paper_v0.7.pdf) · [LaTeX source](preprint/FHKL_paper_v0.7.tex)

The unconditional endpoint is
`FHKL.NormMarkov.markov_asymptotic` in `FHKLNormUpper.lean`.
For an arbitrary real normed space and a fixed positive integer derivative
order `k`, the sharp constant for ordinary directional derivatives of
continuous homogeneous polynomials satisfies

```text
markovConstant X d k / (d * log d)^k → (2 * initialSlope X / π)^k.
```

Here `initialSlope X = lim_{t ↓ 0} modulus X t / t`. The extremal
problem is defined on the closed unit balls in both variables. The zero
space is allowed with the same positive-order theorem. No completeness,
finite dimensionality, attainment, or auxiliary analytic hypothesis is
assumed. The unconditional endpoint uses the following verified results:

- `FHKLNormGeometry`: both secant estimates and the limiting width.
- `FHKLNormMarkov` and `FHKLNormJets`: homogeneous polynomials as
  continuous multilinear diagonals; exact polynomial slices and derivative
  transfer.
- `FHKLNormRoots`, `FHKLNormMoving`, and `FHKLNormLower`: admissible
  homogeneous root products with moving slopes, locally uniform convergence,
  and the sharp lower jet bound.
- `FHKLNormPoisson` and `FHKLNormUpper`: uniform two-sided affine Poisson
  estimates with the signed slope difference, convergence to the limiting
  exponential envelope, and the sharp upper jet bound.

`FHKLNormConsequences` proves the vanishing-constant characterization of
uniform smoothness and the finite-dimensional norming-face formula, including
the compactness step identifying the limiting width with the face diameter.

This is the separate formalization of the v0.7 real normed-space theorem.
The earlier FHKL counterexample project remains available at
[planicrand/fhkl-harris-markov-lean](https://github.com/planicrand/fhkl-harris-markov-lean).
This repository reuses its verified scalar and complex-analytic machinery
from commit `019a49bbdf075a3bc58a29e5457559e643652fff`.

The Dini-rate refinement and the explicit smooth reflexive example are not
part of this formalization.

## Replay

The toolchain is Lean 4.24.0 and the Mathlib revision is
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true AuditNormMarkov.lean
lake env lean -DwarningAsError=true AuditCompletion.lean
```

The clean build and both axiom audits are in [verification](verification/).
