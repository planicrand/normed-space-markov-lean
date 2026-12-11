# Exact asymptotics of Markov constants for homogeneous polynomials on real normed spaces

**Preprint v0.9.1 and its Lean 4 companion**

[Preprint (PDF)](preprint/Markov_Constants_v0.9.1.pdf) · [LaTeX](preprint/Markov_Constants_v0.9.1.tex) · [Statement-to-Lean coverage](COVERAGE.md) · [Verification summary](verification/RELEASE-VERIFIED.txt)

The companion covers all 54 numbered proved statements. The coverage ledger gives the corresponding Lean declarations. The verification covers the stated mathematical claims, not the numerical tables or comparisons with the literature, and the Lean proofs do not always follow the manuscript's proofs.

## Reproduce the verification

From this directory, with elan and Python 3 installed, use the checked-in Lean and Mathlib pins (v4.24.0):

```sh
lake exe cache get
bash verification/replay_paper.sh
python3 verification/release_gate.py
```

The reference build passed with warnings treated as errors (3,714 jobs). The axiom logs cover 501 distinct declarations; their dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound`. The coverage checker checks the status ledger; the Lean kernel and axiom audit check the compiled results. Appendix A explains the scope.
