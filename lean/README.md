# Lean proofs: steps of the proofs of the Sato–Tate conjecture for K3 surfaces of geometric Picard rank at least eighteen over the rationals, and Frobenius laws for Calabi–Yau threefolds

This folder proves in Lean 4, with Lean's mathematical library, the explicit laws and sign bounds that the paper deduces from its analytic results. For Theorem A: the moments of the semicircle law and of the product of two independent semicircle variables (the table (1.4), fourth moments 2 and 4), the absence of an atom at zero for either trace, and the equidistribution of the traces and the relative density one half of each sign, from the vanishing of the prime means of the nonconstant characters. For Theorem B: the bound 2|t| ≤ 3 + b and a lower density of at least (21 − 6√6)/100 for each strict sign of the trace from the five moment identities, with the same bound for every probability measure with these moments on the symplectic support and its optimality. For Theorem C: lower densities of at least 1/40 and 1/24 for the positive and negative oriented trace, respectively, from the first two moments, with the same bounds for probability measures on [−3, 5] and their sharpness, and the trace computations of Section 8 behind the real sign criterion. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. The analytic inputs (the vanishing prime means, the moment identities) and the Weil bound enter as hypotheses; the automorphic and arithmetic theory behind them is not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 25 mapped rows (11 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
