# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the explicit laws, moments and sign bounds of Theorems A, B and C, and the trace computations of Section 8. Each theorem that concerns primes takes the paper's analytic input (the vanishing of prime means of characters, or moment identities) and the Weil bound as explicit hypotheses, and proves the paper's deduction from them. The arithmetic and automorphic theory that supplies this input (étale cohomology, Galois representations, potential automorphy, automorphic L-functions) is not formalized.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The definitions are in [K3SatoTate/Defs.lean](K3SatoTate/Defs.lean) and the statements in [K3SatoTate/Paper/Statements.lean](K3SatoTate/Paper/Statements.lean).

## The setting in Lean

- `semicircle` is the measure μ with density √(4 − x²)/(2π) on [−2, 2]. `chebU m x` is U_m(x/2), the character of the m-th symmetric power of the standard representation of SU(2) at an element of trace x.
- A statement about primes is made for an arbitrary sequence of finite samples `S n` (in the paper: the primes of norm at most n in a fixed relative class) and observations at each prime. `sampleMean` is the prime mean, `sampleProportion` the proportion of a set, `HasDensity` a natural density and `HasLowerDensityAtLeast` a lower bound for the lower natural density.
- A class of SO(4) is recorded by the traces x, y ∈ [−2, 2] of its two spin factors (up to a common sign; its trace is xy), a class on the negative component of O(4) by z = u + 1/u (eigenvalues 1, −1, u, 1/u), a unitary symplectic class in dimension four by its two reciprocal-pair traces x, y (with t = x + y, b = 1 + xy), and the oriented trace in SO(5) by 1 + x + y.

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [K3SatoTate/Paper/Statements.lean](K3SatoTate/Paper/Statements.lean) are the exact claims.

Theorem A, Section 4.4 and the table (1.4):

- `sec4_4_semicircle_probability`, `thmA_moment_even_neg`, `thmA_moment_odd_neg`: μ is a probability measure, its 2j-th moment is the Catalan number C_j and its odd moments vanish.
- `thmA_moment_even_pos`, `thmA_moment_odd_pos`: under μ ⊗ μ the 2j-th moment of xy is C_j² and its odd moments vanish.
- `thmA_mean_variance_fourth`: both laws have mean 0 and variance 1; the fourth moments are 2 (for x) and 4 (for xy).
- `sec4_4_no_atom_sign_half`: μ has no atoms and gives each sign probability 1/2; under μ ⊗ μ the set xy = 0 is null and each sign of xy has probability 1/2.
- `sec4_4_det_neg`, `sec4_4_chebU_generating`: on the negative component (4.2) is 1/(1 − zt + t²), whose coefficients are U_m(z/2).
- `thmA_law_neg`: if the traces z lie in [−2, 2], the samples are eventually nonempty and every U_m(z/2), m ≥ 1, has prime mean tending to zero, then every continuous function has prime mean tending to its integral against μ.
- `thmA_law_pos`, `thmA_trace_law_pos`: if x, y lie in [−2, 2], the samples are eventually nonempty and every U_a(x/2)U_b(y/2) with a + b even and (a, b) ≠ (0, 0) has prime mean tending to zero, then every continuous F with F(−x, −y) = F(x, y) has prime mean tending to its integral against μ ⊗ μ; in particular the trace xy has the law of a product of two independent semicircle variables.
- `sec4_4_sign_density_neg`, `sec4_4_sign_density_pos`: under the same hypotheses each sign of the trace has natural density 1/2.

Theorem B, Section 7.5:

- `sec7_5_support`: 2|t| ≤ 3 + b for x, y ∈ [−2, 2].
- `thmB_sign_density`: if x, y lie in [−2, 2] and the prime means of t, b and tb tend to 0 and those of t² and b² tend to 1, each strict sign of t has lower natural density at least (21 − 6√6)/100.
- `thmB_measure_bound`, `thmB_sharp`: every probability measure on [−2, 2]² with these five moments gives each strict sign of t mass at least (21 − 6√6)/100, and an explicit three-point measure attains this for both signs.

Theorem C, Sections 8 and 10.3:

- `sec10_3_support`: 1 + x + y ∈ [−3, 5] for x, y ∈ [−2, 2].
- `thmC_sign_density`: if the oriented traces s lie in [−3, 5] and the prime means of s and s² tend to 0 and 1, the lower natural densities of s > 0 and s < 0 are at least 1/40 and 1/24.
- `thmC_measure_bound`, `thmC_sharp`: the same bounds for every probability measure on [−3, 5] with mean 0 and second moment 1; the measure with masses 1/40, 1/24 and 14/15 at 5, −3 and 0 attains both, and each of the three points is a trace 1 + x + y.
- `sec8_betti_test`: an involution s of a five-dimensional real space whose +1-eigenspace has dimension p satisfies det(s)·tr(s) = (−1)^(p+1)(2p − 5), which is 1 for p = 2, 3 and −3 for p = 1, 4.
- `sec8_odd_lift_trace`: an involution A of ℂ⁴ with Aᵀ J A = −J for an invertible J has trace 0 and trace −2 on the exterior square, so trace 1 on the primitive five with multiplier −1 (the trace obstruction of (8.2)–(8.3)): a real conjugation of trace −3 on W has no such lift.

## Taken as given

No theorem uses an axiom beyond Lean's standard three. The following inputs appear as explicit hypotheses of the theorems that use them:

- The vanishing of the prime means of the nonconstant characters (Sections 3–4.3 for Theorem A; Section 6 for the rigid threefolds), the five mean identities of Section 7.4 (Theorem B: the means of t, b and tb tend to 0 and those of t² and b² tend to 1) and the limits 0 and 1 of the prime means of the oriented trace s and of s² (Section 10.3, Theorem C). The paper proves these from automorphic L-functions; that proof is not formalized.
- The ranges [−2, 2] and [−3, 5] of the traces: the Weil bound (P. Deligne, La conjecture de Weil I, Publ. Math. IHÉS 43 (1974), Théorème 1.6, p. 276) together with the paper's parametrization of the classes by their traces (Sections 4.1, 7.5, 10.3).
- That the samples are eventually nonempty (in the paper, by the Chebotarev density theorem).

## Not formalized

Theorems A and B as full laws (1.3), Theorems 4.1, 5.1 and 6.1, the law on the full H²(1), the geometric Picard ranks of reductions, the continuations and completed functional equations of Theorems B and C, the moments by pole orders (7.3), the five mean identities of Section 7.4, the moments of Section 10.3, the existence of the odd spin lift (Sections 8.1–8.3, Lemma 8.1), Lemmas 3.1–3.4 and 10.1. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives the reason for each.

## Where Lean takes another route

- The laws are stated directly against μ and μ ⊗ μ. Lean does not identify the Haar measure of SU(2) or SO(4) with these laws (the Weyl integration formula); the hypotheses are the vanishing means of the characters U_m(z/2) and U_a(x/2)U_b(y/2). The proof uses the three-term recurrence of U_m to reach all polynomials, the Stone–Weierstrass theorem on the compact square, and averaging with the simultaneous negative to keep only the classes of SO(4). The sign densities follow by approximating each strict sign from below by continuous ramps, using that the boundary is null.
- On the positive component the spin traces are defined up to a common sign, and the hypothesis tests only characters with a + b even. Where conjugation exchanges the two spin factors at a split prime, both orderings are counted (Section 4.3); this does not change the trace xy or the sign proportions.
- Section 7.5: instead of (7.6), (7.7) and a subsequential limit, Lean bounds each strict sign indicator from below on the support by a quadratic polynomial in t and b, and averages it against the prime samples, whose five moments converge.
- Section 10.3: instead of the step 1 ≤ 8m, Lean uses the lower bounds s(s + 3)/40 and s(s − 5)/24 of the two strict sign indicators on [−3, 5].
- `sec8_odd_lift_trace` is stated over ℂ for any invertible J; the paper's form is alternating, which the trace computation does not need. The identification of the primitive five with W (8.2) stays in the paper. The trace 1 + x + y records only the trace of a class of SO(5).

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `K3SatoTate/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and no untracked or changed files afterwards.
- `#print axioms` for each of the 24 theorems: only `propext`, `Classical.choice` and `Quot.sound` (all 24 use all three), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats nine of them.
- The Lean kernel replayed the seven modules containing declarations. The root module contains imports only.
- The export of the whole library (46,473 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. The last two are runs of the same implementation. All seven runs passed.
- `lake comparator` on the 24 theorems, standard and `--paranoid`, with NanoDa 0.4.32; the `--paranoid` run also used the bundled NanoDa and the further kernels above. Both runs ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
