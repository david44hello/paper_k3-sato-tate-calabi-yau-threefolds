# Sato–Tate Conjecture Proved for K3 Surfaces of Picard Rank at Least 18 over the Rationals

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/AVMEC.OVXEX  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25567642  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25321945  
**Hexagon:** https://hexagonmath.org/2612.03677  

## Summary

We prove the Sato–Tate conjecture for the transcendental cohomology of every projective K3 surface over `ℚ` of geometric Picard rank at least 18 (and over totally real or CM fields `F`, as well as joint Chebotarev–Sato–Tate laws in cyclic/nilpotent towers). For rank 18 with only scalar Hodge endomorphisms we obtain Haar equidistribution of full Frobenius conjugacy classes in `SO(4)` or `O(4)`, distinguishing the two spin factors. Over totally real fields we also prove full Chebotarev–Sato–Tate for rigid Calabi–Yau threefolds, establish meromorphic continuation and sharp strict-sign density bounds `(21 − 6√6)/100` for `h^{2,1} = 1` with connected derived group `Sp_4`, and for rank-17 K3 surfaces construct an odd symplectic spin lift under the trace-one condition with sharp oriented trace sign densities `1/40` and `1/24`.

## Repository Contents

- `paper/k3_sato_tate_calabi_yau_threefolds_v2.pdf` — Frozen `v2` manuscript PDF (31 pages).
- `paper/k3_sato_tate_calabi_yau_threefolds_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_k3-sato-tate-calabi-yau-threefolds/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_k3-sato-tate-calabi-yau-threefolds/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_k3-sato-tate-calabi-yau-threefolds/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 17 of 24 checked statements are proved unconditionally (the semicircle probability mass, moments in (1.4), mean/variance/fourth moments, atom-free half-sign masses, and Chebyshev generating identities in Section 4.4, the support inequality and sharp strict-sign measure lower bound in Theorem B and Section 7.5, the support interval and sharp measure lower bounds 1/40 and 1/24 in Theorem C and Section 10.3, and the real-sign Betti test and odd-lift trace obstruction in Section 8), and 7 (the negative-component and positive-component trace laws and half-sign densities of Theorem A and Section 4.4, the strict-sign lower density bound of Theorem B, and the oriented-trace strict-sign lower density bounds of Theorem C) are proved from Deligne's Weil bounds with trace parametrization together with unformalized character-mean vanishing and limit moment identities established in Sections 3–4, 6–7.4, and 10.3 of this paper, additionally assuming eventually nonempty samples for the five Section 4.4 trace-law and sign-density statements, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The full arithmetic statements of Theorems A, B, and C, etale cohomology, Galois representations, Kuga–Satake spin lifts, potential automorphy, automorphic L-functions, Langlands–Shahidi theory, and the Tate-conjecture reduction ranks are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:50:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
