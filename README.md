# Sato–Tate Conjecture Proved for K3 Surfaces of Picard Rank at Least 18 over the Rationals

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Sato–Tate Conjecture Proved for K3 Surfaces of Picard Rank at Least 18 over the Rationals*.

## Summary

We prove the Sato–Tate conjecture for the transcendental cohomology of every projective K3 surface over `ℚ` of geometric Picard rank at least 18 (and over totally real or CM fields `F`, as well as joint Chebotarev–Sato–Tate laws in cyclic/nilpotent towers). For rank 18 with only scalar Hodge endomorphisms we obtain Haar equidistribution of full Frobenius conjugacy classes in `SO(4)` or `O(4)`, distinguishing the two spin factors. Over totally real fields we also prove full Chebotarev–Sato–Tate for rigid Calabi–Yau threefolds, establish meromorphic continuation and sharp strict-sign density bounds `(21 - 6√6)/100` for `h^{2,1} = 1` with connected derived group `Sp_4`, and for rank-17 K3 surfaces construct an odd symplectic spin lift under the trace-one condition with sharp oriented trace sign densities `1/40` and `1/24`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/k3_sato_tate_calabi_yau_threefolds_v1.pdf` | Frozen `v1` manuscript PDF (31 pages) |
| `paper/k3_sato_tate_calabi_yau_threefolds.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`K3SatoTate`, `17` unconditional `PROVED` + `7` conditional `PROVED GIVEN` = `24` mapped declarations across `10` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`17` unconditional `PROVED` + `7` conditional `PROVED GIVEN` = `24` mapped declarations, `0` custom axioms; Theorems A–C kept in paper):** Selected probability, moment, trace-law, and obstruction steps are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the moments in (1.4), the two trace laws and sign densities in Section 4.4 (given stated character means, eventually nonempty samples, and Weil bounds), the sharp strict-sign lower density bounds `(21 - 6√6)/100` (Theorem B) and `1/40`, `1/24` (Theorem C), and the Section 8 real-sign obstruction trace calculations. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
