# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 25 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `K3SatoTate.sec10_3_support` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec4_4_chebU_generating` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec4_4_det_neg` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec4_4_no_atom_sign_half` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec4_4_semicircle_probability` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec4_4_sign_density_neg` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec4_4_sign_density_pos` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec7_5_support` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec8_betti_test` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.sec8_odd_lift_trace` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_law_neg` | 11, 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_law_pos` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_mean_variance_fourth` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_moment_even_neg` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_moment_even_pos` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_moment_odd_neg` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_moment_odd_pos` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmA_trace_law_pos` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmB_measure_bound` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmB_sharp` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmB_sign_density` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmC_measure_bound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmC_sharp` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `K3SatoTate.thmC_sign_density` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
