# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 24.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SectionConjecture.fplace_exists` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.lemma_2_1_order` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.lemma_3_1_quaternion` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.lemma_7_2_interpolation` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_1_residue_arithmetic` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_2_interpolant_exists` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_2_norm_identity` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_2_obstruction` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_2_pole` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_2_values` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_3_cubic_discr` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_3_j_invariants` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_4_G_discr` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_4_G_invariants` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_4_comparison_81_64` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_4_discr_comparison` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_4_even_discr` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_4_first_comparison` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec3_4_normalization` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec4_3_substitution` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec5_2_frobenius_inverts` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec9_1_common_representative` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec9_1_minkowski_bound` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec9_1_two_inert` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.sec9_2_simultaneous_rationality` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.thmB_no_ramification` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.thmC_divisible` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.thmC_divisible_of_restriction` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.thmC_henselian_of_restriction` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.thmC_power_classes` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.thmC_uniqueness` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SectionConjecture.thmC_uniqueness_of_restriction` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
