# What to read

This folder proves in Lean 4 selected steps of the proofs of Theorems A, B and C, stated with Lean's mathematical library (Mathlib). Theorems A and B themselves, and the existence of the place in Theorem C, are not formalized: they rest on the birational and henselian theory of absolute Galois groups of fields, p-adically closed fields, potential automorphy, Hilbert modular forms, Shimura curves and abelian varieties, which are not in Lean's library. The uniqueness of the place in Theorem C, the divisibility of its value group and its henselianity are proved from the hypothesis of Theorem C.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The definitions are in [SectionConjecture/Defs.lean](SectionConjecture/Defs.lean) and the statements in [SectionConjecture/Paper/Statements.lean](SectionConjecture/Paper/Statements.lean).

## Proved

Each summary below inherits every hypothesis of its Lean theorem; the statements in [SectionConjecture/Paper/Statements.lean](SectionConjecture/Paper/Statements.lean) are the exact claims. Here `b² = −19`, `K = ℚ(b)`, and `r` stands for `√2`.

§2:

- `lemma_2_1_order` (Lemma 2.1, its proof): for a prime p and m ≥ 2, the order of p modulo p^m − 1 is m.

§3, the real multiplication family:

- `lemma_3_1_quaternion` (Lemma 3.1, its proof): in (2, −3)_ℚ with μ = 2j_B + ij_B, i anticommutes with μ, so the involution a ↦ μ⁻¹a*μ fixes i; μ² = −6; j_B = (2 − i)μ/2; and the sign change of i sends j_B to 3j_B + 2ij_B.
- `sec3_1_residue_arithmetic` (§3.1): the square classes of the residues: −2 at 0, −1 at ∞ and 2 at −16/27 for (−6j, −2(27j + 16)), and −2 and −1 for B_*.
- `sec3_2_interpolant_exists`, `sec3_2_norm_identity`, `sec3_2_obstruction`, `sec3_2_values`, `sec3_2_pole` (§3.2): a polynomial a with the two congruences exists; z² − 2y² = t² + 16; the obstruction becomes (2(t² + 16)/9, 2t²) and 2 is the norm of 2 + √2; for every such a, (a, y, t, z)(0) = (4, 0, 0, 4), (a, y, t, z)(b) = (−b/2, 9/4, 13b/8, 9b/8), j(0) = −16/27 and j(±b) = 81/64; t has a simple pole and j a pole of order two at 1.
- `sec3_3_cubic_discr`, `sec3_3_j_invariants` (§3.3): disc F₋₂₄ = 2¹⁴3³ and disc F₋₁₉ = 13824²; the invariants 256(B² − 3AC)³/(A² disc F) are 1728(1399 ∓ 988√2) for F₋₂₄ and its reversed cubic, and −96³ for F₋₁₉ and its reversed cubic.
- `sec3_4_first_comparison` (§3.4): for j = −16/27, s = 4√2/3 and v = 0, G is −4 times the homogenization of F₋₂₄(X²) with the variables interchanged.
- `sec3_4_normalization`, `sec3_4_G_invariants`, `sec3_4_comparison_81_64` (§3.4): the normalization check of U, R, I, J; U(G) = (1152/5)(6 − x) and the quartic R(G) on s² = x, v² = 9x − 32; at j = 81/64, U = 3132 and 1856 with ratio 27/16, the displayed coordinates of R(G)/λ and R(G′), and I = 1320240, J = −249675200 for both.
- `sec3_4_even_discr`, `sec3_4_G_discr`, `sec3_4_discr_comparison` (§3.4): Δ(F(X²)) = −64·A·D·(disc F)² for a cubic F = AZ³ + BZ² + CZ + D; Δ(G) = 2³⁹3¹²x³ on s² = x, v² = 9x − 32 where the leading coefficient −4 + 3s of G is nonzero; and at j = 81/64 the discriminants of G and G′ are −2²⁴3²⁷ and −2⁴⁴3¹², with ratio (27/16)⁵.

§4–§7:

- `sec4_3_substitution` (§4.3): h(±b) = ±b, and at each finite input y with y² + 19 ≠ 0 and 1 + c(y² + 19) ≠ 0 the value h(y) is affine in α with nonzero slope.
- `sec5_2_frobenius_inverts` (§5.2): if ζ has order three and q ≡ −1 (mod 3), then ζ^q = ζ⁻¹ ≠ ζ.
- `lemma_7_2_interpolation` (Lemma 7.2, its proof): over a local ring R, if one coordinate of π ∈ R × R is a unit and the other is not, then R[π] = R × R.

§9, the norm and the missing valuations:

- `sec9_1_minkowski_bound`, `sec9_1_two_inert` (§9.1): (2/π)√19 < 3, and X² − X + 5 has no root modulo 2.
- `sec9_1_common_representative` (§9.1): for compatible classes c_n ∈ K^×/K^{×n} whose valuations are congruent on a set S of primes to a finitely supported integral vector and whose doubled valuations vanish modulo n at the other primes, one z ∈ K^× represents every c_n.
- `sec9_2_simultaneous_rationality` (§9.2): if for every index p and all but finitely many translations a ∈ F the norm identity (17) holds for both square roots of −19, with rational coordinates independent of p, then either every coordinate is ∞ or one ξ ∈ F gives every coordinate under every embedding.

§10, the valuation and the section:

- `thmC_power_classes` (Theorem C): if F ⊂ L in characteristic zero and restriction G_L → G_F is an isomorphism, then for every n > 0 every element of L^× is a constant times an n-th power.
- `thmC_divisible_of_restriction` (Theorem C): under the same hypothesis, every value of an F-place of L is divisible by every n > 0.
- `thmC_uniqueness_of_restriction` (Theorem C): for a totally real number field F ⊂ L with restriction G_L → G_F an isomorphism, any two F-places of L with values in F ∪ {∞} take the same value at every element.
- `thmC_henselian_of_restriction` (Theorem C): if F ⊂ L in characteristic zero and restriction G_L → G_F is injective, the valuation ring of every F-place of L is a henselian local ring.
- `thmC_divisible`, `thmC_uniqueness`: the same deductions from power-class surjectivity itself (and, for uniqueness, a nonsquare in F).
- `thmB_no_ramification` (Theorem B, its proof): a divisible subgroup of a torsion-free abelian group, of which every element has a positive multiple in it, is the whole group.
- `fplace_exists`: the identity place shows that the structure of an F-place can be built (not a claim of the paper).

## Taken as given

No row assumes a cited theorem as an axiom. The following inputs appear as explicit hypotheses of the rows that use them:

- `sec9_2_simultaneous_rationality` takes the norm identity (17), which the paper derives in §§2–9.1.
- `sec9_1_common_representative` takes the valuation data of §9.1: compatibility of the classes, the congruences at the split primes and the anti-invariance at the other primes. The classes c_n themselves (by corestriction, (15)) and the local formula (16) are not formalized.
- `thmC_divisible` and `thmC_uniqueness` take power-class surjectivity, which `thmC_power_classes` proves from the hypothesis of Theorem C.

## Not formalized

Theorems A and B as stated and the existence of the place in Theorem C; Proposition 2.2 and Lemma 2.3; the moduli, Jacobians and complex multiplication of Lemma 3.1 and §3.3, the Brauer kernel and residues of §3.1, the invariant theory of binary sextics (SL₂-invariance of U, I, J and Igusa's criterion) in §3.4; Lemmas 4.1 and 4.2, the choice of primes in §4.3, Lemmas 5.1 and 5.2, Proposition 5.3, Proposition 6.1, Lemmas 7.1 and 7.2 beyond the interpolation step, §7.2 and Proposition 8.1; the classes (15), the formula (16) and local exactness in §9.1; and the proofs of Theorems A and B from Theorem C.

## Where Lean takes another route

The Lean statements quantify over all data with the stated properties, so several are more general than the printed steps. `sec3_2_values` and `sec3_2_pole` hold for every polynomial with the two congruences. `sec3_4_G_discr` is stated on the chart where the leading coefficient of G is nonzero, since Mathlib's `Polynomial.discr` is the discriminant of a polynomial; the excluded value is s = 4/3 (with either sign of v), and both printed specializations lie on the chart. `sec9_1_common_representative` uses the finiteness of the class group of K in place of class number one, and proves the finiteness of the units of the ring of integers of K from its degree and the absence of a real embedding. `sec9_2_simultaneous_rationality` compares the products of (17) on rational lines of translations and descends by amalgamating fields and pure inseparability, instead of interpolating over the rationals and Galois descent. `thmC_power_classes` takes coordinates of an n-th root in a basis of the algebraic closure of L over the algebraic closure of F, with basis elements drawn from L, instead of Kummer theory in Galois cohomology.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `SectionConjecture/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. It does not check that the statements match the paper; this guide and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) do that.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and no untracked or changed files afterwards.
- `#print axioms` for each of the 32 theorems: only `propext`, `Classical.choice` and `Quot.sound` (all 32 use all three), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats six of them.
- The Lean kernel replayed the 14 modules containing declarations. The root module contains imports only.
- The export of the whole library (60,536 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. The last two are runs of the same implementation. All seven runs passed.
- `lake comparator` on the 32 theorems, standard and `--paranoid`, with NanoDa 0.4.32; the `--paranoid` run also used the bundled NanoDa and the further kernels above. Both runs ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
