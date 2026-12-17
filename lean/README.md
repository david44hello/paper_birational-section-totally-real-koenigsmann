# Lean proofs: steps of the proofs of the birational section conjecture over totally real fields and Koenigsmann's Galois characterization conjecture

This folder proves in Lean 4 selected steps of the paper's proofs, stated with Lean's mathematical library: the uniqueness of the place in Theorem C, the divisibility of its value group and its henselianity, from the hypothesis of Theorem C that restriction of absolute Galois groups is an isomorphism; the explicit algebra of Section 3 (the quaternion order, the residue values, the rational interpolation, the cubic discriminants and invariants, and the invariants and discriminants of the binary sextics); the order computation in Lemma 2.1, the substitution of Section 4.3, the Frobenius inversion of Section 5.2 and the interpolation step of Lemma 7.2; the Minkowski bound and the common representative of Section 9.1; the simultaneous rationality of Section 9.2 from the norm identity (17); and the absence of ramification in the proof of Theorem B. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. Theorems A and B themselves, and the existence of the place in Theorem C, are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 32 distinct declarations across 32 mapped rows (24 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
