# Birational Section and Koenigsmann Conjectures Proved over Every Totally Real Number Field

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/BSQUU.CAHTQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25562913  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25320654  
**Hexagon:** https://hexagonmath.org/2612.03350  

## Summary

We prove the birational section conjecture over every totally real number field `F`: for every smooth projective geometrically connected curve over `F`, every continuous section of the absolute Galois sequence of its function field lies in the decomposition group of a unique rational point. More generally, we prove Koenigsmann's Galois characterization conjecture for every totally real number field `F` (including `ℚ`): a field has absolute Galois group isomorphic to `G_F` if and only if it admits a possibly trivial henselian valuation with divisible value group and residue field isomorphic to `F`, with no finite generation hypothesis.

## Repository Contents

- `paper/birational_section_totally_real_koenigsmann_v2.pdf` — Frozen `v2` manuscript PDF (22 pages).
- `paper/birational_section_totally_real_koenigsmann_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_birational-section-totally-real-koenigsmann/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_birational-section-totally-real-koenigsmann/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_birational-section-totally-real-koenigsmann/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 28 of 32 checked statements are proved unconditionally (henselianity, power-class surjectivity, value-group divisibility, and uniqueness of a given place from the restriction hypothesis of Theorem C, the explicit quaternion, interpolant, discriminant, and invariant calculations of Section 3, and elementary algebraic steps in Sections 2, 4, 5, 7, 9, and 10 including the value-group step in Theorem B and the identity-place consistency witness), and 4 (standalone divisibility and uniqueness lemmas for Theorem C, the common-representative lemma in Section 9.1, and simultaneous rationality in Section 9.2) are proved from power-class surjectivity hypotheses, the valuation data of Section 9.1, and norm identity 17, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, existence of the place in Theorem C, Galois theory of henselian valued fields, potential automorphy, Shimura curves, abelian varieties, Serre–Tate theory, and the unformalized derivations of Sections 2–9 are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:34:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
