# Birational Section and Koenigsmann Conjectures Proved over Every Totally Real Number Field

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25320654](https://doi.org/10.5281/zenodo.25320654)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Birational Section and Koenigsmann Conjectures Proved over Every Totally Real Number Field*.

## Summary

We prove the birational section conjecture over every totally real number field `F`: for every smooth projective geometrically connected curve over `F`, every continuous section of the absolute Galois sequence of its function field lies in the decomposition group of a unique rational point. More generally, we prove Koenigsmann's Galois characterization conjecture for every totally real number field `F` (including `ℚ`): a field has absolute Galois group isomorphic to `G_F` if and only if it admits a possibly trivial henselian valuation with divisible value group and residue field isomorphic to `F`, with no finite generation hypothesis.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/birational_section_totally_real_koenigsmann_v1.pdf` | Frozen `v1` manuscript PDF (22 pages) |
| `paper/birational_section_totally_real_koenigsmann.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`SectionConjecture`, `27` unconditional `PROVED` + `4` conditional `PROVED GIVEN` + `1` non-vacuity witness = `32` mapped declarations across `17` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`27` unconditional `PROVED` + `4` conditional `PROVED GIVEN` + `1` witness = `32` mapped declarations, `0` custom axioms; Theorems A and B and existence of the place in Theorem C kept in paper):** Key algebraic steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including uniqueness, value-group divisibility, and henselianity of a given place from the hypothesis of Theorem C, the explicit algebra of Section 3, and steps in Sections 2, 4, 5, 7, 9, and 10 (with Section 9.2 assuming norm identity `(17)` and Section 9.1 common representative assuming its valuation data). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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
