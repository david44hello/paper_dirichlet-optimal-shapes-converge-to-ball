# Fixed-Volume Shapes Minimizing the Sum of the First N Dirichlet Eigenvalues Converge to a Ball as N Grows

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/ZJPLC.FHQNB  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25597461  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25588726

## Abstract

Let d ≥ 2 and γ ≥ 1. We prove that open sets Ω ⊂ ℝ^d of volume one that maximize the Riesz mean Tr(-Δ_Ω - λ)_-^γ = Σ_i (λ - λ_i(Ω))_+^γ of the eigenvalues λ_i(Ω) of the Dirichlet Laplacian converge to a ball as λ → ∞, in measure and up to translations. The same is true for sets that are maximizing up to an error o(λ^(γ+(d-1)/2)). This was known for convex sets and for disjoint unions of convex sets, and it was an open question for general open sets. The sets of volume one that minimize the sum of the first j eigenvalues converge to a ball in the same sense, as j → ∞. For all open sets of finite measure and λ ≥ |Ω|^(-2/d) we prove the inequality of Berezin, Li and Yau with a remainder of the optimal order λ^(γ+(d-1)/2) |Ω|^(1-1/d). This was known for γ ≥ 3/2, and it was an open question for 1 ≤ γ < 3/2. We also find two terms of the asymptotics of the supremum. The second one is a constant times the surface of the ball. For γ ≥ 3/2 the constant is the one in Weyl's law, and for 1 ≤ γ < 3/2 it is given by a cell problem. The remainder is proved also for the sum of the first j eigenvalues, and the two terms for its infimum. For the proof we write the difference to the first term of Weyl's law as the integral of a nonnegative function. For sequences with bounded surface-scaled excess, the corresponding rescaled measures have subsequential vague limits. Each such limit is at least a constant times the perimeter measure of the limiting set.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). All four main theorems (Theorems 1.1 to 1.4) and Proposition 4.1 are proved in Lean, with no step of this paper assumed. Theorem 1.1 needs no result of the literature. The others are proved given published results of others, which are named hypotheses: De Giorgi's structure theorem for sets of finite perimeter (1955) in Theorems 1.2 to 1.4 and Proposition 4.1, the isoperimetric inequality with its case of equality (De Giorgi, 1958) in Theorems 1.2 and 1.3, the two-term asymptotics of Frank and Larson (J. Reine Angew. Math. 766, 2020, and Invent. Math. 241, 2025), only for the ball, for the bound s_{γ,d} ≤ L_{γ,d-1}/4 and for part (iii) of Theorem 1.2, and the inequality of Laptev and Weidl (Acta Math. 184, 2000, Theorem 3.1) for part (iii) of Theorem 1.2 and for the second part of Theorem 1.4. The cells that define s_{γ,d} have a smooth wall and states of finite rank in Lean. The number is the one of the paper, because both satisfy part (i) of Theorem 1.2, which determines it. Lean does not compare the two. Lemmas 2.1, 3.2, 3.3 and 5.1 are proved, too, and Lemmas 2.2, 3.1 and 3.4 and formula (4.4) in the form that the proofs use. Not formalized: the last two sentences of the abstract, on the vague limits of the rescaled measures (Lean has the inequality for the total mass, Proposition 4.1), and the remarks of Section 1, among them those on the optimal order of the remainder, on quasi-open sets, on fixed sets and on the Hausdorff distance.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000295&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dirichlet-optimal-shapes-converge-to-ball/

## Contents

- `paper/dirichlet_optimal_shapes_converge_to_ball_v2.pdf`: the paper (v2, 12 pages).
- `paper/dirichlet_optimal_shapes_converge_to_ball_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:00:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 11:20:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981434** (`2026-12-24 13:33:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
