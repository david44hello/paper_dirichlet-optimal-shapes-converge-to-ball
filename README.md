# Frank and Larson's (2025) Conjecture Holds for Dirichlet Eigenvalue Sums: Optimal Shapes Converge to a Ball

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/ZJPLC.FHQNB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25791094  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25588726  
**Hexagon Math:** https://hexagonmath.org/2612.07153

## Abstract

Which open sets of volume one in ℝ^d, d ≥ 2, minimize the sum of the first j eigenvalues of the Dirichlet Laplacian? For j = 1 it is the ball, but for infinitely many j the ball loses. We prove that the best shapes become round again: as j → ∞, minimizing open sets converge to a ball, in measure and up to translations, and so do open sets that are minimizing up to an error smaller than the second term. The same holds at high energy for the sets that maximize a Riesz mean of the eigenvalues, for every order γ ≥ 1. This proves, for these orders, a conjecture of Frank and Larson, previously known only among convex sets and among disjoint unions of convex sets. The second term of the optimal value contains the surface area of the ball, with a constant that we identify for γ ≥ 3/2. For 1 ≤ γ < 3/2, and hence also for the sums, its value remains open. For all open sets of finite measure we also prove the inequality of Berezin, Li and Yau with a remainder of the optimal order in terms of the volume, which was an open question for 1 ≤ γ < 3/2.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/tree/main/lean (checked with Lean 4, lake comparator, nanoda 0.4.32, and con-ron); registered on Palomar: [PALOMAR-2026-12-24-000295](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000295&version=1). All four main theorems (Theorems 1.1 to 1.4) and Proposition 4.1 are proved in Lean across 5 compared statements with no custom axioms and no step of this paper assumed. Theorem 1.1 needs no result of the literature. The others are proved given four published results of others as explicit hypotheses, which Lean does not prove: De Giorgi's structure theorem for sets of finite perimeter (1955) in Theorems 1.2 to 1.4 and Proposition 4.1, the isoperimetric inequality with its case of equality (De Giorgi, 1958) in Theorems 1.2 and 1.3, the two-term asymptotics of Frank and Larson (J. Reine Angew. Math. 766, 2020, and Invent. Math. 241, 2025), only for the ball, for the bound s_{γ,d} ≤ L_{γ,d-1}/4 and for part (iii) of Theorem 1.2, and the inequality of Laptev and Weidl (Acta Math. 184, 2000, Theorem 3.1) for part (iii) of Theorem 1.2 and for the second part of Theorem 1.4. The cells that define s_{γ,d} have a smooth wall and states of finite rank in Lean. The number is the one of the paper, because both satisfy part (i) of Theorem 1.2, which determines it. Lean does not compare the two. Lemmas 2.1, 3.2, 3.3 and 5.1 are proved, too, and Lemmas 2.2, 3.1 and 3.4 and formula (4.4) in the form that the proofs use. Not formalized: the remarks of Section 1, among them those on the optimal order of the remainder, on earlier results, on fixed sets and on the Hausdorff distance, the Discussion (Section 6, including Conjecture 6.1), and Appendix B, that is the extension to quasi-open sets and the lower bound for s_{γ,d} in Proposition B.1.

Theorem numbers as in version 3 of the paper. They are the same as in versions 1 and 2.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dirichlet-optimal-shapes-converge-to-ball/

## Contents

- `paper/dirichlet_optimal_shapes_converge_to_ball_v3.pdf`: the paper (v3, 18 pages).
- `paper/dirichlet_optimal_shapes_converge_to_ball_v3.tex`: its LaTeX source.
- `paper/fig1_convergence.pdf, paper/fig2_surface_coefficient.pdf, paper/fig3_cell.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:45:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982309** (`2026-12-30 12:54:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
