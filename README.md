# Fixed-Volume Shapes Minimizing the Sum of the First N Dirichlet Eigenvalues Converge to a Ball as N Grows

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/ZJPLC.FHQNB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25588727  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25588726

## Abstract

Let d ≥ 2 and γ ≥ 1. We prove that open sets Ω ⊂ ℝ^d of volume one that maximize the Riesz mean Tr(-Δ_Ω - λ)_-^γ = Σ_i (λ - λ_i(Ω))_+^γ of the eigenvalues λ_i(Ω) of the Dirichlet Laplacian converge to a ball as λ → ∞, in measure and up to translations. The same is true for sets that are maximizing up to an error o(λ^(γ+(d-1)/2)). This was known for convex sets and for disjoint unions of convex sets, and it was an open question for general open sets. The sets of volume one that minimize the sum of the first j eigenvalues converge to a ball in the same sense, as j → ∞. For all open sets of finite measure and λ ≥ |Ω|^(-2/d) we prove the inequality of Berezin, Li and Yau with a remainder of the optimal order λ^(γ+(d-1)/2) |Ω|^(1-1/d). This was known for γ ≥ 3/2, and it was an open question for 1 ≤ γ < 3/2. We also find two terms of the asymptotics of the supremum. The second one is a constant times the surface of the ball. For γ ≥ 3/2 the constant is the one in Weyl's law, and for 1 ≤ γ < 3/2 it is given by a cell problem. The remainder is proved also for the sum of the first j eigenvalues, and the two terms for its infimum. For the proof we write the difference to the first term of Weyl's law as the integral of a nonnegative function. For sequences with bounded surface-scaled excess, the corresponding rescaled measures have subsequential vague limits. Each such limit is at least a constant times the perimeter measure of the limiting set.

## Contents

- `paper/dirichlet_optimal_shapes_converge_to_ball_v1.pdf`: the paper (v1, 12 pages).
- `paper/dirichlet_optimal_shapes_converge_to_ball_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:00:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981399** (`2026-12-24 05:59:36 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
