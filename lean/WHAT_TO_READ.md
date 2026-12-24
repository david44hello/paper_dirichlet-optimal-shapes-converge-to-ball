# What to read

## The short way

1. `OptimalBalls/Paper.lean` holds the four main theorems, `OptimalBalls/Lemmas.lean` and `OptimalBalls/LemmasB.lean` hold Proposition 4.1 and the lemmas with their numbers, and `OptimalBalls/Admissible.lean` holds Lemma 2.1. `RegistryChallenge.lean` has the statements of the four theorems and of Proposition 4.1 together with all definitions, in one file.
2. `OptimalBalls/Defs.lean` holds all definitions that the compared theorems use, and the four results of others that are assumed.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED`, `OTHER FORM` or `NOT FORMALIZED`) and a note on its form.

The other files hold the proofs. Their comments are short descriptions and do not always repeat each condition. What is proved is the Lean statement below the comment.

## The objects

| Paper | Lean |
| --- | --- |
| `λ_{k+1}(Ω)`, the eigenvalues of the Dirichlet Laplacian with multiplicities | `dirichletEigenvalue Ω k`, by the min-max principle on the form core `C_c^∞(Ω)` |
| `S_γ(Ω,λ)` | `rieszMean γ Ω lam`, `0` for the empty set, which has no eigenvalues |
| `L_{γ,d}`, `ρ_1`, `K_d` | `weylConst γ d`, `seaDensity d 1`, `sumConst d` |
| `Per(E)` in the sense of De Giorgi, with values in `[0,∞]` | `perimeter E` |
| the ball `B` with center `0` and volume `1` | `unitBall d` |
| `sup S_γ(Ω,λ)` and `M_j` over open sets of volume one | `supRiesz d γ lam`, `infSum d j` |
| `1_{Ω_n} → 1_E` in `L¹_loc` | `TendstoL1loc Ω E` |
| `𝒳_γ(Ω) = L_{γ,d} abs(Ω) - S_γ(Ω,1)`, the excess | `excess γ Ω` |
| cells and `s_{γ,d}` | `Cell d`, `surfaceConst γ d` |

Momenta are written as `p = 2πξ`, so that `dp/(2π)^d` is the Lebesgue measure in `ξ`. The coordinate `x_d` of the paper is the coordinate with index `0`.

An `o(...)` for a family of sets is written with `ε`: for every `ε > 0` the error is at most `ε` times the power from some point on. The convergence in measure up to translations is the limit zero of the infimum of `|Ω △ (B + y)|` over all `y`.

**Default values.** In Lean an infimum or a series that does not exist has the value `0`. For a nonempty open set of finite measure in dimension `d ≥ 1` the library proves that the eigenvalues are nonnegative and nondecreasing and tend to infinity (`eigenvalue_nonneg`, `eigenvalue_mono`, `eigenvalue_large`). So the series in `rieszMean` has only finitely many terms that are not zero for `γ > 0`.

**Cells.** The paper uses the wall profile `min(1, (-x_d)_+)`, Lipschitz functions and operators of infinite rank. The cells in Lean have a smooth wall profile and finitely many smooth functions with compact support, and the operators change with the energy `θ` by switching these functions on and off. The energy of a cell is counted from the free Fermi sea in the open set of the cell, with `θ` times the number of particles subtracted, and integrated over the energies `θ` with the measure `m_γ` of Section 2.1. The number `s_{γ,d}` is the infimum of this energy, divided by the area `(2S)^{d-1}` of the flat wall in the cell. Lean does not compare it with the infimum of the paper. They are the same number, because both satisfy part (i) of Theorem 1.2, which determines it. For `d ≥ 2` and `γ ≥ 1` the energies of all cells are positive, and `0 < s_{γ,d}` is proved without any hypothesis from another paper (`surfaceConst_pos`), so the infimum is a true infimum in Theorem 1.4 and Proposition 4.1, too.

## What is assumed

No step of this paper is assumed. The four hypotheses are results of others. Each one is stated in full in `Defs.lean`.

| Name in Lean | Result | Source | Used in |
| --- | --- | --- | --- |
| `DeGiorgiStructure d` | structure theorem for sets of finite perimeter, in cubes at almost every point of the reduced boundary | E. De Giorgi, Ricerche Mat. 4 (1955); F. Maggi, Sets of Finite Perimeter and Geometric Variational Problems (2012), Chapter 15 | Theorems 1.2 to 1.4, Proposition 4.1 |
| `IsoperimetricInequality d` | isoperimetric inequality for sets of finite perimeter, equality at volume one only for translates of the ball `B`, up to a set of measure zero | E. De Giorgi, Mem. Accad. Naz. Lincei 5 (1958); Maggi, Chapter 14 | Theorems 1.2 and 1.3 |
| `FrankLarsonBall γ d` | two-term asymptotics of the Riesz means, only for the ball of volume one | R. L. Frank and S. Larson, Invent. Math. 241 (2025), Theorem 1.1; the case `γ = 1` is in J. Reine Angew. Math. 766 (2020) | `s ≤ L_{γ,d-1}/4` and part (iii) in Theorem 1.2 |
| `LaptevWeidl γ n` | Lieb-Thirring inequality for operator-valued potentials with the classical constant, `γ ≥ 3/2`, only for bounded potentials of finite rank with bounded support | A. Laptev and T. Weidl, Acta Math. 184 (2000), Theorem 3.1 | part (iii) of Theorem 1.2, second part of Theorem 1.4 |

## Where the proofs differ from the paper

- States are finite families of smooth functions with a bound for the sum of the operators `|v_k⟩⟨v_k|`, and the spectral projection is replaced by a finite family that is optimal up to a small error. The Fermi sea is approximated by finite sums.
- The paper bounds the density of the spectral projection by the heat kernel. Here the mass of a state in a set is at most a constant times the sum of the volume of the set and the excess, because the excess controls the part with large momenta (`dens_mass_le`).
- The compactness in Lemma 5.1 uses averages over small cubes instead of the Sobolev inequality, and the subsequence that converges in `L¹_loc` is constructed directly (`exists_subseq_tendstoL1loc`).
- The upper bound for `M_j` mixes two states on the same set to get the trace `j`, and needs no cube with its own eigenfunctions.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
