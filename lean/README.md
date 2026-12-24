<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000295](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000295&version=1).**

The formalized main theorems are proved, given cited theorems from the literature (cited inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dirichlet-optimal-shapes-converge-to-ball/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Fixed-Volume Shapes Minimizing the Sum of the First N Dirichlet Eigenvalues Converge to a Ball as N Grows

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dirichlet-optimal-shapes-converge-to-ball/


The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_dirichlet-optimal-shapes-converge-to-ball).

Checked with lake comparator and nanoda.

Theorem numbers as in version 1 of the paper.

This folder proves the four main theorems of the paper and its Proposition 4.1. $S_\gamma(\Omega,\lambda) = \sum_i (\lambda - \lambda_i(\Omega))_+^\gamma$ is the Riesz mean of the Dirichlet eigenvalues of an open set $\Omega \subset \mathbb{R}^d$ of finite measure. Everything is for $d \ge 2$ and $\gamma \ge 1$.

The number $s = s_{\gamma,d}$ is the constant of the surface term. It is the infimum over cells, which model a piece of the wall, of the energy per area of the flat wall, counted from the free Fermi sea in the open set of the cell.

- **Theorem 1.1** (the inequality of Berezin, Li and Yau with a remainder for all $\lambda > 0$, and the bound for the sum of the first $j \ge 1$ eigenvalues, for all nonempty open sets of finite measure): proved, no outside result is assumed.
- **Theorem 1.2** (two terms of the asymptotics of the supremum of $S_\gamma$ over open sets of volume one, and convergence to the ball, in measure and up to translations, of open sets of volume one that are optimal up to an error $o(\lambda^{\gamma+(d-1)/2})$): proved, given (a) and (b). The bound $s \le L_{\gamma,d-1}/4$ is proved given also (c). Part (iii), $s = L_{\gamma,d-1}/4$ for $\gamma \ge 3/2$, is proved given also (c) and (d).
- **Theorem 1.3** (the same for the infimum of the sum of the first $j$ eigenvalues, with an error $o(j^{1+1/d})$): proved, given (a) and (b).
- **Theorem 1.4** (lower semicontinuity of the second term, for open sets of bounded volume that converge in $L^1_{\mathrm{loc}}$ to a measurable set): proved, given (a). The second part, for a fixed open set of finite measure and $\gamma \ge 3/2$, is proved given also (d).
- **Proposition 4.1** (the limit inferior of $R_n^{1-d} (L_{\gamma,d} |R_n E_n| - S_\gamma(R_n E_n, 1))$ is at least $s \mathrm{Per}(E)$, for open sets $E_n$ of bounded volume that converge to $E$ in $L^1_{\mathrm{loc}}$ and $R_n \to \infty$): proved, given (a).

Four published results of others are assumed. Each one is a hypothesis of the theorems that use it, with its full statement in `OptimalBalls/Defs.lean`:

- (a) `DeGiorgiStructure`: De Giorgi's structure theorem for sets of finite perimeter,
- (b) `IsoperimetricInequality`: the isoperimetric inequality for sets of finite perimeter with its case of equality,
- (c) `FrankLarsonBall`: the two-term asymptotics of Frank and Larson, only for the ball of volume one,
- (d) `LaptevWeidl`: the Lieb-Thirring inequality of Laptev and Weidl for operator-valued potentials with the classical constant, $\gamma \ge 3/2$, only for bounded potentials of finite rank with bounded support.

No step of the paper itself is assumed.

Two things have another form than in the paper. The cells of Section 3, whose energy defines the constant $s$, have a smooth wall instead of a Lipschitz one and states of finite rank. Lean does not compare this number $s$ with the one of the paper. They are equal, because both satisfy part (i) of Theorem 1.2, which determines $s$. Lemmas 2.2, 3.1 and 3.4 and formula (4.4), which are not among the compared theorems, are proved in the form that the proofs use: the lemmas for states of finite rank with smooth functions, formula (4.4) with a bound for all $n$ instead of the limit inferior, Lemma 3.1 without the statement that the sets agree outside of a layer at the boundary, and Lemma 3.4 with a wider layer in one error term. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names each difference.

Not formalized:

- the last two sentences of the abstract, on vague limits of the rescaled measures. Lean has the inequality for the total mass, which is Proposition 4.1,
- the remark that the remainder in Theorem 1.1 has the optimal order. For large $\lambda$ it follows from part (i) of Theorem 1.2, and for the sums of eigenvalues with large $j$ from Theorem 1.3, given (a) and (b),
- the remarks on quasi-open sets, on fixed sets in the case $s < L_{\gamma,d-1}/4$, on the Hausdorff distance and on earlier results.

The one file with open proofs is `RegistryChallenge.lean`. It states the five compared theorems with all definitions for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the results of the paper one by one.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line is `PASS Build, source scan and mapped declaration audit.` The script does not build `RegistryChallenge`. The comparator checks that file separately. To print the axioms of the compared theorems, run `lake env lean PrintAxioms.lean`. They are Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
