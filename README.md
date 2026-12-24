# Fixed-Volume Shapes Minimizing the Sum of the First N Dirichlet Eigenvalues Converge to a Ball as N Grows

Lean 4 proofs of the four main theorems and of Proposition 4.1 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25588726](https://doi.org/10.5281/zenodo.25588726)). No step of the paper is assumed. Four published results of others are named hypotheses, and Theorem 1.1 needs none of them.

Let $`\lambda_1(\Omega) \le \lambda_2(\Omega) \le \dots`$ be the Dirichlet eigenvalues of a nonempty open set $`\Omega \subset \mathbb{R}^d`$ of finite volume, $`d \ge 2`$. For a drum of the shape $`\Omega`$, $`d = 2`$, they are the squares of the frequencies in suitable units. Which shapes of volume one make the sum of the first $`j`$ eigenvalues small? The paper proves that open sets whose sum is minimal, also up to an error of lower order than the second term of the asymptotics, converge to a ball as $`j \to \infty`$, in measure and up to translations. The same holds for open sets of volume one that maximize the Riesz mean $`S_\gamma(\Omega,\lambda) = \sum_i (\lambda - \lambda_i(\Omega))_+^\gamma`$, $`\gamma \ge 1`$, as $`\lambda \to \infty`$.

What is in this repository:

- [`lean`](lean/README.md): the Lean 4 proofs. The page there says what is proved, what is assumed and what is not in Lean.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
