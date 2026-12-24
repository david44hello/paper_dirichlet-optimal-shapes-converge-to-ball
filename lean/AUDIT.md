# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `OptimalBalls.lemma_2_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.lemma_2_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.lemma_3_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.lemma_3_2` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.lemma_3_3` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.lemma_3_4` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.lemma_5_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.profiles_core` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.proposition_4_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.theorem_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `OptimalBalls.theorem_1_4` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
