# On the stability of random matrices

Problem 2.2 by Giuseppe Calafiore and Fabrizio Dabbene, pp. 71–75.
The registry supplies `Problem.lean` for ctrl:2612.00004v3.

| Book | Lean theorem | Proposed answer |
|---|---|---|
| 1, p. 74 | `solution_Problem1` | [One limit for GOE and the uniform symmetric Frobenius ball](SOLUTION_Problem1.md) |
| 2, p. 74 | `solution_Problem2` | [Independent standard Gaussian entries](SOLUTION_Problem2.md) |
| 3, p. 75 | `solution_Problem3` | [A stable shift and any ensemble from section 2](SOLUTION_Problem3.md) |

[Solution.lean](Solution.lean) applies [the convergence proof](Solution/Grid.lean).
The book asks for probabilities. These answers are exact limits without a stopping
rule. Problem 3 takes the law’s joint box probabilities as inputs.

`Solution/Controls/` holds copies of files from lean-controls with adjusted imports.
No license has been chosen.
