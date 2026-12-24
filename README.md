# On the stability of random matrices

Lean 4 proofs of formulas for the probability that a random matrix is stable, for the three problems posed
by Giuseppe Calafiore and Fabrizio Dabbene.

| | |
|---|---|
| Source | Problem 2.2, pp. 71–75, in *Unsolved Problems in Mathematical Systems and Control Theory* |
| Registered statement | [ctrl:2612.00004v3](https://lean-controls-site-staging.adam-thorpe-g.workers.dev/problems/2612.00004v3) |
| Result | All three parts proved |
| Lean and Mathlib | v4.37.1 |

| Problem | Ensemble | Lean theorem | Explanation |
|---|---|---|---|
| 1, p. 74 | GOE and the uniform symmetric Frobenius ball | `solution_Problem1` | [SOLUTION_Problem1.md](SOLUTION_Problem1.md) |
| 2, p. 74 | Independent standard Gaussian entries | `solution_Problem2` | [SOLUTION_Problem2.md](SOLUTION_Problem2.md) |
| 3, p. 75 | A stable matrix plus any ensemble of section 2 | `solution_Problem3` | [SOLUTION_Problem3.md](SOLUTION_Problem3.md) |

Each formula expresses the probability as a limit of explicit finite sums. No rate of convergence or error
bound is proved. [Version 4](https://lean-controls-site-staging.adam-thorpe-g.workers.dev/problems/2612.00004v4)
of the registered statement also asks for an error bound. These proofs do not address it. The formula for Problem 3 takes the probabilities of boxes under the given law as inputs.

## Contents

| Path | Content |
|---|---|
| [Solution.lean](Solution.lean) | The three final theorems |
| [Solution/Grid.lean](Solution/Grid.lean) | The convergence proof |
| [Solution/Controls/](Solution/Controls) | Supporting results, copied from the lean-controls library with adjusted imports |
| [certify.yml](.github/workflows/certify.yml) | The workflow that checks each part |

## Verify the proof

The [Actions tab](https://github.com/ajthor/lean-solution-random-matrix-stability/actions) shows the checks run on GitHub.

To check the proof locally, set up
[lean-controls-checker](https://github.com/ajthor/lean-controls-checker#run-the-checker-locally) and run this
command from its folder, with this repository cloned beside it:

```bash
python3 checker.py check \
  --registry https://lean-controls-site-staging.adam-thorpe-g.workers.dev \
  --problem 2612.00004v3 \
  --parts Problem1,Problem2,Problem3 \
  --solution ../lean-solution-random-matrix-stability --out out --no-sandbox
```

The result is written to `out/<part>/result.json`.

## License

No license has been chosen yet.
