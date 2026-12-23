---
title: Finite sums for the stability of a perturbed matrix
authors: lean-controls contributors
ai-use: Written with an AI assistant
steps:
  - GridSums.boxSum_tendsto
  - solution_PerturbedLimit
---

The answer is yes, for every fixed matrix $A$ and every probability law of $X$. The law needs no density,
and its entries need not be independent.

## Idea of the proof

At level $m$ the boxes have side $(m+1)^{-(n+1)}$. Every matrix eventually lies in the grid. If its
image under the map is stable, so is the image of the nearby corner once the boxes are small, since
stable matrices form an open set.

If the image is not stable, it has an eigenvalue $z$ with nonnegative real part. The test adds
$1/(m+1)$ to the diagonal, so a corner that passes has all its eigenvalues at distance at least
$1/(m+1)$ from $z$. Then the characteristic polynomial at $z$ is at least $(m+1)^{-n}$ in size. But it
vanishes at the image itself, so at the corner it is at most a constant times $(m+1)^{-(n+1)}$. For
large $m$ these bounds contradict each other, so the box is rejected.

The tests therefore converge to the right answer for every single matrix, and dominated convergence
gives the limit of the probabilities.

## Limitations

This is a limit, not a closed form. There is no error bound for a given level, and the number of boxes
grows exponentially with the number of entries.
