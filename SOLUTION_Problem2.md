---
title: The stability probability for Gaussian matrices
authors: lean-controls contributors
license: Apache-2.0
ai-use: Written with an AI assistant
steps:
  - GridSums.gaussianSum_tendsto
  - solution_Problem2
---

For Problem 2 on p. 74, the stability probability of $G_n$ equals the limit of the Gaussian sums below with $F(X)=X$.

## Formula

Put $b=m+1$ and $D=b^{n+1}$. For each integer matrix $k$ with $|k_{ij}|\leq b^{n+2}$,
take the box with intervals $[k_{ij}/D,(k_{ij}+1)/D)$. Keep it if
$F(k/D)+I/b$ is stable. For each retained box multiply the standard normal probabilities
of its entry intervals. Sum these products.

## Why the limit works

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
