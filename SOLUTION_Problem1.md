---
title: One stability probability for both symmetric ensembles
authors: lean-controls contributors
license: Apache-2.0
ai-use: Written with an AI assistant
steps:
  - GridSums.gaussianSum_tendsto
  - solution_Problem1
---

For Problem 1 on p. 74, the stability probabilities of $\mathrm{GOE}_n$ and $\mathrm{US}_n^F$ both equal the limit of the Gaussian sums below, with $F(X)=(X+X^T)/2$.

## Formula

Put $b=m+1$ and $D=b^{n+1}$. For each integer matrix $k$ with $|k_{ij}|\leq b^{n+2}$,
take the box with intervals $[k_{ij}/D,(k_{ij}+1)/D)$. Keep it if
$F(k/D)+I/b$ is stable. For each retained box multiply the standard normal probabilities
of its entry intervals. Sum these products.

Write a symmetric matrix as a vector of its diagonal entries and $\sqrt 2$ times its entries above the
diagonal. In these coordinates the Gaussian law is a standard normal vector, and the uniform law is
uniform on the unit ball. Both are the same in every direction.

Multiplying a matrix by a positive number does not change whether it is stable. So the probability
depends only on the direction of the vector, and both laws give the same one.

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
