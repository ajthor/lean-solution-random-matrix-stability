---
title: The stability probability for a stable matrix plus a random matrix
authors: lean-controls contributors
license: Apache-2.0
ai-use: Written with an AI assistant
steps:
  - GridSums.boxSum_tendsto
  - solution_Problem3
---

For Problem 3 on p. 75, fix a stable matrix $A$ and take $X$ from any ensemble in section 2. The probability that $A+X$ is stable equals the limit of the sums below with $F(X)=A+X$.

## Formula

Put $b=m+1$ and $D=b^{n+1}$. For each integer matrix $k$ with $|k_{ij}|\leq b^{n+2}$,
take the box with intervals $[k_{ij}/D,(k_{ij}+1)/D)$. Keep it if
$F(k/D)+I/b$ is stable. Sum the joint masses of the retained boxes under the given law.
The six choices are $G_n$, $W_n$, $\mathrm{GOE}_n$, $S_n$, $\mathrm{US}_n^\rho$ and
$\mathrm{US}_n^F$. For $S_n$ one must supply a particular law. The convergence
argument works even for arbitrary shifts and finite measures.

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
