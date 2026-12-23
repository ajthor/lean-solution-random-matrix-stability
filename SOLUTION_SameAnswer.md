---
title: Gaussian and uniform symmetric matrices are stable with the same probability
authors: lean-controls contributors
ai-use: Written with an AI assistant
steps:
  - solution_SameAnswer
---

The answer is yes, in every dimension.

## Idea of the proof

Write a symmetric matrix as a vector of its diagonal entries and $\sqrt 2$ times its entries above the
diagonal. In these coordinates the Gaussian law is a standard normal vector, and the uniform law is
uniform on the unit ball. Both are the same in every direction.

Multiplying a matrix by a positive number does not change whether it is stable. So the probability
depends only on the direction of the vector, and both laws give the same one.
