module

public import Solution.Controls.ContinuousTime.Linear.HurwitzSymmetricPart
public import Solution.Controls.ForMathlib.Probability.Distributions.Ginibre

/-!
# The Gaussian orthogonal ensemble is less often Hurwitz than the Ginibre ensemble

A Ginibre matrix whose symmetric part is Hurwitz is itself Hurwitz, and the symmetric part of a
Ginibre matrix is Gaussian orthogonal. Hence the probability that a Gaussian orthogonal matrix is
Hurwitz is at most the probability that a Ginibre matrix is Hurwitz. The converse implication
(Hurwitz implies Hurwitz symmetric part) is false for matrices.

## Main results

* `ProbabilityTheory.gaussianOrthogonalEnsemble_isHurwitz_le_ginibreReal`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The probability that a Gaussian orthogonal matrix is Hurwitz is at most the probability that
a real Ginibre matrix is Hurwitz.

The proof is Lyapunov's argument with `P = I`: a negative definite symmetric part implies Hurwitz
(`Matrix.IsHurwitz.of_symmetricPart`), and the symmetric part of a Ginibre matrix is Gaussian
orthogonal. The converse implication, that a Hurwitz matrix has Hurwitz symmetric part, is false
(for example `!![-1, 4; 0, -1]`), so the two probabilities need not agree. -/
theorem gaussianOrthogonalEnsemble_isHurwitz_le_ginibreReal :
    gaussianOrthogonalEnsemble n {A | A.IsHurwitz} ≤ ginibreReal n {A | A.IsHurwitz} := by
  rw [gaussianOrthogonalEnsemble, Measure.map_apply (measurable_symmetricPart n)
    Matrix.measurableSet_setOf_isHurwitz]
  exact measure_mono fun X hX ↦ Matrix.IsHurwitz.of_symmetricPart hX

end ProbabilityTheory
