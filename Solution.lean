import Problem
import Solution.Controls.ContinuousTime.Linear.Random.GOETransport
import Solution.Grid

/-! # The probability that a random matrix is stable -/

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace CTRL0004

open scoped Classical in
/-- The boxes that pass are the grid cells of `Solution/Grid.lean`. -/
theorem passing_eq {n : ℕ} (F : Mat n → Mat n) (m : ℕ) : passing F m = GridSums.gridCells F m := by
  ext k
  refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
  refine and_congr Iff.rfl ?_
  rw [add_comm (F _)]
  rfl

theorem gaussianSum_eq {n : ℕ} (F : Mat n → Mat n) : gaussianSum F = GridSums.gaussianSum F := by
  funext m
  simp only [gaussianSum, GridSums.gaussianSum, passing_eq, resolution]

/-- A number lies in a box exactly when rounding down gives the number of the box. -/
theorem boxSum_eq {n : ℕ} (μ : Measure (Mat n)) (F : Mat n → Mat n) :
    boxSum μ F = GridSums.boxSum μ F := by
  funext m
  simp only [boxSum, GridSums.boxSum, passing_eq]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg μ (Set.ext fun X ↦ ?_)
  have h : 0 < resolution n m := by unfold resolution; positivity
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  change _ ↔ ⌊X i j * resolution n m⌋ = k i j
  rw [Int.floor_eq_iff, mem_Ico, div_le_iff₀ h, lt_div_iff₀ h]

end CTRL0004

open CTRL0004

/-- Both symmetric laws are radial in the same coordinates, and stability does not depend on the
size of the matrix. -/
theorem solution_SameAnswer : CTRL0004.SameAnswer :=
  gaussianOrthogonalEnsemble_isHurwitz_eq_uniformSymmetric_frobenius

/-- The sums converge for the symmetric part of a Gaussian matrix. -/
theorem solution_SymmetricLimit : CTRL0004.SymmetricLimit := by
  intro n
  rw [gaussianSum_eq]
  refine GridSums.gaussianSum_tendsto (F := symmetricPart) ?_
  have ht : Differentiable ℝ (fun X : Mat n ↦ X.transpose) :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
      |>.differentiable
  unfold symmetricPart
  fun_prop

/-- The sums converge for independent standard normal entries. -/
theorem solution_GaussianLimit : CTRL0004.GaussianLimit := by
  intro n
  have h := GridSums.gaussianSum_tendsto (n := n) (F := id) differentiable_id
  rw [Measure.map_id] at h
  rw [gaussianSum_eq]
  exact h

/-- The sums converge for a fixed matrix plus a random one, whatever its law is. -/
theorem solution_PerturbedLimit : CTRL0004.PerturbedLimit := by
  intro n A μ hμ
  have h := GridSums.boxSum_tendsto μ (F := fun X ↦ A + X) (by fun_prop)
  rw [Measure.map_apply (by fun_prop) Matrix.measurableSet_setOf_isHurwitz] at h
  rw [boxSum_eq]
  exact h
