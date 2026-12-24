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

/-- The Gaussian box weights agree with those in the convergence theorem. -/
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

private theorem finite_uniform {n : ℕ} (s : Set (Mat n)) :
    IsFiniteMeasure ((volume.map ofUpper)[|s]) := by
  constructor
  rw [ProbabilityTheory.cond_apply' MeasurableSet.univ, Set.inter_univ]
  exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) (by simp)

private theorem finite_law {n : ℕ} {μ : Measure (Mat n)} (h : IsListedEnsemble n μ) :
    IsFiniteMeasure μ := by
  have : IsFiniteMeasure (gaussian n) := inferInstanceAs (IsFiniteMeasure (ginibreReal (Fin n)))
  cases h with
  | gaussianLaw => exact this
  | wishartLaw => unfold wishart; infer_instance
  | goe => unfold symmetricGaussian; infer_instance
  | symmetric h =>
    have := h.probability
    infer_instance
  | usρ => exact finite_uniform _
  | usf => exact finite_uniform _

end CTRL0004

open CTRL0004

/-- Problem 1. The symmetrized sum gives both requested probabilities in every dimension. -/
theorem solution_Problem1 : CTRL0004.Problem1 := by
  intro n μ hμ
  have same : symmetricGaussian n {X | IsStable X} = symmetricUniform n {X | IsStable X} :=
    gaussianOrthogonalEnsemble_isHurwitz_eq_uniformSymmetric_frobenius n
  have target : stabilityProbability μ = symmetricGaussian n {X | IsStable X} := by
    rcases hμ with rfl | h
    · rfl
    · rw [Set.mem_singleton_iff.mp h]
      exact same.symm
  rw [target, gaussianSum_eq]
  refine GridSums.gaussianSum_tendsto (F := symmetricPart) ?_
  have ht : Differentiable ℝ (fun X : Mat n ↦ X.transpose) :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap
      |>.differentiable
  unfold symmetricPart
  fun_prop

/-- Problem 2. The unsymmetrized sum gives the probability for independent normal entries. -/
theorem solution_Problem2 : CTRL0004.Problem2 := by
  intro n
  have h := GridSums.gaussianSum_tendsto (n := n) (F := id) differentiable_id
  rw [Measure.map_id] at h
  rw [gaussianSum_eq]
  exact h

/-- Problem 3. The joint box formula applies to every listed law and stable shift.
The convergence theorem in fact works for arbitrary shifts. -/
theorem solution_Problem3 : CTRL0004.Problem3 := by
  intro n A μ _ hμ
  have := finite_law hμ
  have h := GridSums.boxSum_tendsto μ (F := fun X ↦ A + X) (by fun_prop)
  rw [Measure.map_apply (by fun_prop) Matrix.measurableSet_setOf_isHurwitz] at h
  rw [boxSum_eq]
  exact h
