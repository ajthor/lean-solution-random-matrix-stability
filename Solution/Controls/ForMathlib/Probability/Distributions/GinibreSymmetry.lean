module

public import Solution.Controls.ForMathlib.Probability.Distributions.Ginibre

/-!
# Symmetries of the real Ginibre ensemble

The real Ginibre ensemble is invariant under negation of the matrix and under permutations of the
rows.

## Main results

* `ProbabilityTheory.map_neg_ginibreReal`: if `X` is Ginibre then so is `-X`.
* `ProbabilityTheory.map_submatrix_ginibreReal`: permuting the rows of a Ginibre matrix gives a
  Ginibre matrix.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {n : Type*} [Fintype n]

/-- The negative of a real Ginibre matrix is a real Ginibre matrix. -/
theorem map_neg_ginibreReal : (ginibreReal n).map (fun A ↦ -A) = ginibreReal n := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hrow : (Measure.pi fun _ : n ↦ gaussianReal 0 1).map (fun (r : n → ℝ) j ↦ -r j) =
      Measure.pi fun _ : n ↦ gaussianReal 0 1 := by
    rw [Measure.pi_map_pi (f := fun _ x ↦ -x) (fun _ ↦ measurable_neg.aemeasurable)]
    simp [hneg]
  unfold ginibreReal
  have := Measure.pi_map_pi (μ := fun _ : n ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1)
    (f := fun _ (r : n → ℝ) j ↦ -r j) (fun _ ↦ (measurable_pi_iff.2 fun j ↦
      ((measurable_pi_apply j).neg)).aemeasurable)
  simp only [hrow] at this
  exact this

/-- Permuting the rows of a real Ginibre matrix gives a real Ginibre matrix. -/
theorem map_submatrix_ginibreReal (e : n ≃ n) :
    (ginibreReal n).map (fun A ↦ A.submatrix e id) = ginibreReal n := by
  have h := measurePreserving_piCongrLeft (fun _ : n ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1)
    (α := fun _ : n ↦ n → ℝ) e.symm
  have hf : (fun A : Matrix n n ℝ ↦ A.submatrix e id) =
      MeasurableEquiv.piCongrLeft (fun _ : n ↦ n → ℝ) e.symm := by
    funext A i
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : n ↦ n → ℝ) e.symm A (e i)
    rw [Equiv.symm_apply_apply] at this
    simp only [MeasurableEquiv.coe_piCongrLeft]
    exact this.symm
  rw [hf]
  exact h.map_eq

end ProbabilityTheory
