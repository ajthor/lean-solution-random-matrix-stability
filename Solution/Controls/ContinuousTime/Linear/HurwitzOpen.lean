module

public import Solution.Controls.ContinuousTime.Linear.Hurwitz
public import Solution.Controls.ForMathlib.LinearAlgebra.Matrix.SpectrumComplexify
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The Hurwitz matrices form an open set

Eigenvalues of a real matrix `A` are bounded by the sum of the absolute values of its entries, so
the non-Hurwitz matrices are the projection onto the matrix factor of a closed subset of
`Matrix × (closed unit disc)`. Projection along a compact factor is a closed map.

## Main results

* `Matrix.isOpen_setOf_isHurwitz`: the set of Hurwitz matrices is open in `Matrix n n ℝ`.
-/

@[expose] public section

open scoped Matrix.Norms.Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sum of the absolute values of the entries, plus one: a positive continuous bound on the
eigenvalues of `A`. -/
private noncomputable def eigenvalueBound (A : Matrix n n ℝ) : ℝ := 1 + ∑ i, ∑ j, |A i j|

omit [DecidableEq n] in
private theorem continuous_eigenvalueBound : Continuous (eigenvalueBound (n := n)) := by
  unfold eigenvalueBound
  fun_prop

omit [DecidableEq n] in
private theorem eigenvalueBound_pos (A : Matrix n n ℝ) : 0 < eigenvalueBound A := by
  unfold eigenvalueBound
  have : 0 ≤ ∑ i, ∑ j, |A i j| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

/-- The set of Hurwitz matrices is open. -/
theorem isOpen_setOf_isHurwitz : IsOpen {A : Matrix n n ℝ | A.IsHurwitz} := by
  let S : Set (Matrix n n ℝ × Metric.closedBall (0 : ℂ) 1) :=
    {p | 0 ≤ (p.2 : ℂ).re} ∩
      {p | (scalar n ((eigenvalueBound p.1 : ℂ) * (p.2 : ℂ)) - p.1.map (algebraMap ℝ ℂ)).det = 0}
  have hS : IsClosed S := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le (f := fun _ : Matrix n n ℝ × Metric.closedBall (0 : ℂ) 1 => (0 : ℝ))
        continuous_const (by fun_prop)
    · refine isClosed_eq ?_ continuous_const
      have : Continuous fun p : Matrix n n ℝ × Metric.closedBall (0 : ℂ) 1 =>
          scalar n ((eigenvalueBound p.1 : ℂ) * (p.2 : ℂ)) - p.1.map (algebraMap ℝ ℂ) := by
        refine Continuous.sub ?_ ?_
        · refine continuous_matrix fun i j ↦ ?_
          simp only [scalar_apply, diagonal_apply]
          split_ifs
          · have := continuous_eigenvalueBound (n := n)
            fun_prop
          · fun_prop
        · exact Continuous.matrix_map continuous_fst (by fun_prop)
      exact this.matrix_det
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hC : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace _ hS
  have : {A : Matrix n n ℝ | A.IsHurwitz} = (Prod.fst '' S)ᶜ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    constructor
    · rintro h ⟨A', w⟩ ⟨hre, hdet⟩ rfl
      have hmem : ((eigenvalueBound A' : ℂ) * (w : ℂ)) ∈ spectrum ℂ (A'.map (algebraMap ℝ ℂ)) :=
        (mem_spectrum_iff_det_eq_zero _ _).2 hdet
      have := h _ hmem
      have hR := eigenvalueBound_pos A'
      simp only [Complex.re_ofReal_mul] at this
      simp only [Set.mem_ofPred_eq] at hre
      nlinarith
    · intro h z hz
      by_contra hre
      have hR := eigenvalueBound_pos A
      have hb := norm_le_sum_abs_of_mem_spectrum hz
      have hbd : ‖z / (eigenvalueBound A : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
        unfold eigenvalueBound
        linarith
      refine h (A, ⟨z / (eigenvalueBound A : ℂ), by simpa using hbd⟩) ⟨?_, ?_⟩ rfl
      · simp only [Set.mem_ofPred_eq]
        have : (z / (eigenvalueBound A : ℂ)).re = z.re / eigenvalueBound A := by
          rw [Complex.div_ofReal_re]
        rw [this]
        exact div_nonneg (not_lt.1 hre) hR.le
      · simp only [Set.mem_ofPred_eq]
        have : (eigenvalueBound A : ℂ) * (z / (eigenvalueBound A : ℂ)) = z := by
          field_simp [hR.ne']
        rw [this]
        exact (mem_spectrum_iff_det_eq_zero _ _).1 hz
  rw [this]
  exact hC.isOpen_compl

/-- The set of Hurwitz matrices is measurable. -/
theorem measurableSet_setOf_isHurwitz : MeasurableSet {A : Matrix n n ℝ | A.IsHurwitz} :=
  isOpen_setOf_isHurwitz.measurableSet

end Matrix
