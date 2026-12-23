module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Basic

/-!
# The complex spectrum of a real matrix

A complex number is in the spectrum of a complex matrix iff `det (z • 1 - B) = 0`, a real number is
in the real spectrum of a real matrix iff it is in the complex spectrum of the complexified matrix,
and complex eigenvalues of a real matrix are bounded by the sum of the absolute values of its
entries.
-/

@[expose] public section

open scoped Matrix.Norms.Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex eigenvalue of a real matrix has modulus at most the sum of the absolute values of
its entries. -/
theorem norm_le_sum_abs_of_mem_spectrum {A : Matrix n n ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) : ‖z‖ ≤ ∑ i, ∑ j, |A i j| := by
  refine (spectrum.norm_le_norm_of_mem hz).trans ?_
  have h : ‖A.map (algebraMap ℝ ℂ)‖₊ ≤ ∑ i, ∑ j, ‖A.map (algebraMap ℝ ℂ) i j‖₊ := by
    rw [linfty_opNNNorm_def]
    exact Finset.sup_le fun i _ ↦ Finset.single_le_sum
      (f := fun i ↦ ∑ j, ‖A.map (algebraMap ℝ ℂ) i j‖₊) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have h' := NNReal.coe_le_coe.2 h
  simpa using h'

/-- A complex number is an eigenvalue of a complex matrix iff `det (z • 1 - B) = 0`. -/
theorem mem_spectrum_iff_det_eq_zero (B : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ B ↔ (scalar n z - B).det = 0 := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rfl

/-- A real number is in the real spectrum of a real matrix iff it is in the complex spectrum of the
complexified matrix. -/
theorem ofReal_mem_spectrum_map_iff (A : Matrix n n ℝ) (x : ℝ) :
    (x : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔ x ∈ spectrum ℝ A := by
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly, charpoly_map]
  simp only [Polynomial.IsRoot, Polynomial.eval_map]
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval₂_at_apply]
  exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).trans Iff.rfl

end Matrix
