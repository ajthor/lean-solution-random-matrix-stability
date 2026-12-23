module

public import Solution.Controls.ContinuousTime.Linear.Hurwitz
public import Solution.Controls.ForMathlib.LinearAlgebra.Matrix.SpectrumComplexify
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Symmetric Hurwitz matrices

The eigenvalues of a real symmetric matrix are real, so such a matrix is Hurwitz exactly when its
real spectrum is negative, and exactly when its negative is positive definite.

## Main results

* `Matrix.isHurwitz_iff_forall_mem_spectrum_real`: for a symmetric matrix, Hurwitz means every real
  eigenvalue is negative.
* `Matrix.isHurwitz_iff_posDef_neg`: a symmetric matrix `A` is Hurwitz iff `-A` is positive
  definite.
* `Matrix.isHurwitz_smul_iff`: scaling by a positive number preserves being Hurwitz.
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a real symmetric matrix, Hurwitz means every real eigenvalue is negative. -/
theorem isHurwitz_iff_forall_mem_spectrum_real {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.IsHurwitz ↔ ∀ x ∈ spectrum ℝ A, x < 0 := by
  have hC : (A.map (algebraMap ℝ ℂ)).IsHermitian := by
    ext i j
    simpa using (congrArg (algebraMap ℝ ℂ) (hA.apply j i)).symm
  constructor
  · intro h x hx
    exact_mod_cast h x ((ofReal_mem_spectrum_map_iff A x).2 hx)
  · intro h z hz
    obtain ⟨x, -, rfl⟩ : z ∈ RCLike.ofReal '' Set.range hC.eigenvalues := by
      rwa [← hC.spectrum_eq_image_range]
    have hx : x ∈ spectrum ℝ A := (ofReal_mem_spectrum_map_iff A x).1 hz
    simpa using h x hx

/-- A symmetric matrix is Hurwitz if and only if its negative is positive definite. -/
theorem isHurwitz_iff_posDef_neg {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.IsHurwitz ↔ (-A : Matrix n n ℝ).PosDef := by
  have hH : A.IsHermitian := by
    exact isHermitian_iff_isSymm.2 hA
  have hN : (-A).IsHermitian := hH.neg
  rw [hN.posDef_iff_eigenvalues_pos, isHurwitz_iff_forall_mem_spectrum_real hA]
  constructor
  · intro h i
    have hmem : hN.eigenvalues i ∈ spectrum ℝ (-A) := hN.eigenvalues_mem_spectrum_real i
    rw [← spectrum.neg_eq] at hmem
    have := h _ hmem
    linarith
  · intro h x hx
    have hmem : -x ∈ spectrum ℝ (-A) := by
      rw [← spectrum.neg_eq]; simpa using hx
    rw [hN.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, hi⟩ := hmem
    have := h i
    linarith

/-- Multiplying a matrix by a positive number does not change whether it is Hurwitz. -/
theorem isHurwitz_smul_iff {A : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) :
    (c • A).IsHurwitz ↔ A.IsHurwitz := by
  unfold IsHurwitz
  have hmap : (c • A).map (algebraMap ℝ ℂ) = (Units.mk0 (c : ℂ) (by exact_mod_cast hc.ne')) •
      A.map (algebraMap ℝ ℂ) := by
    ext i j; simp
  rw [hmap]
  set r : ℂˣ := Units.mk0 (c : ℂ) (by exact_mod_cast hc.ne')
  constructor
  · intro h s hs
    have := h _ ((spectrum.smul_mem_smul_iff (r := r)).2 hs)
    simp [r] at this
    by_contra hh
    push Not at hh
    nlinarith
  · intro h z hz
    have hs : r⁻¹ • z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
      have : r • (r⁻¹ • z) ∈ spectrum ℂ (r • A.map (algebraMap ℝ ℂ)) := by simpa using hz
      exact (spectrum.smul_mem_smul_iff (r := r)).1 this
    have h2 := h _ hs
    have h3 : (r⁻¹ • z).re = c⁻¹ * z.re := by
      rw [Units.smul_def, smul_eq_mul]
      have : ((r⁻¹ : ℂˣ) : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by simp [r]
      rw [this, Complex.re_ofReal_mul]
    rw [h3] at h2
    by_contra hh
    push Not at hh
    have := mul_nonneg (inv_nonneg.2 hc.le) hh
    linarith

end Matrix
