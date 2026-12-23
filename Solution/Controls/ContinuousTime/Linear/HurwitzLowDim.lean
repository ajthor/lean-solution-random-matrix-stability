module

public import Solution.Controls.ContinuousTime.Linear.Hurwitz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Hurwitz matrices of size one and two

The Routh–Hurwitz criteria in the smallest dimensions: a `1 × 1` matrix is Hurwitz when its entry
is negative, and a real `2 × 2` matrix is Hurwitz when its trace is negative and its determinant
is positive.

## Main results

* `Matrix.isHurwitz_fin_one_iff`: `A : Matrix (Fin 1) (Fin 1) ℝ` is Hurwitz iff `A 0 0 < 0`.
* `Matrix.isHurwitz_fin_two_iff`: `A : Matrix (Fin 2) (Fin 2) ℝ` is Hurwitz iff
  `A.trace < 0 ∧ 0 < A.det`.
-/

@[expose] public section

namespace Matrix

/-- A `1 × 1` real matrix is Hurwitz if and only if its entry is negative. -/
theorem isHurwitz_fin_one_iff (A : Matrix (Fin 1) (Fin 1) ℝ) : A.IsHurwitz ↔ A 0 0 < 0 := by
  have : A = diagonal fun _ ↦ A 0 0 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [this, isHurwitz_diagonal_iff]
  simp

/-- The roots over `ℂ` of the characteristic polynomial of a real `2 × 2` matrix are the solutions
of `z ^ 2 - tr A * z + det A = 0`. -/
theorem mem_spectrum_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      z ^ 2 - (A.trace : ℂ) * z + (A.det : ℂ) = 0 := by
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, charpoly_fin_two]
  simp

/-- **Routh–Hurwitz criterion for `2 × 2` matrices.** A real `2 × 2` matrix is Hurwitz if and only
if its trace is negative and its determinant is positive. -/
theorem isHurwitz_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A.IsHurwitz ↔ A.trace < 0 ∧ 0 < A.det := by
  unfold IsHurwitz
  simp only [mem_spectrum_fin_two_iff]
  generalize A.trace = t
  generalize A.det = d
  constructor
  · intro h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((t : ℂ) ^ 2 - 4 * d) (n := 2) (by norm_num)
    have hz : (((t : ℂ) + s) / 2) ^ 2 - (t : ℂ) * (((t : ℂ) + s) / 2) + d = 0 := by
      linear_combination hs / 4
    have hw : (((t : ℂ) - s) / 2) ^ 2 - (t : ℂ) * (((t : ℂ) - s) / 2) + d = 0 := by
      linear_combination hs / 4
    have h1 := h _ hz
    have h2 := h _ hw
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re, Complex.sub_re] at h1 h2
    have hd : (d : ℂ) = (((t : ℂ) + s) / 2) * (((t : ℂ) - s) / 2) := by
      linear_combination (1 / 4 : ℂ) * hs
    have hd' := congrArg Complex.re hd
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_re, Complex.add_re,
      Complex.sub_re, Complex.div_ofNat_im, Complex.add_im, Complex.sub_im,
      Complex.ofReal_im] at hd'
    have hs1 : s.re ^ 2 < t ^ 2 := by nlinarith
    constructor <;> nlinarith [sq_nonneg s.im]
  · rintro ⟨ht, hd⟩ z hz
    by_contra hre
    push Not at hre
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
    by_cases hy : z.im = 0
    · rw [hy] at h1
      nlinarith
    · have : 2 * z.re - t = 0 := by
        have : z.im * (2 * z.re - t) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hy
        · exact h
      linarith

/-- `!![-1, 2; -3, -1]` has trace `-2` and determinant `7`, so it is Hurwitz (complex eigenvalues
`-1 ± i √6`). -/
example : (!![-1, 2; -3, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [isHurwitz_fin_two_iff]
  norm_num [trace_fin_two, det_fin_two]

/-- `!![-1, 3; 3, -1]` has negative trace but determinant `-8`, so it is not Hurwitz. -/
example : ¬ (!![-1, 3; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [isHurwitz_fin_two_iff]
  norm_num [trace_fin_two, det_fin_two]

/-- A positive trace rules out Hurwitz even when the determinant is positive. -/
example : ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [isHurwitz_fin_two_iff]
  norm_num [trace_fin_two, det_fin_two]

end Matrix
