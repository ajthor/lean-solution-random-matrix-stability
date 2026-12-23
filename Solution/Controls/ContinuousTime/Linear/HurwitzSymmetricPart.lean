module

public import Solution.Controls.ContinuousTime.Linear.HurwitzSymmetric
public import Solution.Controls.ContinuousTime.Linear.HurwitzOpen
public import Solution.Controls.ForMathlib.LinearAlgebra.Matrix.QuadraticForm

/-!
# A matrix with a Hurwitz symmetric part is Hurwitz

If the symmetric part `(A + Aᵀ) / 2` of a real square matrix `A` is Hurwitz, that is negative
definite, then `A` is Hurwitz: this is the Lyapunov function `V x = ‖x‖²`. The converse is false.

## Main results

* `Matrix.IsHurwitz.of_symmetricPart`: `((1 / 2 : ℝ) • (A + Aᵀ)).IsHurwitz → A.IsHurwitz`.
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lyapunov's criterion with `V x = ‖x‖²`.** If the symmetric part of `A` is Hurwitz, so is
`A`. -/
theorem IsHurwitz.of_symmetricPart {A : Matrix n n ℝ}
    (h : ((1 / 2 : ℝ) • (A + Aᵀ)).IsHurwitz) : A.IsHurwitz := by
  have hsymm : ((1 / 2 : ℝ) • (A + Aᵀ)).IsSymm := by
    ext i j
    simp
    ring
  have hpd := (isHurwitz_iff_posDef_neg hsymm).1 h
  intro z hz
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 ((mem_spectrum_iff_det_eq_zero _ z).1 hz)
  have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have : (scalar n z - A.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := hv
    rw [sub_mulVec, sub_eq_zero] at this
    simpa [scalar_apply, mulVec_diagonal] using this.symm
  set a : n → ℝ := fun i ↦ (v i).re with ha
  set b : n → ℝ := fun i ↦ (v i).im with hb
  have key : z.re * ∑ i, Complex.normSq (v i) = a ⬝ᵥ A *ᵥ a + b ⬝ᵥ A *ᵥ b := by
    have e1 : ∑ i, star (v i) * ((A.map (algebraMap ℝ ℂ)) *ᵥ v) i =
        z * ∑ i, (Complex.normSq (v i) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hAv]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_eq_conj_mul_self]
      simp only [Complex.star_def]
      ring
    have e2 := congrArg Complex.re e1
    rw [Complex.re_sum] at e2
    have e3 : ∀ i, (star (v i) * ((A.map (algebraMap ℝ ℂ)) *ᵥ v) i).re =
        ∑ j, A i j * (a i * a j + b i * b j) := fun i ↦ by
      simp only [mulVec, dotProduct, Matrix.map_apply]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ha, hb, Complex.mul_re, Complex.mul_im]
      ring
    simp only [e3] at e2
    have e4 : ∑ i, ∑ j, A i j * (a i * a j + b i * b j) = a ⬝ᵥ A *ᵥ a + b ⬝ᵥ A *ᵥ b := by
      simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [e4, ← Complex.ofReal_sum, Complex.re_mul_ofReal] at e2
    exact e2.symm
  have hS : 0 < ∑ i, Complex.normSq (v i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
  have hneg : a ⬝ᵥ A *ᵥ a + b ⬝ᵥ A *ᵥ b < 0 := by
    have hq : ∀ x : n → ℝ, x ≠ 0 → x ⬝ᵥ A *ᵥ x < 0 := fun x hx ↦ by
      have := hpd.dotProduct_mulVec_pos hx
      rw [neg_mulVec, dotProduct_neg, star_trivial, dotProduct_mulVec_symmetricPart] at this
      linarith
    have hq0 : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ 0 := fun x ↦ by
      by_cases hx : x = 0
      · simp [hx]
      · exact (hq x hx).le
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := fun hb0 ↦ hv0 (funext fun i ↦ Complex.ext
        (congrFun ha0 i) (congrFun hb0 i))
      linarith [hq b hb0, hq0 a]
    · linarith [hq a ha0, hq0 b]
  by_contra hz0
  push Not at hz0
  nlinarith

end Matrix
