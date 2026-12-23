module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev

/-!
# Order conditions on symmetric matrices through the spectrum

For a real symmetric matrix `A`, positive semidefiniteness is nonnegativity of the real spectrum,
positive definiteness is positivity of the real spectrum, and `‖A‖ ≤ 1` in the spectral radius
sense is `-1 ≼ A ≼ 1`.

## Main results

* `Matrix.posDef_iff_forall_mem_spectrum`: `A.PosDef ↔ ∀ x ∈ spectrum ℝ A, 0 < x`.
* `Matrix.forall_mem_spectrum_abs_le_one_iff`: for symmetric `A`, all eigenvalues lie in
  `[-1, 1]` iff `1 - A` and `1 + A` are positive semidefinite.
-/

@[expose] public section

open scoped Pointwise

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hermitian real matrix is positive definite iff its real spectrum is positive. -/
theorem posDef_iff_forall_mem_spectrum {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ x ∈ spectrum ℝ A, 0 < x := by
  rw [hA.posDef_iff_eigenvalues_pos, hA.spectrum_real_eq_range_eigenvalues]
  simp

/-- For a symmetric real matrix, every eigenvalue has absolute value at most `1` iff both
`1 - A` and `1 + A` are positive semidefinite. -/
theorem forall_mem_spectrum_abs_le_one_iff {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (∀ z ∈ spectrum ℝ A, |z| ≤ 1) ↔ (1 - A).PosSemidef ∧ (1 + A).PosSemidef := by
  have h1 : (1 - A).IsHermitian := isHermitian_one.sub hA
  have h2 : (1 + A).IsHermitian := isHermitian_one.add hA
  rw [posSemidef_iff_isHermitian_and_spectrum_nonneg,
    posSemidef_iff_isHermitian_and_spectrum_nonneg, and_iff_right h1, and_iff_right h2]
  simp only [Set.subset_def, Set.mem_ofPred_eq]
  have e1 : spectrum ℝ (1 - A) = ({1} : Set ℝ) - spectrum ℝ A := by
    rw [spectrum.singleton_sub_eq]; simp
  have e2 : spectrum ℝ (1 + A) = ({1} : Set ℝ) + spectrum ℝ A := by
    rw [spectrum.singleton_add_eq]; simp
  rw [e1, e2]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro x ⟨a, rfl, b, hb, rfl⟩
      linarith [(abs_le.1 (h b hb)).2]
    · rintro x ⟨a, rfl, b, hb, rfl⟩
      linarith [(abs_le.1 (h b hb)).1]
  · rintro ⟨h1, h2⟩ z hz
    have := h1 (1 - z) ⟨1, rfl, z, hz, rfl⟩
    have := h2 (1 + z) ⟨1, rfl, z, hz, rfl⟩
    rw [abs_le]
    constructor <;> linarith

/-- For a positive semidefinite real matrix, `2 |M i j| ≤ M i i + M j j`. -/
theorem PosSemidef.two_mul_abs_le {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) :
    2 * |M i j| ≤ M i i + M j j := by
  have hsym : ∀ a b, M a b = M b a := fun a b ↦ by
    have := congrFun (congrFun hM.1.eq b) a
    simpa using this
  by_cases hij : i = j
  · subst hij
    have := hM.diag_nonneg (i := i)
    rw [abs_of_nonneg this]; linarith
  have key : ∀ s : ℝ, 0 ≤ M i i + s ^ 2 * M j j + 2 * s * M i j := fun s ↦ by
    have := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j s)
    simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsym j i,
      Matrix.mulVec_single] at this
    nlinarith [this]
  have h1 := key 1
  have h2 := key (-1)
  rcases abs_cases (M i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-- A real symmetric matrix with all entries of absolute value at most `r`, where `r` times the size
is at most `1`, satisfies `-1 ≼ A ≼ 1`. -/
theorem posSemidef_one_sub_and_add_of_abs_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r * Fintype.card n ≤ 1) (h : ∀ i j, |A i j| ≤ r) :
    (1 - A).PosSemidef ∧ (1 + A).PosSemidef := by
  have hq : ∀ x : n → ℝ, |x ⬝ᵥ A *ᵥ x| ≤ x ⬝ᵥ x := fun x ↦ by
    have h1 : |x ⬝ᵥ A *ᵥ x| ≤ ∑ i, ∑ j, |x i| * r * |x j| := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have := h i j
      have h0 := abs_nonneg (x i)
      have h0' := abs_nonneg (x j)
      nlinarith [mul_nonneg h0 h0', mul_le_mul_of_nonneg_left this (mul_nonneg h0 h0')]
    have h2 : ∑ i, ∑ j, |x i| * r * |x j| = r * (∑ i, |x i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ i, |x i|) ^ 2 ≤ Fintype.card n * ∑ i, x i ^ 2 := by
      have := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ |x i|)
      simpa [sq_abs] using this
    have h4 : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    rw [h4]
    calc |x ⬝ᵥ A *ᵥ x| ≤ r * (∑ i, |x i|) ^ 2 := h1.trans (h2 ▸ le_rfl)
      _ ≤ r * (Fintype.card n * ∑ i, x i ^ 2) := mul_le_mul_of_nonneg_left h3 hr0
      _ = (r * Fintype.card n) * ∑ i, x i ^ 2 := by ring
      _ ≤ 1 * ∑ i, x i ^ 2 :=
        mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      _ = ∑ i, x i ^ 2 := one_mul _
  have h1 : (1 - A).IsHermitian := isHermitian_one.sub hA
  have h2 : (1 + A).IsHermitian := isHermitian_one.add hA
  refine ⟨posSemidef_iff_dotProduct_mulVec.2 ⟨h1, fun x ↦ ?_⟩,
    posSemidef_iff_dotProduct_mulVec.2 ⟨h2, fun x ↦ ?_⟩⟩
  · have := (abs_le.1 (hq x)).2
    simp only [sub_mulVec, dotProduct_sub, one_mulVec, star_trivial]
    linarith
  · have := (abs_le.1 (hq x)).1
    simp only [add_mulVec, dotProduct_add, one_mulVec, star_trivial]
    linarith

end Matrix
