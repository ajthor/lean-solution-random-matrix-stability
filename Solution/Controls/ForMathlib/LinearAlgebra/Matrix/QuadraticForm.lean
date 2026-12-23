module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The quadratic form of a matrix and of its symmetric part
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The quadratic form of a real matrix equals that of its symmetric part. -/
theorem dotProduct_mulVec_symmetricPart (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x = x ⬝ᵥ A *ᵥ x := by
  have h : x ⬝ᵥ Aᵀ *ᵥ x = x ⬝ᵥ A *ᵥ x := by
    rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h]
  simp only [smul_eq_mul]
  ring

end Matrix
