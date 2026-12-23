module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Hurwitz matrices

A real square matrix `A` is Hurwitz when every eigenvalue of `A`, over `ℂ`, has negative real part.
This is the condition under which every solution of the linear differential equation `ẋ = A x`
tends to `0`; that characterization is not proved here. This library uses the notion only as a
property of matrices: it does not set up solutions of linear differential equations.

The eigenvalues over `ℂ` are the elements of the spectrum of the complexified matrix
`A.map (algebraMap ℝ ℂ)`, equivalently the complex roots of the characteristic polynomial of `A`.

## Main definitions

* `Matrix.IsHurwitz A`: every complex eigenvalue of the real square matrix `A` has negative real
  part.

## Main results

* `Matrix.isHurwitz_diagonal_iff`: a diagonal matrix is Hurwitz if and only if its diagonal entries
  are negative.
* `Matrix.IsHurwitz.det_ne_zero`: a Hurwitz matrix is invertible.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `A` is Hurwitz, or Hurwitz stable, when every eigenvalue of `A` over `ℂ`
has negative real part: every `z` in the spectrum of the complexified matrix
`A.map (algebraMap ℝ ℂ)` has `z.re < 0`. This is the stability condition for the continuous-time
system `ẋ = A x`. The matrix with no rows (`n` empty) is Hurwitz, as it has no eigenvalues. -/
def IsHurwitz (A : Matrix n n ℝ) : Prop :=
  ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re < 0

/-- An equivalent formulation with the characteristic polynomial: `A` is Hurwitz if and only if
every complex root of the characteristic polynomial of `A` has negative real part. -/
theorem isHurwitz_iff_charpoly {A : Matrix n n ℝ} :
    A.IsHurwitz ↔ ∀ z : ℂ, (A.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z.re < 0 := by
  refine forall_congr' fun z ↦ ?_
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map]

/-- A diagonal matrix is Hurwitz if and only if all its diagonal entries are negative. -/
theorem isHurwitz_diagonal_iff {d : n → ℝ} : (diagonal d).IsHurwitz ↔ ∀ i, d i < 0 := by
  rw [IsHurwitz, diagonal_map (map_zero _), spectrum_diagonal]
  simp

/-- A scalar matrix `c • 1` with at least one row is Hurwitz if and only if `c < 0`. -/
theorem isHurwitz_smul_one_iff [Nonempty n] {c : ℝ} : (c • 1 : Matrix n n ℝ).IsHurwitz ↔ c < 0 := by
  rw [← diagonal_one, ← diagonal_smul, isHurwitz_diagonal_iff]
  simp

/-- A Hurwitz matrix is invertible: `0` has real part `0`, so it is not an eigenvalue. -/
theorem IsHurwitz.det_ne_zero {A : Matrix n n ℝ} (h : A.IsHurwitz) : A.det ≠ 0 := by
  have h0 : (0 : ℂ) ∉ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := fun h0 ↦ (h 0 h0).false
  rw [spectrum.zero_notMem_iff, isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, isUnit_iff_ne_zero] at h0
  exact fun hA ↦ h0 (by simp [hA])

/-- `-1` is Hurwitz in every dimension. -/
example : (-1 : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  simpa using (isHurwitz_smul_one_iff (n := Fin 3) (c := -1)).2 (by norm_num)

/-- The zero matrix with at least one row is not Hurwitz: its eigenvalue `0` has real part `0`. -/
example : ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := fun h ↦
  h.det_ne_zero (by simp)

/-- The rotation generator `!![0, 1; -1, 0]` is not Hurwitz: its eigenvalues `± i` lie on the
imaginary axis. The system `ẋ = A x` oscillates without decaying. -/
example : ¬ (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  intro h
  have := h Complex.I (by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two]
    simp [trace_fin_two, det_fin_two])
  simp at this

/-- The classic false claim "a matrix with negative diagonal entries is Hurwitz" fails:
`!![-1, 3; 3, -1]` has negative diagonal and negative trace, but the eigenvalue `2`. -/
example : ¬ (!![-1, 3; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  intro h
  have := h 2 (by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_fin_two]
    simp [trace_fin_two, det_fin_two]
    norm_num)
  norm_num at this

end Matrix
