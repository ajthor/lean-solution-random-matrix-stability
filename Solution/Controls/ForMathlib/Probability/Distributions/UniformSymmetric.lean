module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The uniform distribution on a set of symmetric matrices

A real symmetric `n × n` matrix is determined by its entries on and above the diagonal, so the
symmetric matrices are identified with the space `{p : n × n // p.1 ≤ p.2} → ℝ` of upper-triangle
coordinates. The uniform distribution on a set `s` of symmetric matrices is the normalized
restriction to `s` of Lebesgue measure in these coordinates. Any other linear identification of
the symmetric matrices with a coordinate space gives the same distribution, by
`ProbabilityTheory.uniformSymmetric_eq_of_linearEquiv`, because a linear change of coordinates
scales Lebesgue measure by a constant.

## Main definitions

* `ProbabilityTheory.uniformSymmetric s`: the uniform distribution on a set `s` of symmetric
  matrices.

## Main results

* `ProbabilityTheory.uniformSymmetric_eq_of_linearEquiv`: the distribution does not depend on the
  choice of linear coordinates.
* `ProbabilityTheory.map_uniformSymmetric_fin_one`: for `1 × 1` matrices it is the uniform
  distribution on a set of real numbers.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- Conditioning a measure on a set is unchanged when the measure is scaled by a positive finite
constant. -/
lemma cond_smul {μ : Measure Ω} {c : ENNReal} (hc : c ≠ 0) (hc' : c ≠ ⊤) (s : Set Ω) :
    (c • μ)[|s] = μ[|s] := by
  simp only [cond, smul_apply, Measure.restrict_smul, smul_smul, smul_eq_mul]
  congr 1
  rw [ENNReal.mul_inv (.inl hc) (.inl hc'), mul_comm c⁻¹, mul_assoc, ENNReal.inv_mul_cancel hc hc',
    mul_one]

/-- The image of the measure `μ` conditioned on the preimage `f ⁻¹' t` is the image measure
conditioned on `t`. -/
lemma map_cond_preimage {μ : Measure Ω} {f : Ω → Ω'} (hf : Measurable f) {t : Set Ω'}
    (ht : MeasurableSet t) : (μ[|f ⁻¹' t]).map f = (μ.map f)[|t] := by
  rw [cond, cond, Measure.map_smul, Measure.map_apply hf ht, Measure.restrict_map hf ht]
  exact hf.aemeasurable

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The symmetric matrix with upper-triangle coordinates `v`: its entries `(i, j)` and `(j, i)`
are both `v (min i j, max i j)`. -/
private noncomputable def symmetricOfUpper : ({p : n × n // p.1 ≤ p.2} → ℝ) →ₗ[ℝ] Matrix n n ℝ where
  toFun v := Matrix.of fun i j ↦ v ⟨(min i j, max i j), min_le_max⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] in
private lemma measurable_symmetricOfUpper : Measurable (symmetricOfUpper (n := n)) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- The uniform distribution on a set `s` of real symmetric `n × n` matrices: Lebesgue measure in
the upper-triangle coordinates `(A i j)_{i ≤ j}`, pushed to matrices, conditioned on `s` (that is,
restricted to `s` and normalized). The set `s` should consist of symmetric matrices of positive,
finite volume. If the symmetric matrices in `s` have volume `0` or infinite volume, the result is
the zero measure; if `s` also contains nonsymmetric matrices, they are ignored. The uniform
distributions `USF_n` and `USρ_n` of Calafiore and Dabbene are
`uniformSymmetric {A | ∑ i, ∑ j, A i j ^ 2 ≤ 1}` and
`uniformSymmetric {A | ∀ z ∈ spectrum ℝ A, |z| ≤ 1}`. -/
noncomputable def uniformSymmetric (s : Set (Matrix n n ℝ)) : Measure (Matrix n n ℝ) :=
  (volume.map fun v : {p : n × n // p.1 ≤ p.2} → ℝ ↦
    Matrix.of fun i j ↦ v ⟨(min i j, max i j), min_le_max⟩)[|s]

/-- The uniform distribution on a set of symmetric matrices does not depend on the linear
coordinates used: for every invertible linear change `L` of the upper-triangle coordinates,
pushing Lebesgue measure through `L` and then to matrices gives the same conditioned measure. -/
theorem uniformSymmetric_eq_of_linearEquiv
    (L : ({p : n × n // p.1 ≤ p.2} → ℝ) ≃ₗ[ℝ] ({p : n × n // p.1 ≤ p.2} → ℝ))
    (s : Set (Matrix n n ℝ)) :
    (volume.map fun v ↦ Matrix.of fun i j ↦ L v ⟨(min i j, max i j), min_le_max⟩)[|s] =
      uniformSymmetric s := by
  have hL : LinearMap.det L.toLinearMap ≠ 0 := L.isUnit_det'.ne_zero
  have hcomp : (fun v ↦ Matrix.of fun i j ↦ L v ⟨(min i j, max i j), min_le_max⟩) =
      symmetricOfUpper ∘ L.toLinearMap := rfl
  rw [hcomp, ← Measure.map_map measurable_symmetricOfUpper
    L.toLinearMap.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hL, Measure.map_smul,
    cond_smul (by simpa using hL) ENNReal.ofReal_ne_top]
  · rfl
  · exact measurable_symmetricOfUpper.aemeasurable

/-- A hand-solved case. For `1 × 1` matrices, the upper-triangle coordinate is the single entry,
so the entry of a matrix drawn from `uniformSymmetric {A | A 0 0 ∈ t}` is uniformly distributed on
the set `t` of real numbers. -/
theorem map_uniformSymmetric_fin_one {t : Set ℝ} (ht : MeasurableSet t) :
    (uniformSymmetric {A : Matrix (Fin 1) (Fin 1) ℝ | A 0 0 ∈ t}).map (fun A ↦ A 0 0) =
      volume[|t] := by
  have hm : Measurable fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have : Unique {p : Fin 1 × Fin 1 // p.1 ≤ p.2} :=
    ⟨⟨⟨(0, 0), le_rfl⟩⟩, fun p ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _))⟩
  rw [uniformSymmetric, show {A : Matrix (Fin 1) (Fin 1) ℝ | A 0 0 ∈ t} = (fun A ↦ A 0 0) ⁻¹' t
    from rfl, map_cond_preimage hm ht]
  change ((volume.map (symmetricOfUpper (n := Fin 1))).map _)[|t] = _
  rw [Measure.map_map hm measurable_symmetricOfUpper]
  have hf : (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) ∘ symmetricOfUpper =
      MeasurableEquiv.funUnique {p : Fin 1 × Fin 1 // p.1 ≤ p.2} ℝ := by
    funext v
    exact congrArg v (Subsingleton.elim _ _)
  rw [hf]
  congr 1
  convert (volume_preserving_funUnique {p : Fin 1 × Fin 1 // p.1 ≤ p.2} ℝ).map_eq

end ProbabilityTheory
