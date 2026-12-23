module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sign probabilities of a standard Gaussian

A real random variable is negative, zero, or positive, and a standard Gaussian is negative with
probability `1 / 2`. The density of a standard Gaussian is `exp (-x ^ 2 / 2) / √(2 π)`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The density of the standard Gaussian is `exp (-x ^ 2 / 2) / √(2 π)`. -/
theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = Real.exp (-x ^ 2 / 2) / √(2 * Real.pi) := by
  simp [gaussianPDFReal, div_eq_inv_mul]

/-- A real function of a probability space is negative, zero, or positive, with the three
probabilities adding up to one. -/
theorem measure_lt_add_eq_add_gt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) :
    μ {a | f a < 0} + μ {a | f a = 0} + μ {a | 0 < f a} = 1 := by
  have h1 : MeasurableSet {a | f a < 0} := measurableSet_lt hf measurable_const
  have h2 : MeasurableSet {a | f a = 0} := measurableSet_eq_fun hf measurable_const
  have h3 : MeasurableSet {a | 0 < f a} := measurableSet_lt measurable_const hf
  rw [← measure_union (by grind) h2,
    ← measure_union (by grind) h3, ← measure_univ (μ := μ)]
  congr 1
  ext a
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases lt_trichotomy (f a) 0 with h | h | h <;> simp [h]

private instance : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

/-- A standard Gaussian is negative with probability `1 / 2`. -/
theorem gaussianReal_Iio_zero : gaussianReal 0 1 (Set.Iio 0) = 1 / 2 := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : gaussianReal 0 1 (Set.Iio 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have h := measure_lt_add_eq_add_gt (gaussianReal 0 1) (f := fun x : ℝ ↦ x) measurable_id
  have h0 : gaussianReal 0 1 {x : ℝ | x = 0} = 0 := by
    rw [Set.ofPred_eq_eq_singleton]
    exact measure_singleton 0
  have hI : gaussianReal 0 1 {x : ℝ | 0 < x} = gaussianReal 0 1 (Set.Iio 0) := h1.symm
  have hJ : gaussianReal 0 1 {x : ℝ | x < 0} = gaussianReal 0 1 (Set.Iio 0) := rfl
  rw [h0, hI, hJ, add_zero, ← two_mul] at h
  exact (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 (h)

end ProbabilityTheory
