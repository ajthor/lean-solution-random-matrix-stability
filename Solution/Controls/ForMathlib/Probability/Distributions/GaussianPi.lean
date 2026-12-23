module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The standard Gaussian has a radial density

The product measure of `ι`-many standard Gaussians on `ι → ℝ` has density
`(2π)^(-card ι / 2) * exp (-‖x‖² / 2)` with respect to Lebesgue measure, a decreasing function of
the Euclidean norm `√(∑ i, x i ^ 2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The product of standard Gaussians on `ι → ℝ` is Lebesgue measure with the product density. -/
theorem pi_gaussianReal_eq_withDensity :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) =
      (volume : Measure (ι → ℝ)).withDensity fun x ↦ ∏ i, gaussianPDF 0 1 (x i) := by
  refine Measure.pi_eq (μ := fun _ : ι ↦ gaussianReal 0 1) fun s hs ↦ ?_
  have hpdf : ∀ y, gaussianPDF 0 1 y = ENNReal.ofReal (gaussianPDFReal 0 1 y) := fun y ↦ rfl
  have hint : ∀ i, Integrable ((s i).indicator (gaussianPDFReal 0 1)) :=
    fun i ↦ (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn : ∀ i y, 0 ≤ (s i).indicator (gaussianPDFReal 0 1) y := fun i y ↦
    Set.indicator_nonneg (fun z _ ↦ gaussianPDFReal_nonneg 0 1 z) y
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have h1 : ∀ x : ι → ℝ, (Set.univ.pi s).indicator (fun x ↦ ∏ i, gaussianPDF 0 1 (x i)) x =
      ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hnn i _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hx i trivial), hpdf]
    · obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        simpa [Set.mem_pi] using hx
      rw [Set.indicator_of_notMem hx]
      symm
      rw [ENNReal.ofReal_eq_zero]
      refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _))
  simp_rw [h1]
  rw [show (volume : Measure (ι → ℝ)) = Measure.pi fun _ ↦ volume from rfl]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun i ↦ hint i)
    (Filter.Eventually.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hnn i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ integral_nonneg (hnn i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hs i), gaussianReal_of_var_ne_zero _ one_ne_zero,
    withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal 0 1).integrableOn)
    (Filter.Eventually.of_forall fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
  rfl

/-- Transport of a density along the identification of `ι → ℝ` with the Euclidean space. -/
theorem map_toLp_withDensity {F : (ι → ℝ) → ENNReal} (hF : Measurable F) :
    ((volume : Measure (ι → ℝ)).withDensity F).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity fun x ↦ F (WithLp.ofLp x) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι
  refine Measure.ext fun T hT ↦ ?_
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
  rw [Measure.map_apply hm hT, withDensity_apply _ (hm hT), withDensity_apply _ hT]
  have := hmp.setLIntegral_comp_preimage (s := WithLp.toLp 2 ⁻¹' T) (hm hT) hF
  have hpre : (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹' (WithLp.toLp 2 ⁻¹' T) = T := by
    ext x
    simp
  rw [hpre] at this
  exact this.symm

/-- The standard Gaussian measure on Euclidean space has the radial density
`(2π)^(-card ι / 2) * exp (-‖x‖² / 2)` with respect to Lebesgue measure. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity fun x ↦
        ENNReal.ofReal (((√(2 * Real.pi))⁻¹) ^ Fintype.card ι * Real.exp (-(‖x‖ ^ 2) / 2)) := by
  rw [← map_pi_eq_stdGaussian]
  have hF : Measurable fun x : ι → ℝ ↦ ∏ i, gaussianPDF 0 1 (x i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  rw [pi_gaussianReal_eq_withDensity, map_toLp_withDensity hF]
  congr 1
  funext x
  simp only [gaussianPDF, gaussianPDFReal_def]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq]
  congr 2
  · simp
  · rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    simp [Finset.sum_div]

end ProbabilityTheory
