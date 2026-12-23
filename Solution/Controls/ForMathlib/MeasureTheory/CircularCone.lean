module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The fraction of the unit ball in `ℝ³` taken by a circular cone of half-angle `π / 4`
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped intervalIntegral ProbabilityTheory

namespace MeasureTheory

/-- The open circular cone `{y | y 0 < 0, ‖(y 1, y 2)‖ < |y 0|}` in `ℝ³` around the negative first
axis, of half-angle `π / 4`. -/
private def circularCone : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 < 0 ∧ y 1 ^ 2 + y 2 ^ 2 < y 0 ^ 2}

private theorem norm_le_sqrt_iff (x : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : 0 ≤ a) :
    ‖x‖ ≤ Real.sqrt a ↔ x 0 ^ 2 + x 1 ^ 2 ≤ a := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_sqrt_iff ha]
  simp [Fin.sum_univ_two]

private theorem norm_lt_sqrt_iff (x : EuclideanSpace ℝ (Fin 2)) {a : ℝ} :
    ‖x‖ < Real.sqrt a ↔ x 0 ^ 2 + x 1 ^ 2 < a := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt_sqrt_iff (by positivity)]
  simp [Fin.sum_univ_two]

/-- The volume of the disc `{w | w 0 ^ 2 + w 1 ^ 2 ≤ a}` in `ℝ²` is `a` times the volume of the unit
disc. -/
theorem volume_setOf_sq_add_sq_le (a : ℝ) :
    (volume : Measure (Fin 2 → ℝ)) {w | w 0 ^ 2 + w 1 ^ 2 ≤ a} =
      ENNReal.ofReal a * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rcases lt_or_ge a 0 with ha | ha
  · have : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ a} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    simp [this, ENNReal.ofReal_of_nonpos ha.le]
  · have hset : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ a} =
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt a) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
      rw [norm_le_sqrt_iff x ha]
      rfl
    rw [← hmp.measure_preimage_equiv, hset, Measure.addHaar_closedBall _ _ (Real.sqrt_nonneg a)]
    simp [finrank_euclideanSpace, Real.sq_sqrt ha]

/-- The volume of the open disc `{w | w 0 ^ 2 + w 1 ^ 2 < a}` in `ℝ²` is `a` times the volume of the
unit disc. -/
theorem volume_setOf_sq_add_sq_lt (a : ℝ) :
    (volume : Measure (Fin 2 → ℝ)) {w | w 0 ^ 2 + w 1 ^ 2 < a} =
      ENNReal.ofReal a * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  rcases lt_or_ge a 0 with ha | ha
  · have : {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < a} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    simp [this, ENNReal.ofReal_of_nonpos ha.le]
  · have hset : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < a} =
        ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt a) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_ball_zero_iff]
      rw [norm_lt_sqrt_iff x]
      rfl
    rw [← hmp.measure_preimage_equiv, hset, Measure.addHaar_ball _ _ (Real.sqrt_nonneg a)]
    simp [finrank_euclideanSpace, Real.sq_sqrt ha]

/-- Splitting off the first coordinate of `ℝ³`. -/
private noncomputable def splitFirst : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0)

private theorem measurePreserving_splitFirst : MeasurePreserving splitFirst volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

private theorem splitFirst_symm_zero (u : ℝ) (w : Fin 2 → ℝ) : splitFirst.symm (u, w) 0 = u := rfl

private theorem splitFirst_symm_one (u : ℝ) (w : Fin 2 → ℝ) : splitFirst.symm (u, w) 1 = w 0 := rfl

private theorem splitFirst_symm_two (u : ℝ) (w : Fin 2 → ℝ) : splitFirst.symm (u, w) 2 = w 1 := rfl

/-- **Slicing.** The volume of a measurable set in `ℝ³` is the integral over the first coordinate of
the areas of its slices. -/
private theorem volume_eq_lintegral_slice {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : MeasurableSet T) :
    volume T = ∫⁻ u : ℝ, volume {w : Fin 2 → ℝ | splitFirst.symm (u, w) ∈ T} := by
  conv_lhs => rw [show T = splitFirst ⁻¹' (splitFirst.symm ⁻¹' T) by ext x; simp]
  rw [measurePreserving_splitFirst.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_apply (splitFirst.symm.measurable hT)]
  rfl

/-- The integral of the nonnegative continuous function `f` over `[a, b]`, as a lower integral of
the function that is `f` on `[a, b]` and zero elsewhere. -/
private theorem lintegral_indicator_Icc_ofReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x, (Icc a b).indicator (fun x ↦ ENNReal.ofReal (f x)) x =
      ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn))]

/-- The integral of `1 - u ^ 2`, as a lower integral over the real line. -/
private theorem lintegral_one_sub_sq :
    ∫⁻ u : ℝ, ENNReal.ofReal (1 - u ^ 2) = ENNReal.ofReal (4 / 3) := by
  have h : ∀ u : ℝ, ENNReal.ofReal (1 - u ^ 2) =
      (Icc (-1 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (1 - u ^ 2)) u := fun u ↦ by
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      refine ENNReal.ofReal_of_nonpos ?_
      simp only [mem_Icc, not_and_or, not_le] at hu
      rcases hu with hu | hu <;> nlinarith
  rw [lintegral_congr h]
  rw [lintegral_indicator_Icc_ofReal (by norm_num) (by fun_prop)
    (fun x hx ↦ by nlinarith [hx.1, hx.2])]
  congr 1
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [integral_pow]
  norm_num

/-- The integral of `min (u ^ 2) (1 - u ^ 2)` over negative `u`, as a lower integral. -/
private theorem lintegral_min_sq :
    ∫⁻ u : ℝ, (Iio 0).indicator (fun u ↦ ENNReal.ofReal (min (u ^ 2) (1 - u ^ 2))) u =
      ENNReal.ofReal (2 / 3 - (2 / 3) * (Real.sqrt 2 / 2)) := by
  have h : ∀ u : ℝ, (Iio 0).indicator (fun u ↦ ENNReal.ofReal (min (u ^ 2) (1 - u ^ 2))) u =
      (Icc (-1 : ℝ) 0).indicator (fun u ↦ ENNReal.ofReal (min (u ^ 2) (1 - u ^ 2))) u := fun u ↦ by
    by_cases hu : u < 0
    · by_cases hu1 : -1 ≤ u
      · rw [indicator_of_mem (show u ∈ Iio 0 from hu), indicator_of_mem (show u ∈ Icc (-1 : ℝ) 0
          from ⟨hu1, hu.le⟩)]
      · rw [indicator_of_mem (show u ∈ Iio 0 from hu), indicator_of_notMem
          (show u ∉ Icc (-1 : ℝ) 0 from fun h ↦ hu1 h.1)]
        refine ENNReal.ofReal_of_nonpos ?_
        push Not at hu1
        exact (min_le_right _ _).trans (by nlinarith)
    · by_cases hu0 : u = 0
      · subst hu0
        simp
      · rw [indicator_of_notMem (show u ∉ Iio 0 from hu), indicator_of_notMem
          (show u ∉ Icc (-1 : ℝ) 0 from fun h ↦ hu0 (le_antisymm h.2 (not_lt.1 hu)))]
  rw [lintegral_congr h]
  rw [lintegral_indicator_Icc_ofReal (by norm_num) (by fun_prop) (fun x hx ↦ le_min (sq_nonneg _)
    (by nlinarith [hx.1, hx.2]))]
  congr 1
  have hs : (0:ℝ) < Real.sqrt 2 / 2 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt 2 / 2 with hsdef
  have hss : s ^ 2 = 1 / 2 := by rw [hsdef]; nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -s)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have e1 : ∫ u in (-1:ℝ)..(-s), min (u ^ 2) (1 - u ^ 2) = ∫ u in (-1:ℝ)..(-s), (1 - u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    refine min_eq_right ?_
    nlinarith [hu.1, hu.2]
  have e2 : ∫ u in (-s)..(0:ℝ), min (u ^ 2) (1 - u ^ 2) = ∫ u in (-s)..(0:ℝ), u ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hu
    refine min_eq_left ?_
    nlinarith [hu.1, hu.2]
  rw [e1, e2, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [integral_pow]
  nlinarith [hss]

private theorem measurableSet_circularCone : MeasurableSet circularCone := by
  have hc : ∀ i : Fin 3, Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ y i := fun i ↦
    (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  exact (measurableSet_lt (hc 0) measurable_const).inter
    (measurableSet_lt (((hc 1).pow_const 2).add ((hc 2).pow_const 2)) ((hc 0).pow_const 2))

private theorem mem_closedBall_fin_three (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, ← Real.sqrt_one,
    Real.sqrt_le_sqrt_iff (by norm_num)]
  simp [Fin.sum_univ_three]

private theorem measurableSet_closedBall_fin_three :
    MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isClosed_closedBall.measurableSet

/-- The volume of the closed unit ball in `ℝ³` in terms of the volume `ω` of the unit disc.

Mathlib's `EuclideanSpace.volume_closedBall` gives the same ratio through Gamma functions. The
slicing argument is kept because the same slices compute the volume of the cone in
`volume_closedBall_inter_circularCone`, and it avoids evaluating `Γ (5 / 2)`. -/
private theorem volume_closedBall_fin_three :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ENNReal.ofReal (4 / 3) * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [volume_eq_lintegral_slice measurableSet_closedBall_fin_three]
  have h : ∀ u : ℝ, volume {w : Fin 2 → ℝ | splitFirst.symm (u, w) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} =
      ENNReal.ofReal (1 - u ^ 2) * volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    fun u ↦ by
    rw [← volume_setOf_sq_add_sq_le]
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, mem_closedBall_fin_three, splitFirst_symm_zero,
      splitFirst_symm_one, splitFirst_symm_two]
    constructor <;> intro h <;> linarith
  simp_rw [h]
  rw [lintegral_mul_const' _ _ measure_closedBall_lt_top.ne, lintegral_one_sub_sq]

/-- The volume of the part of the unit ball in `ℝ³` inside the circular cone. -/
private theorem volume_closedBall_inter_circularCone :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ circularCone) =
      ENNReal.ofReal (2 / 3 - (2 / 3) * (Real.sqrt 2 / 2)) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [volume_eq_lintegral_slice
    (measurableSet_closedBall_fin_three.inter measurableSet_circularCone)]
  have h : ∀ u : ℝ, volume {w : Fin 2 → ℝ | splitFirst.symm (u, w) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ circularCone} =
      (Iio 0).indicator (fun u ↦ ENNReal.ofReal (min (u ^ 2) (1 - u ^ 2))) u *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun u ↦ by
    by_cases hu : u < 0
    · rw [indicator_of_mem (show u ∈ Iio 0 from hu)]
      rcases le_or_gt (u ^ 2) (1 - u ^ 2) with hm | hm
      · rw [min_eq_left hm, ← volume_setOf_sq_add_sq_lt]
        congr 1
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_fin_three, circularCone,
          splitFirst_symm_zero, splitFirst_symm_one, splitFirst_symm_two]
        constructor
        · rintro ⟨-, -, h⟩; linarith
        · intro h; exact ⟨by nlinarith, hu, by linarith⟩
      · rw [min_eq_right hm.le, ← volume_setOf_sq_add_sq_le]
        congr 1
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_fin_three, circularCone,
          splitFirst_symm_zero, splitFirst_symm_one, splitFirst_symm_two]
        constructor
        · rintro ⟨h, -, -⟩; linarith
        · intro h; exact ⟨by linarith, hu, by linarith⟩
    · rw [indicator_of_notMem (show u ∉ Iio 0 from hu)]
      have : {w : Fin 2 → ℝ | splitFirst.symm (u, w) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ circularCone} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, circularCone, splitFirst_symm_zero,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h, -⟩
        exact hu h
      rw [this]
      simp
  simp_rw [h]
  rw [lintegral_mul_const' _ _ measure_closedBall_lt_top.ne, lintegral_min_sq]

/-- **The cone of half-angle `π / 4` takes the fraction `(2 - √2) / 4` of the unit ball.** This is
the ratio `(1 - cos (π / 4)) / 2` of the area of a spherical cap of half-angle `π / 4` to the
area of the sphere, proved here by slicing, without spherical coordinates. -/
theorem cond_closedBall_circularCone :
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))[|closedBall 0 1]
        {y | y 0 < 0 ∧ y 1 ^ 2 + y 2 ^ 2 < y 0 ^ 2} =
      ENNReal.ofReal ((2 - Real.sqrt 2) / 4) := by
  change (volume : Measure (EuclideanSpace ℝ (Fin 3)))[|closedBall 0 1] circularCone = _
  have hω0 : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  have hω : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  rw [ProbabilityTheory.cond_apply measurableSet_closedBall_fin_three,
    volume_closedBall_fin_three, volume_closedBall_inter_circularCone,
    ENNReal.mul_inv (Or.inr hω) (Or.inr hω0)]
  have key := ENNReal.inv_mul_cancel hω0 hω
  calc _ = (ENNReal.ofReal (4 / 3))⁻¹ * ENNReal.ofReal (2 / 3 - 2 / 3 * (Real.sqrt 2 / 2)) *
        ((volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))⁻¹ *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by ring
    _ = _ := by
      rw [key, mul_one, ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end MeasureTheory
