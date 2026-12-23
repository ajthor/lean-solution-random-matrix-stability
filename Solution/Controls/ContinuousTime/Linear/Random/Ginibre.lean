module

public import Solution.Controls.ContinuousTime.Linear.HurwitzLowDim
public import Solution.Controls.ContinuousTime.Linear.HurwitzOpen
public import Solution.Controls.ForMathlib.Probability.Distributions.GaussianReal
public import Solution.Controls.ForMathlib.Probability.Distributions.GinibreSymmetry
public import Solution.Controls.ForMathlib.Probability.IndepFun

/-!
# Probability that a real Ginibre matrix is Hurwitz

For the real Ginibre ensemble `ginibreReal` of `n × n` matrices with independent standard
Gaussian entries, Calafiore and Dabbene (Problem 2.2 in Blondel and Megretski, *Unsolved Problems
in Mathematical Systems and Control Theory*) ask for the probability that the matrix is Hurwitz.
Their Monte Carlo estimates are `0.500, 0.250, 0.104, 0.037, 0.011, 0.003` for `n = 1, …, 6`. Here
the values for `n = 1` and `n = 2` are computed exactly. Problem 2 of the entry asks for every
`n` and is not solved.

## Main results

* `ProbabilityTheory.ginibreReal_isHurwitz_one`: for `n = 1` the probability is `1 / 2`.
* `ProbabilityTheory.ginibreReal_isHurwitz_two`: for `n = 2` the probability is `1 / 4`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

private instance : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

/-- For `n = 1` a Ginibre matrix is Hurwitz with probability `1 / 2`. -/
theorem ginibreReal_isHurwitz_one : ginibreReal (Fin 1) {A | A.IsHurwitz} = 1 / 2 := by
  have hm : Measurable fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have : {A : Matrix (Fin 1) (Fin 1) ℝ | A.IsHurwitz} = (fun A ↦ A 0 0) ⁻¹' Set.Iio 0 := by
    ext A
    simp [Matrix.isHurwitz_fin_one_iff]
  rw [this, ← Measure.map_apply hm measurableSet_Iio, ginibreReal_map_apply, gaussianReal_Iio_zero]

/-- The `n = 1` case of Problem 3 of Calafiore and Dabbene for the Gaussian ensemble only
(elementary); the other ensembles of the entry are not treated, even at `n = 1`. For a fixed
`1 × 1` matrix `A = [a]`, the matrix `A + X`, with `X` a standard Gaussian, is Hurwitz with
probability `Φ (-a)`, which is the standard Gaussian measure of `(-∞, -a)`. -/
theorem ginibreReal_add_isHurwitz_one (A : Matrix (Fin 1) (Fin 1) ℝ) :
    ((ginibreReal (Fin 1)).map (fun X ↦ A + X)) {B | B.IsHurwitz} =
      gaussianReal 0 1 (Set.Iio (-A 0 0)) := by
  have hm : Measurable fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hadd : Measurable fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ A + X := measurable_const_add A
  have hpre : (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ A + X) ⁻¹' {B | B.IsHurwitz} =
      (fun X ↦ X 0 0) ⁻¹' Set.Iio (-A 0 0) := by
    ext X
    simp [Matrix.isHurwitz_fin_one_iff, lt_neg_iff_add_neg']
  have hs : MeasurableSet {B : Matrix (Fin 1) (Fin 1) ℝ | B.IsHurwitz} :=
    Matrix.measurableSet_setOf_isHurwitz
  rw [Measure.map_apply hadd hs, hpre, ← Measure.map_apply hm measurableSet_Iio,
    ginibreReal_map_apply]

section Two

/-- For `n = 2` the trace of a Ginibre matrix is almost surely nonzero. -/
theorem ginibreReal_trace_eq_zero : ginibreReal (Fin 2) {A | A.trace = 0} = 0 := by
  have hind : IndepFun (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0)
      (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ -A 1 1) (ginibreReal (Fin 2)) :=
    ((iIndepFun_ginibreReal (Fin 2)).indepFun (i := (0, 0)) (j := (1, 1)) (by simp)).comp
      measurable_id measurable_neg
  have hm00 : Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hm11 : Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1 :=
    (measurable_pi_apply 1).comp (measurable_pi_apply 1)
  have := hind.measure_eq_eq_zero hm00.aemeasurable hm11.neg.aemeasurable (by
    intro a
    rw [ginibreReal_map_apply]
    exact measure_singleton a)
  convert this using 2
  ext A
  simp only [Matrix.trace_fin_two, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- For `n = 2` the determinant of a Ginibre matrix is almost surely nonzero. -/
theorem ginibreReal_det_eq_zero : ginibreReal (Fin 2) {A | A.det = 0} = 0 := by
  classical
  let S : Finset (Fin 2 × Fin 2) := {(0, 0)}
  let T : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0), (1, 1)}
  have hST : Disjoint S T := by decide
  have hmeas : ∀ p : Fin 2 × Fin 2, Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A p.1 p.2 :=
    fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hind := (iIndepFun_ginibreReal (Fin 2)).indepFun_finset S T hST hmeas
  let φ : (S → ℝ) → ℝ := fun v ↦ v ⟨(0, 0), by simp [S]⟩
  let ψ : (T → ℝ) → ℝ := fun v ↦ v ⟨(0, 1), by simp [T]⟩ * v ⟨(1, 0), by simp [T]⟩ /
    v ⟨(1, 1), by simp [T]⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := by
    refine Measurable.div (Measurable.mul ?_ ?_) ?_ <;> exact measurable_pi_apply _
  have hind' := hind.comp hφ hψ
  have h00 : Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0 := hmeas (0, 0)
  have h11 : Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1 := hmeas (1, 1)
  have hdiff : ginibreReal (Fin 2) {A | A 0 0 = A 0 1 * A 1 0 / A 1 1} = 0 := by
    refine hind'.measure_eq_eq_zero ((hφ.comp (measurable_pi_iff.2 fun i ↦ hmeas i)).aemeasurable)
      ((hψ.comp (measurable_pi_iff.2 fun i ↦ hmeas i)).aemeasurable) ?_
    intro a
    change (ginibreReal (Fin 2)).map (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) {a} = 0
    rw [ginibreReal_map_apply]
    exact measure_singleton a
  have h11z : ginibreReal (Fin 2) {A | A 1 1 = 0} = 0 := by
    have := ginibreReal_map_apply (n := Fin 2) 1 1
    have e : {A : Matrix (Fin 2) (Fin 2) ℝ | A 1 1 = 0} = (fun A ↦ A 1 1) ⁻¹' {0} := rfl
    rw [e, ← Measure.map_apply h11 (measurableSet_singleton 0), this]
    exact measure_singleton 0
  refine measure_mono_null (fun A hA ↦ ?_) (measure_union_null hdiff h11z)
  simp only [Set.mem_ofPred_eq, Matrix.det_fin_two] at hA
  by_cases h : A 1 1 = 0
  · exact Or.inr h
  · left
    simp only [Set.mem_ofPred_eq]
    field_simp
    linarith

private lemma measurable_trace_fin_two : Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.trace := by
  simp only [Matrix.trace_fin_two]
  have h : ∀ i j : Fin 2, Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j :=
    fun i j ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact (h 0 0).add (h 1 1)

private lemma measurable_det_fin_two : Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.det := by
  simp only [Matrix.det_fin_two]
  have h : ∀ i j : Fin 2, Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j :=
    fun i j ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- For `n = 2` a Ginibre matrix has positive determinant with probability `1 / 2`. -/
theorem ginibreReal_det_pos : ginibreReal (Fin 2) {A | 0 < A.det} = 1 / 2 := by
  have hsum := measure_lt_add_eq_add_gt (ginibreReal (Fin 2)) measurable_det_fin_two
  have hswap : ginibreReal (Fin 2) {A | A.det < 0} = ginibreReal (Fin 2) {A | 0 < A.det} := by
    have hm : Measurable fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
        A.submatrix (Equiv.swap (0 : Fin 2) 1) id :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
    have hpre : ginibreReal (Fin 2) ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
        A.submatrix (Equiv.swap (0 : Fin 2) 1) id) ⁻¹' {A | 0 < A.det}) =
        ginibreReal (Fin 2) {A | 0 < A.det} := by
      rw [← Measure.map_apply hm (measurableSet_lt measurable_const measurable_det_fin_two),
        map_submatrix_ginibreReal]
    rw [← hpre]
    congr 1
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.det_permute,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp
  rw [ginibreReal_det_eq_zero, hswap, add_zero, ← two_mul] at hsum
  exact (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2 hsum

/-- **Probability of stability of a `2 × 2` Ginibre matrix.** The real Ginibre ensemble of
`2 × 2` matrices is Hurwitz with probability `1 / 4`, matching the Monte Carlo estimate `0.250` of
Calafiore and Dabbene. The proof uses that a `2 × 2` matrix is Hurwitz iff its trace is negative
and its determinant positive, that negating the matrix preserves the ensemble and the determinant
and flips the trace, and that swapping the rows preserves the ensemble and flips the determinant. -/
theorem ginibreReal_isHurwitz_two : ginibreReal (Fin 2) {A | A.IsHurwitz} = 1 / 4 := by
  have hT := measurable_trace_fin_two
  have hD := measurable_det_fin_two
  have hset : {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsHurwitz} = {A | A.trace < 0 ∧ 0 < A.det} := by
    ext A
    simp [Matrix.isHurwitz_fin_two_iff]
  have hs1 : MeasurableSet {A : Matrix (Fin 2) (Fin 2) ℝ | A.trace < 0 ∧ 0 < A.det} :=
    (measurableSet_lt hT measurable_const).inter (measurableSet_lt measurable_const hD)
  have hs2 : MeasurableSet {A : Matrix (Fin 2) (Fin 2) ℝ | 0 < A.trace ∧ 0 < A.det} :=
    (measurableSet_lt measurable_const hT).inter (measurableSet_lt measurable_const hD)
  have hneg : ginibreReal (Fin 2) {A | A.trace < 0 ∧ 0 < A.det} =
      ginibreReal (Fin 2) {A | 0 < A.trace ∧ 0 < A.det} := by
    have hpre : ginibreReal (Fin 2) ((fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ -A) ⁻¹'
        {A | 0 < A.trace ∧ 0 < A.det}) = ginibreReal (Fin 2) {A | 0 < A.trace ∧ 0 < A.det} := by
      rw [← Measure.map_apply measurable_neg hs2, map_neg_ginibreReal]
    rw [← hpre]
    congr 1
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.det_neg, Matrix.trace_neg]
    simp
  have hdet : {A : Matrix (Fin 2) (Fin 2) ℝ | 0 < A.det} =
      ({A | A.trace < 0 ∧ 0 < A.det} ∪ {A | 0 < A.trace ∧ 0 < A.det}) ∪
        {A | A.trace = 0 ∧ 0 < A.det} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    rcases lt_trichotomy A.trace 0 with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have hE : ginibreReal (Fin 2) {A | A.trace = 0 ∧ 0 < A.det} = 0 :=
    measure_mono_null (fun A hA ↦ hA.1) ginibreReal_trace_eq_zero
  have hdisj : Disjoint {A : Matrix (Fin 2) (Fin 2) ℝ | A.trace < 0 ∧ 0 < A.det}
      {A | 0 < A.trace ∧ 0 < A.det} := by
    rw [Set.disjoint_left]
    intro A h1 h2
    exact absurd h1.1 (not_lt.2 h2.1.le)
  have h := ginibreReal_det_pos
  have hU : ginibreReal (Fin 2) ({A | A.trace < 0 ∧ 0 < A.det} ∪ {A | 0 < A.trace ∧ 0 < A.det} ∪
      {A | A.trace = 0 ∧ 0 < A.det}) =
      ginibreReal (Fin 2) {A | A.trace < 0 ∧ 0 < A.det} +
        ginibreReal (Fin 2) {A | 0 < A.trace ∧ 0 < A.det} := by
    refine le_antisymm ?_ (by
      rw [← measure_union hdisj hs2]
      exact measure_mono Set.subset_union_left)
    calc _ ≤ ginibreReal (Fin 2) ({A | A.trace < 0 ∧ 0 < A.det} ∪ {A | 0 < A.trace ∧ 0 < A.det}) +
          ginibreReal (Fin 2) {A | A.trace = 0 ∧ 0 < A.det} := measure_union_le _ _
      _ = _ := by rw [hE, add_zero, measure_union hdisj hs2]
  rw [hdet, hU, ← hneg, ← two_mul] at h
  rw [hset]
  refine (ENNReal.eq_div_iff (by norm_num) (by finiteness)).2 ?_
  have h4 : (2 : ENNReal) * (2 * ginibreReal (Fin 2) {A | A.trace < 0 ∧ 0 < A.det}) =
      2 * (1 / 2) := by
    rw [h]
  rw [← mul_assoc] at h4
  rw [mul_comm]
  calc _ = 2 * 2 * ginibreReal (Fin 2) {A | A.trace < 0 ∧ 0 < A.det} := by ring
    _ = 1 := by rw [h4, one_div]; exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

end Two

end ProbabilityTheory
