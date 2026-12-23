module

public import Solution.Controls.ContinuousTime.Linear.HurwitzLowDim
public import Solution.Controls.ContinuousTime.Linear.HurwitzOpen
public import Solution.Controls.ContinuousTime.Linear.HurwitzSymmetric
public import Solution.Controls.ContinuousTime.Linear.Random.GOEComparison
public import Solution.Controls.ContinuousTime.Linear.Random.Ginibre
public import Solution.Controls.ContinuousTime.Linear.Random.SpectralRadiusBall
public import Solution.Controls.ForMathlib.MeasureTheory.CircularCone
public import Solution.Controls.ForMathlib.MeasureTheory.RadialCone
public import Solution.Controls.ForMathlib.Probability.Distributions.GaussianPi
public import Solution.Controls.ForMathlib.Probability.Distributions.Ginibre
public import Solution.Controls.ForMathlib.Probability.Distributions.UniformSymmetric
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The Gaussian orthogonal ensemble and the uniform ensemble on the Frobenius ball

In coordinates `v ↦ embed v` on the symmetric matrices, the diagonal entries are `v (i, i)` and the
entry `(i, j)` with `i ≠ j` is `v (i, j) / √2`, so the Frobenius norm of `embed v` is the Euclidean
norm of `v`. The Gaussian orthogonal ensemble is the standard Gaussian in these coordinates and the
uniform distribution on the Frobenius unit ball is uniform on the Euclidean unit ball.

## Main results

* `ProbabilityTheory.gaussianOrthogonalEnsemble_isHurwitz_eq_uniformSymmetric_frobenius`: the
  Gaussian orthogonal ensemble and the uniform distribution on the Frobenius unit ball are Hurwitz
  with the same probability.
-/

@[expose] public section

open Finset

namespace Controls.GOE

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The index set of the upper-triangle coordinates. -/
private abbrev Upper (n : Type*) [LinearOrder n] := {p : n × n // p.1 ≤ p.2}

/-- The upper-triangle position of the entry `(i, j)`. -/
private def upperPos (x : n × n) : Upper n := ⟨(min x.1 x.2, max x.1 x.2), min_le_max⟩

/-- **Master sum.** A sum over all entries of an `n × n` matrix groups into the diagonal entries
and the pairs `(i, j), (j, i)` with `i < j`. -/
private theorem sum_prod_eq_sum_upper (g : n × n → ℝ) :
    ∑ x : n × n, g x =
      ∑ p : Upper n, if p.1.1 = p.1.2 then g p.1 else g p.1 + g p.1.swap := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (upperPos (n := n)) g]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := p
  have hfib : ∀ x : n × n, upperPos x = ⟨(a, b), hab⟩ ↔ x = (a, b) ∨ x = (b, a) := by
    rintro ⟨i, j⟩
    simp only [upperPos, Subtype.mk.injEq, Prod.ext_iff]
    rcases le_total i j with h | h
    · simp only [min_eq_left h, max_eq_right h]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · have hba : a = b := le_antisymm hab (by simpa [h1, h2] using h)
          exact ⟨h1.trans hba.symm, h2.trans hba⟩
    · simp only [min_eq_right h, max_eq_left h]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hba : a = b := le_antisymm hab (by simpa [h1, h2] using h)
          exact ⟨h2.trans hba.symm, h1.trans hba⟩
        · exact ⟨h2, h1⟩
  have : (Finset.univ.filter fun x : n × n ↦ upperPos x = ⟨(a, b), hab⟩) = {(a, b), (b, a)} := by
    ext x
    simp [hfib]
  rw [this]
  by_cases hd : a = b
  · subst hd
    simp
  · rw [Finset.sum_pair (fun h ↦ hd (Prod.ext_iff.1 h).1)]
    simp [hd]

/-- The scale of the Frobenius-orthonormal coordinate at an upper-triangle position: `1` on the
diagonal and `1 / √2` off it. -/
private noncomputable def coordScale (p : Upper n) : ℝ :=
  if p.1.1 = p.1.2 then 1 else (Real.sqrt 2)⁻¹

omit [Fintype n] in
private theorem coordScale_ne_zero (p : Upper n) : coordScale p ≠ 0 := by
  unfold coordScale
  split_ifs <;> simp

omit [Fintype n] in
private theorem coordScale_sq (p : Upper n) :
    coordScale p ^ 2 = if p.1.1 = p.1.2 then 1 else 2⁻¹ := by
  unfold coordScale
  split_ifs <;> simp

/-- The symmetric matrix with Frobenius-orthonormal coordinates `v`: the diagonal entries are `v`
and the entry `(i, j)` for `i ≠ j` is `v (i, j) / √2`. -/
private noncomputable def embed (v : Upper n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ coordScale (upperPos (i, j)) * v (upperPos (i, j))

/-- The Frobenius-orthonormal coordinates of the symmetric part of `X`. -/
private noncomputable def coordOf (X : Matrix n n ℝ) : Upper n → ℝ := fun p ↦
  coordScale p * if p.1.1 = p.1.2 then X p.1.1 p.1.2 else X p.1.1 p.1.2 + X p.1.2 p.1.1

/-- The Frobenius norm of `embed v` is the Euclidean norm of `v`. -/
private theorem sum_sq_embed (v : Upper n → ℝ) : ∑ i, ∑ j, embed v i j ^ 2 = ∑ p, v p ^ 2 := by
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ embed v i j ^ 2), sum_prod_eq_sum_upper]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := p
  have h1 : upperPos (a, b) = ⟨(a, b), hab⟩ := by simp [upperPos, min_eq_left hab, max_eq_right hab]
  have h2 : upperPos (b, a) = ⟨(a, b), hab⟩ := by simp [upperPos, min_eq_right hab, max_eq_left hab]
  have hsq := coordScale_sq ⟨(a, b), hab⟩
  by_cases hd : a = b
  · subst hd
    simp only [embed, Matrix.of_apply, h1, ite_true] at hsq ⊢
    rw [mul_pow, hsq]
    simp
  · simp only [embed, Matrix.of_apply, h1, h2, hd, ite_false, Prod.fst_swap, Prod.snd_swap] at hsq ⊢
    rw [mul_pow, hsq]
    ring

/-- The pairing of Frobenius-orthonormal coordinates with the coordinates of `X` is the
Frobenius pairing. -/
private theorem sum_mul_coordOf (t : Upper n → ℝ) (X : Matrix n n ℝ) :
    ∑ p, t p * coordOf X p = ∑ i, ∑ j, embed t i j * X i j := by
  rw [← Fintype.sum_prod_type' (f := fun i j ↦ embed t i j * X i j), sum_prod_eq_sum_upper]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := p
  have h1 : upperPos (a, b) = ⟨(a, b), hab⟩ := by simp [upperPos, min_eq_left hab, max_eq_right hab]
  have h2 : upperPos (b, a) = ⟨(a, b), hab⟩ := by simp [upperPos, min_eq_right hab, max_eq_left hab]
  by_cases hd : a = b
  · subst hd
    simp only [embed, Matrix.of_apply, h1, coordOf, ite_true]
    ring
  · simp only [embed, Matrix.of_apply, h1, h2, hd, ite_false, coordOf, Prod.fst_swap,
      Prod.snd_swap]
    ring

omit [Fintype n] in
/-- The symmetric part of `X` is the matrix with coordinates `coordOf X`. -/
private theorem embed_coordOf (X : Matrix n n ℝ) :
    embed (coordOf X) = (1 / 2 : ℝ) • (X + X.transpose) := by
  ext i j
  simp only [embed, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, coordOf]
  rcases lt_trichotomy i j with h | h | h
  · have hp : upperPos (i, j) = ⟨(i, j), h.le⟩ := by simp [upperPos, h.le]
    rw [hp]
    have hsq := coordScale_sq ⟨(i, j), h.le⟩
    simp only [h.ne, ite_false] at hsq ⊢
    linear_combination (X i j + X j i) * hsq
  · subst h
    have hp : upperPos (i, i) = ⟨(i, i), le_rfl⟩ := by simp [upperPos]
    rw [hp]
    simp [coordScale]
    ring
  · have hp : upperPos (i, j) = ⟨(j, i), h.le⟩ := by simp [upperPos, h.le]
    rw [hp]
    have hsq := coordScale_sq ⟨(j, i), h.le⟩
    simp only [h.ne, ite_false] at hsq ⊢
    linear_combination (X i j + X j i) * hsq

omit [Fintype n] in
private theorem measurable_coordOf : Measurable (coordOf (n := n)) := by
  refine measurable_pi_iff.2 fun p ↦ ?_
  unfold coordOf
  have hij : ∀ i j : n, Measurable fun X : Matrix n n ℝ ↦ X i j := fun i j ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  split_ifs
  · exact (hij _ _).const_mul _
  · exact ((hij _ _).add (hij _ _)).const_mul _

open MeasureTheory ProbabilityTheory in
/-- **The Gaussian orthogonal ensemble in Frobenius-orthonormal coordinates is the standard
Gaussian.** Under the real Ginibre ensemble the coordinates `coordOf X` of the symmetric part are
a standard Gaussian vector in Euclidean space. -/
private theorem map_coordOf_ginibreReal :
    (ginibreReal n).map (fun X ↦ WithLp.toLp 2 (coordOf X)) =
      stdGaussian (EuclideanSpace ℝ (Upper n)) := by
  have hm : Measurable fun X : Matrix n n ℝ ↦
      (WithLp.toLp 2 (coordOf X) : EuclideanSpace ℝ (Upper n)) :=
    (MeasurableEquiv.toLp 2 (Upper n → ℝ)).measurable.comp measurable_coordOf
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun, integral_map hm.aemeasurable (by fun_prop), charFun_stdGaussian]
  set m : Matrix n n ℝ := embed t.ofLp with hmdef
  have hin : ∀ x : Matrix n n ℝ,
      inner ℝ (WithLp.toLp 2 (coordOf x) : EuclideanSpace ℝ (Upper n)) t =
      ∑ i, ∑ j, m i j * x i j := fun x ↦ by
    rw [← sum_mul_coordOf]
    simp [PiLp.inner_apply, mul_comm]
  have hprod : ∀ x : Matrix n n ℝ, Complex.exp (↑(inner ℝ (WithLp.toLp 2 (coordOf x) :
      EuclideanSpace ℝ (Upper n)) t) * Complex.I) =
      ∏ i, ∏ j, Complex.exp (↑(m i j * x i j) * Complex.I) := fun x ↦ by
    rw [hin]
    simp only [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hprod]
  have hchar : ∀ a : ℝ, ∫ y : ℝ, Complex.exp (↑(a * y) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(a : ℂ) ^ 2 / 2) := fun a ↦ by
    have h := charFun_gaussianReal (μ := 0) (v := 1) a
    rw [charFun_apply_real] at h
    have e : ∀ y : ℝ, Complex.exp (↑(a * y) * Complex.I) =
        Complex.exp (↑a * ↑y * Complex.I) := fun y ↦ by push_cast; rfl
    simp_rw [e]
    rw [h]
    simp
    ring_nf
  have key : ∫ x : n → n → ℝ, ∏ i, ∏ j, Complex.exp (↑(m i j * x i j) * Complex.I)
      ∂(Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1) =
      ∏ i, ∏ j, Complex.exp (-(m i j : ℂ) ^ 2 / 2) := by
    rw [integral_fintype_prod_eq_prod (f := fun i (y : n → ℝ) ↦
      ∏ j, Complex.exp (↑(m i j * y j) * Complex.I))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_fintype_prod_eq_prod (f := fun j (y : ℝ) ↦
      Complex.exp (↑(m i j * y) * Complex.I))]
    exact Finset.prod_congr rfl fun j _ ↦ hchar _
  have hsum : ∏ i, ∏ j, Complex.exp (-(m i j : ℂ) ^ 2 / 2) = Complex.exp (-↑‖t‖ ^ 2 / 2) := by
    simp only [← Complex.exp_sum]
    have hn : ‖t‖ ^ 2 = ∑ i, ∑ j, m i j ^ 2 := by
      rw [hmdef, sum_sq_embed, EuclideanSpace.norm_sq_eq]
      simp
    have hn' : (‖t‖ : ℂ) ^ 2 = ∑ i, ∑ j, ((m i j : ℝ) : ℂ) ^ 2 := by exact_mod_cast hn
    rw [hn']
    simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  exact key.trans hsum

open MeasureTheory ProbabilityTheory

/-- The Frobenius-orthonormal coordinates, as a map from Euclidean space to matrices. -/
private noncomputable def embedE (e : EuclideanSpace ℝ (Upper n)) : Matrix n n ℝ := embed e.ofLp

omit [Fintype n] in
private theorem measurable_embedE : Measurable (embedE (n := n)) := by
  unfold embedE embed
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  exact (measurable_const.mul ((measurable_pi_apply _).comp
    (MeasurableEquiv.toLp 2 (Upper n → ℝ)).symm.measurable))

omit [Fintype n] in
private theorem embedE_smul (c : ℝ) (e : EuclideanSpace ℝ (Upper n)) :
    embedE (c • e) = c • embedE e := by
  ext i j
  simp [embedE, embed]
  ring

/-- The Gaussian orthogonal ensemble is the standard Gaussian in Frobenius-orthonormal
coordinates. -/
private theorem gaussianOrthogonalEnsemble_eq_map_stdGaussian :
    gaussianOrthogonalEnsemble n = (stdGaussian (EuclideanSpace ℝ (Upper n))).map embedE := by
  have hf : Measurable fun X : Matrix n n ℝ ↦
      (WithLp.toLp 2 (coordOf X) : EuclideanSpace ℝ (Upper n)) :=
    (MeasurableEquiv.toLp 2 (Upper n → ℝ)).measurable.comp measurable_coordOf
  rw [← map_coordOf_ginibreReal, Measure.map_map measurable_embedE hf]
  unfold gaussianOrthogonalEnsemble
  congr 1
  funext X
  exact (embed_coordOf X).symm

/-- The uniform distribution on a measurable set of symmetric matrices, in Frobenius-orthonormal
coordinates. -/
private theorem uniformSymmetric_eq_map_cond {s : Set (Matrix n n ℝ)} (hs : MeasurableSet s) :
    uniformSymmetric s =
      ((volume : Measure (EuclideanSpace ℝ (Upper n)))[|embedE ⁻¹' s]).map embedE := by
  let L : (Upper n → ℝ) ≃ₗ[ℝ] (Upper n → ℝ) :=
    LinearEquiv.piCongrRight fun p ↦ LinearEquiv.smulOfNeZero ℝ ℝ (coordScale p)
      (coordScale_ne_zero p)
  rw [← uniformSymmetric_eq_of_linearEquiv L s, map_cond_preimage measurable_embedE hs]
  congr 1
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Upper n)
  have hf : (fun v : Upper n → ℝ ↦ (Matrix.of fun i j ↦ L v ⟨(min i j, max i j), min_le_max⟩ :
      Matrix n n ℝ)) = embed := by
    funext v
    ext i j
    simp [L, embed, upperPos]
  rw [hf, ← hmp.map_eq, Measure.map_map]
  · rfl
  · unfold embed
    refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
    exact measurable_const.mul (measurable_pi_apply _)
  · exact (MeasurableEquiv.toLp 2 (Upper n → ℝ)).symm.measurable

omit [LinearOrder n] [Fintype n] in
private theorem cond_closedBall_eq_withDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ[|Metric.closedBall (0 : E) 1] = μ.withDensity fun x ↦
      ENNReal.ofReal (if ‖x‖ ≤ 1 then (μ (Metric.closedBall (0 : E) 1)).toReal⁻¹ else 0) := by
  have h0 : μ (Metric.closedBall (0 : E) 1) ≠ 0 := (Metric.measure_closedBall_pos μ 0 one_pos).ne'
  have h1 : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [ProbabilityTheory.cond,
    ← withDensity_indicator_one Metric.isClosed_closedBall.measurableSet,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 h0)]
  congr 1
  funext x
  by_cases hx : ‖x‖ ≤ 1
  · have hxB : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx
    simp only [Set.indicator_of_mem hxB, hx, ite_true, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 h1), ENNReal.ofReal_toReal h1]
  · have hxB : x ∉ Metric.closedBall (0 : E) 1 := by simpa using hx
    simp [hx]

omit [LinearOrder n] in
private theorem measurableSet_frobenius_le :
    MeasurableSet {A : Matrix n n ℝ | ∑ i, ∑ j, A i j ^ 2 ≤ 1} := by
  have hij : ∀ i j : n, Measurable fun X : Matrix n n ℝ ↦ X i j := fun i j ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact measurableSet_le (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (hij i j).pow_const 2) measurable_const

/-- The Frobenius unit ball is the Euclidean unit ball in Frobenius-orthonormal coordinates. -/
private theorem embedE_preimage_frobenius :
    embedE ⁻¹' {A : Matrix n n ℝ | ∑ i, ∑ j, A i j ^ 2 ≤ 1} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Upper n)) 1 := by
  ext e
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, embedE, sum_sq_embed, mem_closedBall_zero_iff]
  rw [← sq_le_one_iff₀ (norm_nonneg e), EuclideanSpace.norm_sq_eq]
  simp

/-- The uniform distribution on the Frobenius ball of a measurable set of matrices, in
Frobenius-orthonormal coordinates. -/
private theorem uniformSymmetric_frobenius_apply {H : Set (Matrix n n ℝ)} (hH : MeasurableSet H) :
    uniformSymmetric {A : Matrix n n ℝ | ∑ i, ∑ j, A i j ^ 2 ≤ 1} H =
      (volume : Measure (EuclideanSpace ℝ (Upper n)))[|Metric.closedBall 0 1] (embedE ⁻¹' H) := by
  rw [uniformSymmetric_eq_map_cond measurableSet_frobenius_le, embedE_preimage_frobenius,
    Measure.map_apply measurable_embedE hH]

/-- **The Gaussian orthogonal ensemble and the uniform distribution on the Frobenius ball have the
same probability of being Hurwitz**, for matrices of positive size. -/
private theorem gaussianOrthogonalEnsemble_isHurwitz_eq_of_nonempty [Nonempty n] :
    gaussianOrthogonalEnsemble n {A | A.IsHurwitz} =
      uniformSymmetric {A : Matrix n n ℝ | ∑ i, ∑ j, A i j ^ 2 ≤ 1} {A | A.IsHurwitz} := by
  set E := EuclideanSpace ℝ (Upper n)
  have : Nonempty (Upper n) := ⟨⟨(Classical.arbitrary n, Classical.arbitrary n), le_rfl⟩⟩
  have : Nontrivial E := inferInstance
  set S : Set E := embedE ⁻¹' {A | A.IsHurwitz} with hS
  have hSm : MeasurableSet S := measurable_embedE Matrix.measurableSet_setOf_isHurwitz
  have hcone : ∀ c : ℝ, 0 < c → ∀ x ∈ S, c • x ∈ S := fun c hc x hx ↦ by
    simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [embedE_smul]
    exact (Matrix.isHurwitz_smul_iff hc).2 hx
  have hball := embedE_preimage_frobenius (n := n)
  have hGauss := stdGaussian_eq_withDensity (ι := Upper n)
  rw [gaussianOrthogonalEnsemble_eq_map_stdGaussian, uniformSymmetric_eq_map_cond
    measurableSet_frobenius_le, hball, Measure.map_apply measurable_embedE
    Matrix.measurableSet_setOf_isHurwitz, Measure.map_apply measurable_embedE
    Matrix.measurableSet_setOf_isHurwitz, ← hS, hGauss, cond_closedBall_eq_withDensity]
  refine withDensity_cone_eq volume hcone hSm (g := fun r ↦ ((√(2 * Real.pi))⁻¹) ^
    Fintype.card (Upper n) * Real.exp (-(r ^ 2) / 2)) (h := fun r ↦ if r ≤ 1 then
    ((volume : Measure E) (Metric.closedBall (0 : E) 1)).toReal⁻¹ else 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fun_prop
  · intro r
    positivity
  · intro a ha b hb hab
    have ha' : 0 ≤ a := ha
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith
  · exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  · intro r
    split_ifs
    · positivity
    · exact le_rfl
  · intro a ha b hb hab
    have hn : 0 ≤ ((volume : Measure E) (Metric.closedBall (0 : E) 1)).toReal⁻¹ := by positivity
    by_cases hb : b ≤ 1
    · simp [hb, hab.trans hb]
    · simp only [hb, ite_false]
      split_ifs <;> simp [hn]
  · rw [← hGauss]
    exact measure_univ
  · rw [← cond_closedBall_eq_withDensity]
    have h0 : (volume : Measure E) (Metric.closedBall (0 : E) 1) ≠ 0 :=
      (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    have h1 : (volume : Measure E) (Metric.closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
    have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 h1
    exact measure_univ

end Controls.GOE

namespace ProbabilityTheory

open MeasureTheory

/-- For `0 × 0` matrices both laws are the unique probability measure on a one-point space. -/
private theorem gaussianOrthogonalEnsemble_isHurwitz_eq_zero :
    gaussianOrthogonalEnsemble (Fin 0) {A | A.IsHurwitz} =
      uniformSymmetric {A : Matrix (Fin 0) (Fin 0) ℝ | ∑ i, ∑ j, A i j ^ 2 ≤ 1}
        {A | A.IsHurwitz} := by
  have hsub : ∀ H : Set (Matrix (Fin 0) (Fin 0) ℝ), H = ∅ ∨ H = Set.univ := fun H ↦ by
    by_cases h : H.Nonempty
    · exact Or.inr (Set.eq_univ_of_forall fun A ↦ by
        obtain ⟨B, hB⟩ := h
        rwa [Subsingleton.elim A B])
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.1 h)
  have hs : {A : Matrix (Fin 0) (Fin 0) ℝ | ∑ i, ∑ j, A i j ^ 2 ≤ 1} = Set.univ := by
    ext A
    simp
  rcases hsub {A | A.IsHurwitz} with h | h
  · simp [h]
  · rw [h, hs]
    simp only [uniformSymmetric, ProbabilityTheory.cond, Measure.restrict_univ, smul_apply,
      smul_eq_mul]
    have hm : Measurable fun v : Controls.GOE.Upper (Fin 0) → ℝ ↦
        (Matrix.of fun i j ↦ v ⟨(min i j, max i j), min_le_max⟩ : Matrix (Fin 0) (Fin 0) ℝ) :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have hv : (volume : Measure (Controls.GOE.Upper (Fin 0) → ℝ)) Set.univ = 1 := by
      rw [show (volume : Measure (Controls.GOE.Upper (Fin 0) → ℝ)) =
        Measure.pi fun _ ↦ volume from rfl, Measure.pi_univ]
      simp
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, hv, measure_univ]
    simp

/-- **The Gaussian orthogonal ensemble and the uniform distribution on the Frobenius unit ball
are Hurwitz with the same probability.** The set of Hurwitz matrices is a cone, the Gaussian
orthogonal ensemble is a standard Gaussian in Frobenius-orthonormal coordinates, and the uniform
distribution on the unit ball has a radial density that is decreasing in the Frobenius norm, so
the two laws agree on cones (`MeasureTheory.withDensity_cone_eq`). This reduces the question of
Calafiore and Dabbene about `GOE_n` and `USF_n` (Problem 2.2 in Blondel and Megretski) to a single
number for each `n`. It gives no value, and Problem 1 of the entry is not solved for general `n`.
The equality is an elementary consequence of radial symmetry; it is not stated in the literature
we checked (the book poses `GOE_n` and `USF_n` together, p. 74, but claims no relation between
them). -/
theorem gaussianOrthogonalEnsemble_isHurwitz_eq_uniformSymmetric_frobenius (n : ℕ) :
    gaussianOrthogonalEnsemble (Fin n) {A | A.IsHurwitz} =
      uniformSymmetric {A : Matrix (Fin n) (Fin n) ℝ | ∑ i, ∑ j, A i j ^ 2 ≤ 1}
        {A | A.IsHurwitz} := by
  cases n with
  | zero => exact gaussianOrthogonalEnsemble_isHurwitz_eq_zero
  | succ k => exact Controls.GOE.gaussianOrthogonalEnsemble_isHurwitz_eq_of_nonempty

end ProbabilityTheory




namespace Controls.GOE

/-- The three upper-triangle positions of a `2 × 2` matrix, in the order `(0,0), (0,1), (1,1)`. -/
private def upperEquivFin3 : Upper (Fin 2) ≃ Fin 3 where
  toFun p := if p.1.1 = 0 then (if p.1.2 = 0 then 0 else 1) else 2
  invFun i := match i with
    | 0 => ⟨(0, 0), le_rfl⟩
    | 1 => ⟨(0, 1), by decide⟩
    | 2 => ⟨(1, 1), le_rfl⟩
  left_inv := by decide
  right_inv := by decide

private theorem embedE_isHurwitz_iff (x : EuclideanSpace ℝ (Upper (Fin 2))) :
    (embedE x).IsHurwitz ↔
      x (upperEquivFin3.symm 0) + x (upperEquivFin3.symm 2) < 0 ∧
        x (upperEquivFin3.symm 1) ^ 2 / 2 <
          x (upperEquivFin3.symm 0) * x (upperEquivFin3.symm 2) := by
  rw [Matrix.isHurwitz_fin_two_iff]
  have h00 : upperPos ((0 : Fin 2), (0 : Fin 2)) = upperEquivFin3.symm 0 := rfl
  have h01 : upperPos ((0 : Fin 2), (1 : Fin 2)) = upperEquivFin3.symm 1 := rfl
  have h10 : upperPos ((1 : Fin 2), (0 : Fin 2)) = upperEquivFin3.symm 1 := rfl
  have h11 : upperPos ((1 : Fin 2), (1 : Fin 2)) = upperEquivFin3.symm 2 := rfl
  have hc : coordScale (upperEquivFin3.symm 1) ^ 2 = 2⁻¹ := by
    rw [coordScale_sq]
    simp [upperEquivFin3]
  have c0 : coordScale (upperEquivFin3.symm 0) = 1 := by simp [coordScale, upperEquivFin3]
  have c2 : coordScale (upperEquivFin3.symm 2) = 1 := by simp [coordScale, upperEquivFin3]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.det_fin_two, embedE, embed,
    Matrix.of_apply, h00, h01, h10, h11, c0, c2]
  have : coordScale (upperEquivFin3.symm 1) * x (upperEquivFin3.symm 1) *
      (coordScale (upperEquivFin3.symm 1) * x (upperEquivFin3.symm 1)) =
      x (upperEquivFin3.symm 1) ^ 2 / 2 := by
    calc _ = coordScale (upperEquivFin3.symm 1) ^ 2 * x (upperEquivFin3.symm 1) ^ 2 := by ring
      _ = _ := by rw [hc]; ring
  rw [this]
  simp only [one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The rotation by `π / 4` in the plane of the first and last coordinates of `ℝ³`, which sends
`(x₀, x₁, x₂)` to `((x₀ + x₂) / √2, x₁, (x₀ - x₂) / √2)`. -/
private noncomputable def rot3 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![(x 0 + x 2) / Real.sqrt 2, x 1, (x 0 - x 2) / Real.sqrt 2]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  have hT : Function.Involutive T := fun x ↦ by
    ext i
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    fin_cases i <;> simp [T] <;> field_simp <;> rw [h2] <;> ring
  { toLinearEquiv := LinearEquiv.ofInvolutive T hT
    norm_map' := fun x ↦ by
      show ‖T x‖ = ‖x‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_three, T, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      simp
      rw [div_pow, div_pow, h2]
      ring }

/-- The isometry from the Frobenius-orthonormal coordinates of the symmetric `2 × 2` matrices to
`ℝ³`, in which the Hurwitz matrices form a circular cone of half-angle `π / 4`. -/
private noncomputable def toR3 : EuclideanSpace ℝ (Upper (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ upperEquivFin3).trans rot3

private theorem toR3_zero (x : EuclideanSpace ℝ (Upper (Fin 2))) :
    toR3 x 0 = (x (upperEquivFin3.symm 0) + x (upperEquivFin3.symm 2)) / Real.sqrt 2 := rfl

private theorem toR3_one (x : EuclideanSpace ℝ (Upper (Fin 2))) :
    toR3 x 1 = x (upperEquivFin3.symm 1) := rfl

private theorem toR3_two (x : EuclideanSpace ℝ (Upper (Fin 2))) :
    toR3 x 2 = (x (upperEquivFin3.symm 0) - x (upperEquivFin3.symm 2)) / Real.sqrt 2 := rfl

/-- The circular cone of half-angle `π / 4` around the negative first axis of `ℝ³`. -/
private abbrev coneSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 < 0 ∧ y 1 ^ 2 + y 2 ^ 2 < y 0 ^ 2}

private theorem measurableSet_coneSet : MeasurableSet coneSet := by
  have hc : ∀ i : Fin 3, Measurable fun y : EuclideanSpace ℝ (Fin 3) ↦ y i := fun i ↦
    (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  exact (measurableSet_lt (hc 0) measurable_const).inter
    (measurableSet_lt (((hc 1).pow_const 2).add ((hc 2).pow_const 2)) ((hc 0).pow_const 2))

private theorem embedE_isHurwitz_iff_toR3 (x : EuclideanSpace ℝ (Upper (Fin 2))) :
    (embedE x).IsHurwitz ↔ toR3 x ∈ coneSet := by
  rw [embedE_isHurwitz_iff]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := by positivity
  simp only [coneSet, Set.mem_ofPred_eq, toR3_zero, toR3_one, toR3_two]
  set a := x (upperEquivFin3.symm 0)
  set c := x (upperEquivFin3.symm 1)
  set b := x (upperEquivFin3.symm 2)
  rw [div_neg_iff, div_pow, div_pow, h2]
  have e1 : (a + b < 0) ↔ ((0 < a + b ∧ Real.sqrt 2 < 0 ∨ a + b < 0 ∧ 0 < Real.sqrt 2)) := by
    simp [hpos, hpos.not_gt]
  have e2 : c ^ 2 / 2 < a * b ↔ c ^ 2 + (a - b) ^ 2 / 2 < (a + b) ^ 2 / 2 := by
    constructor <;> intro h <;> nlinarith
  rw [← e1, ← e2]

end Controls.GOE

namespace ProbabilityTheory

open MeasureTheory Controls.GOE

/-- For `2 × 2` matrices the probability of being Hurwitz under the Gaussian orthogonal ensemble is
the fraction of the unit ball in `ℝ³` occupied by a circular cone of half-angle `π / 4`. -/
private theorem gaussianOrthogonalEnsemble_isHurwitz_two_eq_cone :
    gaussianOrthogonalEnsemble (Fin 2) {A | A.IsHurwitz} =
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))[|Metric.closedBall 0 1]
        coneSet := by
  rw [gaussianOrthogonalEnsemble_isHurwitz_eq_uniformSymmetric_frobenius,
    Controls.GOE.uniformSymmetric_frobenius_apply Matrix.measurableSet_setOf_isHurwitz]
  have hpre : Controls.GOE.embedE ⁻¹' {A : Matrix (Fin 2) (Fin 2) ℝ | A.IsHurwitz} =
      Controls.GOE.toR3 ⁻¹' coneSet := by
    ext x
    exact Controls.GOE.embedE_isHurwitz_iff_toR3 x
  have hmp := Controls.GOE.toR3.measurePreserving
  have hB : Controls.GOE.toR3 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      Metric.closedBall 0 1 := by
    ext x
    simp
  rw [hpre, ProbabilityTheory.cond_apply Metric.isClosed_closedBall.measurableSet,
    ProbabilityTheory.cond_apply Metric.isClosed_closedBall.measurableSet]
  rw [← hB, ← Set.preimage_inter, hmp.measure_preimage
    (Metric.isClosed_closedBall.measurableSet.inter
      measurableSet_coneSet).nullMeasurableSet,
    hmp.measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]

/-- **Problem 2.2, `n = 2`, Gaussian orthogonal ensemble.** A `2 × 2` matrix from the Gaussian
orthogonal ensemble is Hurwitz with probability `(2 - √2) / 4 ≈ 0.146`. This is a known small case:
the negative definite symmetric matrices are a circular cone of half-angle `π / 4` in coordinates
in which the Gaussian orthogonal ensemble is a standard Gaussian, so its probability is the
fraction of a sphere cut out by that cone. -/
theorem gaussianOrthogonalEnsemble_isHurwitz_two :
    gaussianOrthogonalEnsemble (Fin 2) {A | A.IsHurwitz} =
      ENNReal.ofReal ((2 - Real.sqrt 2) / 4) := by
  rw [gaussianOrthogonalEnsemble_isHurwitz_two_eq_cone]
  exact cond_closedBall_circularCone

/-- **A classic false claim.** The uniform distribution on symmetric matrices of spectral radius at
most one and the Gaussian orthogonal ensemble are both invariant under orthogonal conjugation, but
for `2 × 2` matrices they are Hurwitz with different probabilities, `1 / 8` and `(2 - √2) / 4`. So
the probability of stability is not determined by orthogonal invariance of the law. -/
theorem uniformSymmetric_spectralRadius_isHurwitz_two_ne_gaussianOrthogonalEnsemble :
    uniformSymmetric {A : Matrix (Fin 2) (Fin 2) ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1}
        {A | A.IsHurwitz} ≠ gaussianOrthogonalEnsemble (Fin 2) {A | A.IsHurwitz} := by
  rw [uniformSymmetric_spectralRadius_isHurwitz_two, gaussianOrthogonalEnsemble_isHurwitz_two]
  intro h
  have h8 : (1 / 8 : ENNReal) = ENNReal.ofReal (1 / 8) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hle : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hpos : 0 ≤ (2 - Real.sqrt 2) / 4 := by linarith
  rw [h8, ENNReal.ofReal_eq_ofReal_iff (by norm_num) hpos] at h
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : Real.sqrt 2 = 3 / 2 := by linarith
  rw [this] at h2
  norm_num at h2

/-- **The inequality between the Gaussian orthogonal and the Ginibre ensembles is strict in
dimension two:** a `2 × 2` Gaussian orthogonal matrix is Hurwitz with probability
`(2 - √2) / 4 ≈ 0.146`, less than the probability `1 / 4` for a Ginibre matrix. -/
theorem gaussianOrthogonalEnsemble_isHurwitz_two_lt_ginibreReal :
    gaussianOrthogonalEnsemble (Fin 2) {A | A.IsHurwitz} <
      ginibreReal (Fin 2) {A | A.IsHurwitz} := by
  rw [gaussianOrthogonalEnsemble_isHurwitz_two, ginibreReal_isHurwitz_two]
  have h4 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [h4, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

end ProbabilityTheory
