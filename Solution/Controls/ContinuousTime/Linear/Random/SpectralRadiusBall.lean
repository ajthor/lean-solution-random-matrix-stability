module

public import Solution.Controls.ContinuousTime.Linear.HurwitzSymmetric
public import Solution.Controls.ContinuousTime.Linear.HurwitzOpen
public import Solution.Controls.ForMathlib.LinearAlgebra.Matrix.SpectrumOrder
public import Solution.Controls.ForMathlib.Probability.Distributions.UniformSymmetric
import Mathlib.Analysis.Convex.Measure
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Probability that a uniform symmetric matrix of spectral radius at most one is Hurwitz

Calafiore and Dabbene (Problem 2.2 in Blondel and Megretski) prove, with a Selberg integral, that a
matrix drawn uniformly from the symmetric `n × n` matrices of spectral radius at most `1` is
Hurwitz with probability `2 ^ (-n (n + 1) / 2)`. Here the same value is obtained from a scaling
argument: the affine map `X ↦ (X - 1) / 2` carries the set `{-1 ≼ X ≼ 1}` onto `{-1 ≼ X ≼ 0}`, and
shrinks the volume of a body in the `n (n + 1) / 2` dimensional space of symmetric matrices by
`2 ^ (-n (n + 1) / 2)`. The matrices in `{-1 ≼ X ≼ 0}` that are not Hurwitz are singular, so they
lie on the boundary of a convex set, which has measure zero.
-/

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace ProbabilityTheory

section

variable {n : Type*} [LinearOrder n]

/-- Upper-triangle coordinates of a symmetric matrix. -/
private abbrev Upper (n : Type*) [LinearOrder n] := {p : n × n // p.1 ≤ p.2}

/-- The symmetric matrix with upper-triangle coordinates `v`. -/
private noncomputable def ofUpper : (Upper n → ℝ) →ₗ[ℝ] Matrix n n ℝ where
  toFun v := Matrix.of fun i j ↦ v ⟨(min i j, max i j), min_le_max⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ofUpper_apply (v : Upper n → ℝ) (i j : n) :
    ofUpper v i j = v ⟨(min i j, max i j), min_le_max⟩ := rfl

private lemma ofUpper_isHermitian (v : Upper n → ℝ) : (ofUpper v).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp [ofUpper_apply, min_comm, max_comm]

private lemma ofUpper_injective : Function.Injective (ofUpper (n := n)) := by
  intro v w h
  funext ⟨⟨i, j⟩, hij⟩
  have := congrFun (congrFun h i) j
  simpa [ofUpper_apply, min_eq_left hij, max_eq_right hij] using this

private lemma continuous_ofUpper [Finite n] : Continuous (ofUpper (n := n)) :=
  ofUpper.continuous_of_finiteDimensional

/-- The vector of upper-triangle coordinates of the identity matrix. -/
private noncomputable def identityUpper : Upper n → ℝ := fun p ↦ if p.1.1 = p.1.2 then 1 else 0

private lemma ofUpper_identityUpper : ofUpper (identityUpper (n := n)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [ofUpper_apply, identityUpper]
  · simp [ofUpper_apply, identityUpper, Matrix.one_apply_ne h, h]

section

variable [Fintype n]

/-- The upper-triangle coordinates `v` such that `-1 ≼ ofUpper v ≼ 1`. -/
private def closedBody : Set (Upper n → ℝ) :=
  {v | (1 - ofUpper v).PosSemidef ∧ (1 + ofUpper v).PosSemidef}

/-- The upper-triangle coordinates `w` such that `-1 ≼ ofUpper w ≼ 0`. -/
private def halfBody : Set (Upper n → ℝ) :=
  {w | (-ofUpper w).PosSemidef ∧ (1 + ofUpper w).PosSemidef}

/-- The homothety `v ↦ (v - e) / 2` in upper-triangle coordinates, where `e` is the identity. -/
private noncomputable def shrink : (Upper n → ℝ) → (Upper n → ℝ) :=
  AffineMap.homothety (-identityUpper) (1 / 2 : ℝ)

omit [Fintype n] in
private lemma ofUpper_shrink (v : Upper n → ℝ) :
    ofUpper (shrink v) = (1 / 2 : ℝ) • ofUpper v - (1 / 2 : ℝ) • 1 := by
  rw [← ofUpper_identityUpper (n := n)]
  simp only [shrink, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul,
    map_neg, sub_neg_eq_add, smul_add]
  module

omit [Fintype n] in
private lemma shrink_image_closedBody : shrink '' closedBody = (halfBody : Set (Upper n → ℝ)) := by
  ext w
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have : -ofUpper (shrink v) = (1 / 2 : ℝ) • (1 - ofUpper v) := by
        rw [ofUpper_shrink]; module
      rw [this]; exact h1.smul (by norm_num)
    · have : 1 + ofUpper (shrink v) = (1 / 2 : ℝ) • (1 + ofUpper v) := by
        rw [ofUpper_shrink]; module
      rw [this]; exact h2.smul (by norm_num)
  · rintro ⟨h1, h2⟩
    refine ⟨(2 : ℝ) • w + identityUpper, ⟨?_, ?_⟩, ?_⟩
    · have : 1 - ofUpper ((2 : ℝ) • w + identityUpper) = (2 : ℝ) • (-ofUpper w) := by
        rw [map_add, map_smul, ofUpper_identityUpper]; module
      rw [this]; exact h1.smul (by norm_num)
    · have : 1 + ofUpper ((2 : ℝ) • w + identityUpper) = (2 : ℝ) • (1 + ofUpper w) := by
        rw [map_add, map_smul, ofUpper_identityUpper]; module
      rw [this]; exact h2.smul (by norm_num)
    · simp only [shrink, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module

omit [LinearOrder n] in
private lemma isClosed_setOf_posSemidef : IsClosed {M : Matrix n n ℝ | M.PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq ?_ continuous_id) (isClosed_iInter fun x ↦
    isClosed_le continuous_const ?_)
  · exact Continuous.matrix_conjTranspose continuous_id
  · exact Continuous.dotProduct continuous_const
      (Continuous.matrix_mulVec continuous_id continuous_const)

private lemma isClosed_halfBody : IsClosed (halfBody : Set (Upper n → ℝ)) := by
  have h1 : Continuous fun w : Upper n → ℝ ↦ -ofUpper w := continuous_ofUpper.neg
  have h2 : Continuous fun w : Upper n → ℝ ↦ 1 + ofUpper w := continuous_ofUpper.const_add 1
  exact (isClosed_setOf_posSemidef.preimage h1).inter (isClosed_setOf_posSemidef.preimage h2)

omit [Fintype n] in
private lemma convex_halfBody : Convex ℝ (halfBody : Set (Upper n → ℝ)) := by
  rintro v ⟨hv1, hv2⟩ w ⟨hw1, hw2⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · have : -ofUpper (a • v + b • w) = a • (-ofUpper v) + b • (-ofUpper w) := by
      simp only [map_add, map_smul]; module
    rw [this]; exact (hv1.smul ha).add (hw1.smul hb)
  · have : 1 + ofUpper (a • v + b • w) = a • (1 + ofUpper v) + b • (1 + ofUpper w) := by
      simp only [map_add, map_smul]
      have : (1 : Matrix n n ℝ) = (a + b) • 1 := by rw [hab, one_smul]
      conv_lhs => rw [this]
      module
    rw [this]; exact (hv2.smul ha).add (hw2.smul hb)

/-- The upper-triangle coordinates `w` with `-ofUpper w` positive definite and
`1 + ofUpper w` positive semidefinite. -/
private def hurwitzBody : Set (Upper n → ℝ) :=
  {w | (-ofUpper w).PosDef ∧ (1 + ofUpper w).PosSemidef}

/-- A negative semidefinite matrix that is not negative definite has the eigenvalue `0`, so shifting
it by a positive multiple of the identity destroys semidefiniteness. -/
private lemma not_posSemidef_sub_of_not_posDef {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (hB' : ¬ B.PosDef) {ε : ℝ} (hε : 0 < ε) : ¬ (B - ε • 1).PosSemidef := by
  intro h
  have hspec := (Matrix.posDef_iff_forall_mem_spectrum hB.1).not.1 hB'
  push Not at hspec
  obtain ⟨x, hx, hx0⟩ := hspec
  have hx1 : 0 ≤ x := (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.1 hB).2 hx
  have hx2 : x = 0 := le_antisymm hx0 hx1
  have hmem : x - ε ∈ spectrum ℝ (B - ε • 1) := by
    have : x - ε ∈ spectrum ℝ B - ({ε} : Set ℝ) := ⟨x, hx, ε, rfl, rfl⟩
    rw [spectrum.sub_singleton_eq] at this
    simpa [Algebra.algebraMap_eq_smul_one] using this
  have : 0 ≤ x - ε := (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.1 h).2 hmem
  linarith

private lemma halfBody_diff_subset_frontier :
    (halfBody : Set (Upper n → ℝ)) \ hurwitzBody ⊆ frontier halfBody := by
  rintro w ⟨hw, hw'⟩
  refine ⟨subset_closure hw, fun hint ↦ ?_⟩
  have hnd : ¬ (-ofUpper w).PosDef := fun h ↦ hw' ⟨h, hw.2⟩
  have hcont : Continuous fun ε : ℝ ↦ w + ε • identityUpper := by fun_prop
  have hmem : (fun ε : ℝ ↦ w + ε • identityUpper) ⁻¹' interior halfBody ∈ nhds (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hint)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hε : (δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have := (interior_subset (hball hε)).1
  refine not_posSemidef_sub_of_not_posDef hw.1 hnd (half_pos hδ) ?_
  have e : -ofUpper (w + (δ / 2) • identityUpper) = -ofUpper w - (δ / 2) • 1 := by
    rw [map_add, map_smul, ofUpper_identityUpper]; module
  rwa [e] at this

private lemma isHurwitz_ofUpper_iff (v : Upper n → ℝ) :
    (ofUpper v).IsHurwitz ↔ (-ofUpper v).PosDef :=
  Matrix.isHurwitz_iff_posDef_neg (Matrix.isHermitian_iff_isSymm.1 (ofUpper_isHermitian v))

private lemma preimage_spectralRadiusBall :
    ofUpper ⁻¹' {A : Matrix n n ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1} =
      (closedBody : Set (Upper n → ℝ)) := by
  ext v
  exact Matrix.forall_mem_spectrum_abs_le_one_iff (ofUpper_isHermitian v)

private lemma preimage_spectralRadiusBall_inter_isHurwitz :
    ofUpper ⁻¹' ({A : Matrix n n ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1} ∩ {A | A.IsHurwitz}) =
      (hurwitzBody : Set (Upper n → ℝ)) := by
  ext v
  simp only [Set.preimage_inter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Matrix.forall_mem_spectrum_abs_le_one_iff (ofUpper_isHermitian v), isHurwitz_ofUpper_iff]
  constructor
  · rintro ⟨⟨_, h2⟩, h⟩
    exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    refine ⟨⟨?_, h2⟩, h⟩
    have : (1 : Matrix n n ℝ) - ofUpper v = 1 + -ofUpper v := by abel
    rw [this]
    exact Matrix.PosSemidef.one.add h.posSemidef

private lemma abs_apply_le_two {v : Upper n → ℝ} (hv : v ∈ (closedBody : Set (Upper n → ℝ)))
    (p : Upper n) : |v p| ≤ 2 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hA := ofUpper_isHermitian v
  have hval : v ⟨(i, j), hij⟩ = ofUpper v i j := by
    simp [ofUpper_apply, min_eq_left hij, max_eq_right hij]
  rw [hval]
  have h1 := hv.1
  have h2 := hv.2
  have hd : ∀ k, |ofUpper v k k| ≤ 1 := fun k ↦ by
    have a := h1.diag_nonneg (i := k)
    have b := h2.diag_nonneg (i := k)
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq] at a b
    rw [abs_le]; constructor <;> linarith
  by_cases hij' : i = j
  · subst hij'; linarith [hd i]
  · have := h1.two_mul_abs_le i j
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hij', Matrix.one_apply_eq, zero_sub,
      abs_neg] at this
    linarith [(abs_le.1 (hd i)).1, (abs_le.1 (hd j)).1, abs_nonneg (ofUpper v i j)]

private lemma volume_closedBody_lt_top : volume (closedBody : Set (Upper n → ℝ)) < ⊤ := by
  have hsub : (closedBody : Set (Upper n → ℝ)) ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-2 : ℝ) 2 :=
    fun v hv p _ ↦ abs_le.1 (abs_apply_le_two hv p)
  exact lt_of_le_of_lt (measure_mono hsub)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top

private lemma volume_closedBody_pos : 0 < volume (closedBody : Set (Upper n → ℝ)) := by
  set r : ℝ := 1 / (Fintype.card n + 1) with hr
  have hrpos : 0 < r := by positivity
  have hsub : Metric.ball (0 : Upper n → ℝ) r ⊆ closedBody := fun v hv ↦ by
    have hv' : ∀ p, |v p| ≤ r := fun p ↦ by
      have := (norm_le_pi_norm v p).trans (mem_ball_zero_iff.1 hv).le
      simpa using this
    refine Matrix.posSemidef_one_sub_and_add_of_abs_le (ofUpper_isHermitian v) hrpos.le ?_
      fun i j ↦ ?_
    · rw [hr, one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    · simpa [ofUpper_apply] using hv' _
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ hrpos) (measure_mono hsub)

private lemma volume_halfBody :
    volume (halfBody : Set (Upper n → ℝ)) =
      (2 : ENNReal)⁻¹ ^ Fintype.card (Upper n) * volume (closedBody : Set (Upper n → ℝ)) := by
  have := Measure.addHaar_image_homothety (volume : Measure (Upper n → ℝ)) (-identityUpper)
    (1 / 2 : ℝ) closedBody
  rw [Module.finrank_fintype_fun_eq_card] at this
  change volume (shrink '' closedBody) = _ at this
  rw [shrink_image_closedBody] at this
  rw [this, abs_of_nonneg (by positivity), one_div, inv_pow,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp [ENNReal.inv_pow]

private lemma volume_hurwitzBody :
    volume (hurwitzBody : Set (Upper n → ℝ)) = volume (halfBody : Set (Upper n → ℝ)) := by
  refine le_antisymm (measure_mono fun w hw ↦ ⟨hw.1.posSemidef, hw.2⟩) ?_
  calc volume (halfBody : Set (Upper n → ℝ))
      ≤ volume (hurwitzBody ∪ frontier (halfBody : Set (Upper n → ℝ))) := by
        refine measure_mono fun w hw ↦ ?_
        by_cases h : w ∈ (hurwitzBody : Set (Upper n → ℝ))
        · exact Or.inl h
        · exact Or.inr (halfBody_diff_subset_frontier ⟨hw, h⟩)
    _ ≤ volume (hurwitzBody : Set (Upper n → ℝ)) +
          volume (frontier (halfBody : Set (Upper n → ℝ))) :=
        measure_union_le _ _
    _ = volume (hurwitzBody : Set (Upper n → ℝ)) := by
        have h0 : volume (frontier (halfBody : Set (Upper n → ℝ))) = 0 :=
          Convex.addHaar_frontier volume (convex_halfBody (n := n))
        rw [h0, add_zero]

/-- **The probability that a uniform symmetric matrix of spectral radius at most one is Hurwitz**
is `2 ^ (-d)`, where `d = n (n + 1) / 2` is the dimension of the space of symmetric matrices. This
is the formula of Calafiore and Dabbene for the ensemble `USρ_n`, here for every ordered index type.
The proof shrinks the body `{-1 ≼ X ≼ 1}` by the homothety `X ↦ (X - 1) / 2` onto `{-1 ≼ X ≼ 0}`. -/
theorem uniformSymmetric_spectralRadius_isHurwitz_card :
    uniformSymmetric {A : Matrix n n ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1} {A | A.IsHurwitz} =
      (2 : ENNReal)⁻¹ ^ Fintype.card {p : n × n // p.1 ≤ p.2} := by
  have hemb : MeasurableEmbedding (ofUpper (n := n)) :=
    continuous_ofUpper.measurableEmbedding ofUpper_injective
  have hH : MeasurableSet {A : Matrix n n ℝ | A.IsHurwitz} := Matrix.measurableSet_setOf_isHurwitz
  have hdef : uniformSymmetric {A : Matrix n n ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1} =
      ((volume : Measure (Upper n → ℝ)).map ofUpper)[|{A : Matrix n n ℝ |
        ∀ z ∈ spectrum ℝ A, |z| ≤ 1}] := rfl
  rw [hdef, cond_apply' hH, hemb.map_apply, hemb.map_apply, preimage_spectralRadiusBall,
    preimage_spectralRadiusBall_inter_isHurwitz, volume_hurwitzBody, volume_halfBody,
    mul_comm, mul_assoc, ENNReal.mul_inv_cancel volume_closedBody_pos.ne'
      volume_closedBody_lt_top.ne, mul_one]

end

end

/-- The number of pairs `i ≤ j` in `Fin n` is `n (n + 1) / 2`. -/
theorem card_fin_upper (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  have h1 : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = ∑ i : Fin n, (n - i) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.card_filter, ← Fin.card_Ici (n := n) i]
    congr 1
    ext j
    simp
  rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦ n - i) n]
  have h2 : ∑ i ∈ Finset.range n, (n - i) = ∑ i ∈ Finset.range n, (i + 1) := by
    rw [← Finset.sum_range_reflect (fun i ↦ i + 1) n]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.1 hi
    omega
  rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rcases n with _ | n
  · simp
  · have h3 : (∑ i ∈ Finset.range (n + 1), i) * 2 = (n + 1) * n := by
      simpa using Finset.sum_range_id_mul_two (n + 1)
    symm
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    nlinarith [h3]

/-- **Calafiore and Dabbene's `USρ_n` formula.** A matrix drawn uniformly from the real symmetric
`n × n` matrices of spectral radius at most `1` is Hurwitz with probability `2 ^ (-n (n + 1) / 2)`.
The book obtains this from a Selberg integral; here it follows from the homothety
`X ↦ (X - 1) / 2` carrying `{-1 ≼ X ≼ 1}` onto `{-1 ≼ X ≼ 0}`, which scales the volume by
`2 ^ (-n (n + 1) / 2)`, and the fact that the singular matrices form a null set. This is the
book's own result and not one of the entry's open problems. -/
theorem uniformSymmetric_spectralRadius_isHurwitz (n : ℕ) :
    uniformSymmetric {A : Matrix (Fin n) (Fin n) ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1}
        {A | A.IsHurwitz} = ((2 : ENNReal) ^ (n * (n + 1) / 2))⁻¹ := by
  rw [uniformSymmetric_spectralRadius_isHurwitz_card, card_fin_upper, ENNReal.inv_pow]

/-- For `1 × 1` matrices (real numbers in `[-1, 1]`) the probability is `1 / 2`. -/
theorem uniformSymmetric_spectralRadius_isHurwitz_one :
    uniformSymmetric {A : Matrix (Fin 1) (Fin 1) ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1}
        {A | A.IsHurwitz} = 1 / 2 := by
  rw [uniformSymmetric_spectralRadius_isHurwitz]
  norm_num

/-- For `2 × 2` symmetric matrices the probability is `1 / 8`. -/
theorem uniformSymmetric_spectralRadius_isHurwitz_two :
    uniformSymmetric {A : Matrix (Fin 2) (Fin 2) ℝ | ∀ z ∈ spectrum ℝ A, |z| ≤ 1}
        {A | A.IsHurwitz} = 1 / 8 := by
  rw [uniformSymmetric_spectralRadius_isHurwitz]
  norm_num

end ProbabilityTheory
