module

public import Solution.Controls.ContinuousTime.Linear.HurwitzOpen
public import Solution.Controls.ForMathlib.Probability.Distributions.Ginibre
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.FieldSimp

/-!
# Finite sums for the probability of stability

Sample the lower corner of each box of width (m+1)⁻⁽ⁿ⁺¹⁾, adding (m+1)⁻¹ to the
diagonal before testing stability. This extra shift makes the test converge even
on matrices with imaginary-axis eigenvalues. The sums have exponential cost in
the number of entries. They give limits without a truncation error estimate.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Set Topology Polynomial
open scoped Matrix.Norms.Elementwise ENNReal

namespace GridSums
noncomputable section
variable {n : ℕ}

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev K (n : ℕ) := Fin n → Fin n → ℤ

private def detAt (z : ℂ) (B : M n) :=
  (Matrix.scalar (Fin n) z - B.map (algebraMap ℝ ℂ)).det

private theorem detAt_diff (z : ℂ) : Differentiable ℝ (detAt (n := n) z) := by
  unfold detAt
  simp only [Matrix.det_apply, Matrix.sub_apply, Matrix.map_apply,
    Units.smul_def, zsmul_eq_mul]
  change Differentiable ℝ (fun B : M n => ∑ σ : Equiv.Perm (Fin n),
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, ((Matrix.scalar (Fin n) z) (σ i) i -
      (B (σ i) i : ℂ)))
  have h (i j : Fin n) : Differentiable ℝ (fun B : M n => (B i j : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp
      ((differentiable_apply (𝕜 := ℝ) (F' := fun _ => ℝ) j).comp
        (differentiable_apply (F' := fun _ => Fin n → ℝ) i))
  fun_prop

private theorem gap {B : M n} {d : ℝ} (hd : 0 < d)
    (h : (d • (1 : M n) + B).IsHurwitz) (z : ℂ) (hz : 0 ≤ z.re) :
    d ^ n ≤ ‖detAt z B‖ := by
  let A := B.map (algebraMap ℝ ℂ)
  have shift : (d • (1 : M n) + B).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (d : ℂ) + A := by
    ext i j
    simp [Matrix.algebraMap_eq_diagonal, A, Matrix.one_apply, Matrix.diagonal_apply]
    split <;> simp
  have hp := A.charpoly_monic
  have hs := IsAlgClosed.splits A.charpoly
  have hc : A.charpoly.roots.card = n := by
    rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  change d ^ n ≤ ‖(Matrix.scalar (Fin n) z - A).det‖
  rw [← Matrix.eval_charpoly, hs.eval_eq_prod_roots_of_monic hp]
  change d ^ n ≤ normHom (α := ℂ) _
  rw [map_multiset_prod, Multiset.map_map]
  have he : d ^ n = (A.charpoly.roots.map fun _ => d).prod := by simp [hc]
  rw [he]
  apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hd.le)
  intro w hw
  have hw' := (Polynomial.mem_roots hp.ne_zero).mp hw
  have hm : w + d ∈ spectrum ℂ ((d • (1 : M n) + B).map (algebraMap ℝ ℂ)) := by
    rw [shift, spectrum.add_mem_add_iff, Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact hw'
  have hneg := h _ hm
  change d ≤ ‖z - w‖
  apply le_trans _ (Complex.re_le_norm _)
  simp at hneg ⊢
  linarith


private def step (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
private def scale (n m : ℕ) : ℝ := ((m : ℝ) + 1) ^ (n + 1)

private def code (m : ℕ) (X : M n) : K n := fun i j => ⌊X i j * scale n m⌋

private def corner (m : ℕ) (k : K n) : M n :=
  Matrix.of fun i j => (k i j : ℝ) / scale n m

private theorem err (X : M n) (m : ℕ) :
    ‖corner m (code m X) - X‖ ≤ step m ^ (n + 1) := by
  have hp : 0 < scale n m := by unfold scale; positivity
  rw [step,div_pow,one_pow]
  change _ ≤ 1 / scale n m
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  simp only [Matrix.sub_apply,corner,of_apply,code,Real.norm_eq_abs, abs_le]
  constructor
  · have h := Int.lt_floor_add_one (X i j * scale n m)
    field_simp
    rw [mul_comm (scale n m)]
    linarith
  · have h := Int.floor_le (X i j * scale n m)
    field_simp
    linarith


private theorem small : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem corner_limit (X : M n) :
    Tendsto (fun m => corner m (code m X)) atTop (𝓝 X) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (err X) (by simpa using small.pow (n+1))

private theorem eventually_correct {F : M n → M n} (hf : Differentiable ℝ F) (X : M n) :
    ∀ᶠ m in atTop, (step m • (1 : M n) + F (corner m (code m X))).IsHurwitz ↔
      (F X).IsHurwitz := by
  by_cases h : (F X).IsHurwitz
  · have ht := (small.smul_const (1 : M n)).add
      ((hf.continuous.tendsto X).comp (corner_limit X))
    rw [zero_smul,zero_add] at ht
    exact (ht.eventually (Matrix.isOpen_setOf_isHurwitz.eventually_mem h)).mono
      fun m hm => iff_of_true hm h
  · have hn := h
    unfold Matrix.IsHurwitz at hn
    push Not at hn
    obtain ⟨z,hz,hr⟩ := hn
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
      Matrix.eval_charpoly] at hz
    obtain ⟨c,hc,hb⟩ := (((detAt_diff z).comp hf) X).isBigO_sub.exists_pos
    have hs : Tendsto (fun m => c * step m) atTop (𝓝 0) := by
      simpa using small.const_mul c
    filter_upwards [(corner_limit X).eventually hb.bound,
      hs.eventually (gt_mem_nhds zero_lt_one)] with m hm hsmall
    apply iff_of_false _ h
    intro he
    have hp : 0 < step m := by unfold step; positivity
    change ‖detAt z (F (corner m (code m X))) - detAt z (F X)‖ ≤ _ at hm
    rw [show detAt z (F X) = 0 from hz, sub_zero] at hm
    have hu := (gap hp he z hr).trans (hm.trans (mul_le_mul_of_nonneg_left (err X m) hc.le))
    change c * step m < 1 at hsmall
    rw [pow_succ, ← mul_assoc, mul_comm c, mul_assoc] at hu
    exact (not_lt.mpr hu) (mul_lt_of_lt_one_right (pow_pos hp n) hsmall)

open scoped Classical in
/-- Grid indices accepted at level `m`. Scale each integer array by
`(m+1)⁻⁽ⁿ⁺¹⁾`, apply the matrix model, and require a spectral margin
strictly larger than `1/(m+1)`. Only finitely many spectra enter the test. -/
@[expose] public def gridCells (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) : Finset (Fin n → Fin n → ℤ) :=
  let r := ((m : ℤ) + 1) ^ (n + 2)
  let grid : Finset (Fin n → Fin n → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-r) r
  grid.filter fun k =>
    ((1 / ((m : ℝ) + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      F (Matrix.of fun i j => (k i j : ℝ) / ((m : ℝ) + 1) ^ (n + 1))).IsHurwitz

/-- The sum of the given law's masses on the accepted half-open boxes.
This uses ordinary joint rectangle probabilities, with no independence assumption. -/
@[expose] public def boxSum (μ : Measure (Matrix (Fin n) (Fin n) ℝ))
    (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : ENNReal :=
  ∑ k ∈ gridCells F m, μ {X | ∀ i j, ⌊X i j * ((m : ℝ) + 1) ^ (n + 1)⌋ = k i j}

/-- For independent standard Gaussian entries each box weight is a product
of one-dimensional standard normal probabilities on half-open intervals. -/
@[expose] public def gaussianSum
    (F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : ENNReal :=
  let d := ((m : ℝ) + 1) ^ (n + 1)
  ∑ k ∈ gridCells F m, ∏ i, ∏ j, gaussianReal 0 1
    (Ico ((k i j : ℝ) / d) (((k i j : ℝ) + 1) / d))

private def cell (m : ℕ) (k : K n) : Set (M n) := {X | ∀ i j, code m X i j = k i j}

private theorem measurable_cell (m : ℕ) (k : K n) : MeasurableSet (cell m k) := by
  simp only [cell, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  simp only [code, Int.floor_eq_iff]
  exact measurableSet_Ico.preimage
    (show Measurable (fun X : M n => X i j * scale n m) by fun_prop)

private theorem within (X : M n) :
    ∀ᶠ m : ℕ in atTop, ∀ i j, code m X i j ∈
      Finset.Icc (-(((m : ℤ) + 1) ^ (n + 2))) (((m : ℤ) + 1) ^ (n + 2)) := by
  simp only [eventually_all]
  intro i j
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |X i j|)] with m hm
  have hp : 0 < scale n m := by unfold scale; positivity
  have hd : ((m : ℝ) + 1) ^ (n + 2) = ((m : ℝ) + 1) * scale n m := by
    unfold scale
    ring
  have hx := abs_le.mp (show |X i j| ≤ (m : ℝ) + 1 by linarith)
  rw [Finset.mem_Icc, code]
  constructor
  · rw [Int.le_floor]
    push_cast
    rw [hd, ← neg_mul]
    exact mul_le_mul_of_nonneg_right hx.1 hp.le
  · apply Int.cast_le (R := ℝ) |>.mp
    apply (Int.floor_le _).trans
    push_cast
    rw [hd]
    exact mul_le_mul_of_nonneg_right hx.2 hp.le


private def event (F : M n → M n) (m : ℕ) := ⋃ k ∈ gridCells F m, cell m k

private theorem cell_unique {X : M n} {m : ℕ} {k : K n} :
    X ∈ cell m k ↔ code m X = k := by
  simp only [cell, mem_ofPred_eq, funext_iff]

private theorem sum_eq (μ : Measure (M n)) (F : M n → M n) (m : ℕ) :
    boxSum μ F m = μ (event F m) := by
  symm
  apply measure_biUnion_finset (f := cell m)
  · intro k _ l _ h
    exact disjoint_left.mpr fun _ hk hl =>
      h ((cell_unique.mp hk).symm.trans (cell_unique.mp hl))
  · exact fun k _ => measurable_cell m k

public section

/-- The finite box sums converge to the mass of stable outputs for any finite
input law and differentiable matrix map. This includes laws supported on
lower-dimensional sets, without a zero-boundary-mass hypothesis. -/
theorem boxSum_tendsto (μ : Measure (Matrix (Fin n) (Fin n) ℝ)) [IsFiniteMeasure μ]
    {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hf : Differentiable ℝ F) :
    Tendsto (boxSum μ F) atTop (𝓝 (μ.map F {X | X.IsHurwitz})) := by
  classical
  rw [show boxSum μ F = fun m => μ (event F m) from funext (sum_eq μ F),
    Measure.map_apply hf.continuous.measurable
      Matrix.measurableSet_setOf_isHurwitz]
  apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
  · intro m
    exact (gridCells F m).measurableSet_biUnion fun k _ => measurable_cell m k
  · intro X
    filter_upwards [within X, eventually_correct hf X] with m hm he
    simp only [event, mem_iUnion, cell_unique, exists_prop, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨k,hk,eq⟩
      subst k
      exact he.mp (Finset.mem_filter.mp hk).2
    · intro h
      refine ⟨code m X, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Fintype.mem_piFinset.mpr (hm i), he.mpr h⟩

private theorem weight (m : ℕ) (k : K n) :
    ginibreReal (Fin n) (cell m k) =
      ∏ i, ∏ j, gaussianReal 0 1
        (Ico ((k i j : ℝ) / scale n m) (((k i j : ℝ) + 1) / scale n m)) := by
  let J := fun i j => Ico ((k i j : ℝ) / scale n m) (((k i j : ℝ) + 1) / scale n m)
  have hp : 0 < scale n m := by unfold scale; positivity
  have h : cell m k = (univ.pi fun i => univ.pi (J i) : Set (Fin n → Fin n → ℝ)) := by
    ext X
    change X ∈ cell m k ↔ ∀ i ∈ (univ : Set (Fin n)), ∀ j ∈ (univ : Set (Fin n)), X i j ∈ J i j
    simp [cell, code, J, Int.floor_eq_iff, div_le_iff₀ hp, lt_div_iff₀ hp]
  rw [h]
  change (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (univ.pi fun i => univ.pi (J i)) = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- For independent standard normal entries the weights are products of interval probabilities, and
the sums still converge. -/
theorem gaussianSum_tendsto {F : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : Differentiable ℝ F) :
    Tendsto (gaussianSum F) atTop (𝓝 ((ginibreReal (Fin n)).map F {X | X.IsHurwitz})) := by
  have h : gaussianSum F = boxSum (ginibreReal (Fin n)) F := by
    funext m
    exact Finset.sum_congr rfl fun k _ => (weight m k).symm
  rw [h]
  exact boxSum_tendsto _ hf

end
end
end GridSums
