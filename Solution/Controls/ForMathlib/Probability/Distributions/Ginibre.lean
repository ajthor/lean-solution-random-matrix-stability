module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance

/-!
# The real Ginibre ensemble and the Gaussian orthogonal ensemble

The real Ginibre ensemble is the distribution of a random square matrix whose entries are
independent standard Gaussian random variables. The Gaussian orthogonal ensemble is the
distribution of the symmetric part `(X + Xᵀ) / 2` of such a matrix `X`.

## Main definitions

* `ProbabilityTheory.ginibreReal n`: the real Ginibre ensemble on `Matrix n n ℝ`.
* `ProbabilityTheory.gaussianOrthogonalEnsemble n`: the Gaussian orthogonal ensemble on
  `Matrix n n ℝ`.

## Main results

* `ProbabilityTheory.iIndepFun_ginibreReal`: under the real Ginibre ensemble the entries are
  independent.
* `ProbabilityTheory.ginibreReal_map_apply`: each entry is a standard Gaussian.
* `ProbabilityTheory.ae_transpose_eq_gaussianOrthogonalEnsemble`: the Gaussian orthogonal ensemble
  is supported on symmetric matrices.
* `ProbabilityTheory.gaussianOrthogonalEnsemble_map_apply_self`,
  `ProbabilityTheory.gaussianOrthogonalEnsemble_map_apply_of_ne`: its diagonal entries have
  variance `1` and its off-diagonal entries have variance `1 / 2`.
* `ProbabilityTheory.iIndepFun_gaussianOrthogonalEnsemble`: its entries on and above the diagonal
  are independent; with the two previous results this determines the ensemble.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable (n : Type*) [Fintype n]

/-- The real Ginibre ensemble: the distribution on `Matrix n n ℝ` of a random matrix whose `n²`
entries are independent standard Gaussian random variables. In the control literature
(Calafiore and Dabbene) this is the ensemble `G_n`. The name follows Mathlib's `gaussianReal`;
the complex Ginibre ensemble is not defined here. -/
noncomputable def ginibreReal : Measure (Matrix n n ℝ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1

instance : IsProbabilityMeasure (ginibreReal n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : n ↦ Measure.pi fun _ : n ↦
    gaussianReal 0 1))

/-- Under the real Ginibre ensemble the `n²` entries of the matrix are independent random
variables. -/
theorem iIndepFun_ginibreReal :
    iIndepFun (fun (p : n × n) (A : Matrix n n ℝ) ↦ A p.1 p.2) (ginibreReal n) := by
  have h := iIndepFun_uncurry_infinitePi' (𝓧 := fun _ _ ↦ ℝ) (X := fun _ _ x ↦ x)
    (fun (_ : n) (_ : n) ↦ gaussianReal 0 1) (fun _ _ ↦ measurable_id)
  simp_rw [Measure.infinitePi_eq_pi] at h
  exact h

variable {n}

/-- Under the real Ginibre ensemble each entry of the matrix is a standard Gaussian random
variable. -/
theorem ginibreReal_map_apply (i j : n) :
    (ginibreReal n).map (fun A ↦ A i j) = gaussianReal 0 1 := by
  have hi := measurePreserving_eval (fun _ : n ↦ Measure.pi fun _ : n ↦ gaussianReal 0 1) i
  have hj := measurePreserving_eval (fun _ : n ↦ gaussianReal 0 1) j
  exact (hj.comp hi).map_eq

variable (n)

/-- The Gaussian orthogonal ensemble: the distribution on `Matrix n n ℝ` of `(X + Xᵀ) / 2`, where
`X` is drawn from the real Ginibre ensemble. The matrix is symmetric, its diagonal entries are
standard Gaussian, its off-diagonal entries are Gaussian with variance `1 / 2`, and the entries on
and above the diagonal are independent (`gaussianOrthogonalEnsemble_map_apply_self`,
`gaussianOrthogonalEnsemble_map_apply_of_ne`, `iIndepFun_gaussianOrthogonalEnsemble`). In the
literature its density on the symmetric matrices is given as proportional to
`exp (-tr (A ^ 2) / 2)`; that description is not formalized here. This is the normalization of
Dean and Majumdar; other texts scale the matrix by a constant. -/
noncomputable def gaussianOrthogonalEnsemble : Measure (Matrix n n ℝ) :=
  (ginibreReal n).map fun X ↦ (1 / 2 : ℝ) • (X + X.transpose)

omit [Fintype n] in
/-- The map `X ↦ (X + Xᵀ) / 2` is measurable. -/
lemma measurable_symmetricPart :
    Measurable fun X : Matrix n n ℝ ↦ (1 / 2 : ℝ) • (X + X.transpose) := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  have hij : Measurable fun X : Matrix n n ℝ ↦ X i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hji : Measurable fun X : Matrix n n ℝ ↦ X j i :=
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  exact (hij.add hji).const_mul _

instance : IsProbabilityMeasure (gaussianOrthogonalEnsemble n) := by
  unfold gaussianOrthogonalEnsemble; infer_instance

variable {n}

/-- A matrix drawn from the Gaussian orthogonal ensemble is symmetric, almost surely. -/
theorem ae_transpose_eq_gaussianOrthogonalEnsemble :
    ∀ᵐ A ∂gaussianOrthogonalEnsemble n, A.transpose = A := by
  have hS : MeasurableSet {A : Matrix n n ℝ | A.transpose = A} := by
    have : {A : Matrix n n ℝ | A.transpose = A} = ⋂ i, ⋂ j, {A | A j i = A i j} := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← Matrix.ext_iff, Matrix.transpose_apply]
    rw [this]
    exact .iInter fun i ↦ .iInter fun j ↦ measurableSet_eq_fun
      ((measurable_pi_apply i).comp (measurable_pi_apply j))
      ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [gaussianOrthogonalEnsemble, ae_map_iff (measurable_symmetricPart n).aemeasurable hS]
  refine Filter.Eventually.of_forall fun X ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- Under the Gaussian orthogonal ensemble each diagonal entry is a standard Gaussian random
variable. -/
theorem gaussianOrthogonalEnsemble_map_apply_self (i : n) :
    (gaussianOrthogonalEnsemble n).map (fun A ↦ A i i) = gaussianReal 0 1 := by
  have hmii : Measurable fun X : Matrix n n ℝ ↦ X i i :=
    (measurable_pi_apply i).comp (measurable_pi_apply i)
  rw [gaussianOrthogonalEnsemble, Measure.map_map hmii (measurable_symmetricPart n),
    ← ginibreReal_map_apply i i]
  congr 1
  funext X
  simp only [Function.comp_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul]
  ring

/-- Under the Gaussian orthogonal ensemble each off-diagonal entry is a Gaussian random variable
with mean `0` and variance `1 / 2`. -/
theorem gaussianOrthogonalEnsemble_map_apply_of_ne {i j : n} (hij : i ≠ j) :
    (gaussianOrthogonalEnsemble n).map (fun A ↦ A i j) = gaussianReal 0 (1 / 2) := by
  have hmij : Measurable fun X : Matrix n n ℝ ↦ X i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hmji : Measurable fun X : Matrix n n ℝ ↦ X j i :=
    (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hind : IndepFun (fun X : Matrix n n ℝ ↦ X i j) (fun X ↦ X j i) (ginibreReal n) :=
    (iIndepFun_ginibreReal n).indepFun (i := (i, j)) (j := (j, i))
      (by simp [Prod.ext_iff, hij])
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind
    ⟨hmij.aemeasurable, ginibreReal_map_apply i j⟩ ⟨hmji.aemeasurable, ginibreReal_map_apply j i⟩
  have hcomp : (fun A : Matrix n n ℝ ↦ A i j) ∘ (fun X ↦ (1 / 2 : ℝ) • (X + X.transpose)) =
      (fun x ↦ (1 / 2 : ℝ) * x) ∘ ((fun X : Matrix n n ℝ ↦ X i j) + fun X ↦ X j i) := by
    funext X
    simp [Matrix.transpose_apply, mul_add]
  rw [gaussianOrthogonalEnsemble, Measure.map_map hmij (measurable_symmetricPart n), hcomp,
    ← Measure.map_map (measurable_const_mul _) (hmij.add hmji), hsum, gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    norm_num

/-- The linear map `z ↦ ((z (i, j) + z (j, i)) / 2)_{i ≤ j}`: the entries on and above the
diagonal of the symmetric part, as a function of the entries. -/
private noncomputable def upperSymmetricPart [LinearOrder n] :
    ((n × n) → ℝ) →L[ℝ] ({p : n × n // p.1 ≤ p.2} → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ (1 / 2 : ℝ) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ) (p.1.1, p.1.2) +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n × n ↦ ℝ) (p.1.2, p.1.1))


/-- Under the Gaussian orthogonal ensemble the entries on and above the diagonal are independent
random variables. With their laws (`gaussianOrthogonalEnsemble_map_apply_self`,
`gaussianOrthogonalEnsemble_map_apply_of_ne`) and symmetry
(`ae_transpose_eq_gaussianOrthogonalEnsemble`) this determines the ensemble. The proof uses that
the entries are jointly Gaussian and pairwise uncorrelated. -/
theorem iIndepFun_gaussianOrthogonalEnsemble [LinearOrder n] :
    iIndepFun (fun (p : {p : n × n // p.1 ≤ p.2}) (A : Matrix n n ℝ) ↦ A p.1.1 p.1.2)
      (gaussianOrthogonalEnsemble n) := by
  have hm : ∀ i j : n, Measurable fun A : Matrix n n ℝ ↦ A i j := fun i j ↦
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have hG : HasGaussianLaw (fun (A : Matrix n n ℝ) (q : n × n) ↦ A q.1 q.2) (ginibreReal n) := by
    refine (iIndepFun_ginibreReal n).hasGaussianLaw fun q ↦ ?_
    exact (HasLaw.mk (hm q.1 q.2).aemeasurable (ginibreReal_map_apply q.1 q.2)).hasGaussianLaw
  have hS := measurable_symmetricPart n
  -- the upper-triangle entries of `(X + Xᵀ) / 2`, as a function of `X`
  have hcomp : (fun A : Matrix n n ℝ ↦ fun p : {p : n × n // p.1 ≤ p.2} ↦ A p.1.1 p.1.2) ∘
      (fun X : Matrix n n ℝ ↦ (1 / 2 : ℝ) • (X + X.transpose)) =
      fun X ↦ upperSymmetricPart (fun q : n × n ↦ X q.1 q.2) := by
    funext X p
    simp [upperSymmetricPart]
  have hY : HasGaussianLaw (fun (A : Matrix n n ℝ) (p : {p : n × n // p.1 ≤ p.2}) ↦ A p.1.1 p.1.2)
      (gaussianOrthogonalEnsemble n) := by
    have hU : Measurable fun (A : Matrix n n ℝ) (p : {p : n × n // p.1 ≤ p.2}) ↦ A p.1.1 p.1.2 :=
      measurable_pi_iff.2 fun p ↦ hm p.1.1 p.1.2
    refine ⟨hU.aemeasurable, ?_⟩
    rw [gaussianOrthogonalEnsemble, Measure.map_map hU hS, hcomp]
    exact (hG.map_fun upperSymmetricPart).isGaussian_map
  refine hY.iIndepFun_of_covariance_eq_zero fun p q hpq ↦ ?_
  rw [gaussianOrthogonalEnsemble, covariance_map (hm _ _).aestronglyMeasurable
    (hm _ _).aestronglyMeasurable hS.aemeasurable]
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨⟨k, l⟩, hkl⟩ := q
  simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hpq hij hkl
  have hdisj : Disjoint ({(i, j), (j, i)} : Finset (n × n)) {(k, l), (l, k)} := by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    refine ⟨⟨fun h1 h2 ↦ hpq ⟨h1, h2⟩, fun h1 h2 ↦ ?_⟩, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
    · subst h1 h2; exact hpq ⟨le_antisymm hij hkl, le_antisymm hkl hij⟩
    · subst h1 h2; exact hpq ⟨le_antisymm hij hkl, le_antisymm hkl hij⟩
    · subst h1 h2; exact hpq ⟨rfl, rfl⟩
  have hind := (iIndepFun_ginibreReal n).indepFun_finset _ _ hdisj
    (fun q ↦ hm q.1 q.2)
  have hg : ∀ (a b : n × n) (s : Finset (n × n)) (ha : a ∈ s) (hb : b ∈ s),
      Measurable fun v : s → ℝ ↦ (1 / 2 : ℝ) * (v ⟨a, ha⟩ + v ⟨b, hb⟩) := fun a b s ha hb ↦
    by fun_prop
  have h := hind.comp (hg (i, j) (j, i) _ (by simp) (by simp))
    (hg (k, l) (l, k) _ (by simp) (by simp))
  have hL2 : ∀ a b : n, MemLp (fun X : Matrix n n ℝ ↦ (1 / 2 : ℝ) * (X a b + X b a)) 2
      (ginibreReal n) := fun a b ↦
    (((hG.eval (a, b)).memLp_two).add ((hG.eval (b, a)).memLp_two)).const_mul _
  convert h.covariance_eq_zero (hL2 i j) (hL2 k l) using 2 <;>
  · funext X
    simp only [Function.comp_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul]

end ProbabilityTheory
