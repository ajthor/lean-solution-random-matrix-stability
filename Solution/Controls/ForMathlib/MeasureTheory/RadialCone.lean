module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cones and radial laws

A *cone* in a real vector space is a set closed under multiplication by positive scalars. In a
finite-dimensional normed space `E` with Haar measure `volume`, a measurable cone `S` takes the same
proportion of every centered ball: `volume (S ∩ ball 0 r) / volume (ball 0 r)` does not depend on
`r > 0`. Consequently it takes that same proportion of every set of the form `{x | ‖x‖ ∈ I}` with
`I` an initial segment of `[0, ∞)`, and, by the layer-cake formula, of every law whose density is a
decreasing function of `‖x‖`.

## Main results

* `MeasureTheory.measure_inter_mul_eq_of_radial`: for a cone `S` and a set `T` with
  `x ∈ T → ‖y‖ ≤ ‖x‖ → y ∈ T`, `vol (S ∩ T) * vol (ball 0 1) = vol (S ∩ ball 0 1) * vol T`.
-/

@[expose] public section

open Metric Set
open scoped Pointwise

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [μ.IsAddHaarMeasure] in
private lemma smul_set_eq_of_cone (hS : ∀ c : ℝ, 0 < c → ∀ x ∈ S, c • x ∈ S) {c : ℝ}
    (hc : 0 < c) :
    c • S = S := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hS c hc x hx
  · intro x hx
    exact ⟨c⁻¹ • x, hS c⁻¹ (inv_pos.2 hc) x hx, by simp [smul_smul, hc.ne']⟩

omit [Nontrivial E] in
/-- The measure of the part of a cone in the ball of radius `r` is `r ^ d` times that in the unit
ball. -/
theorem addHaar_inter_ball_of_cone (hS : ∀ c : ℝ, 0 < c → ∀ x ∈ S, c • x ∈ S) {r : ℝ}
    (hr : 0 < r) :
    μ (S ∩ ball (0 : E) r) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * μ (S ∩ ball (0 : E) 1) := by
  have h : S ∩ ball (0 : E) r = r • (S ∩ ball (0 : E) 1) := by
    have hinj : Function.Injective fun x : E ↦ r • x := smul_right_injective E hr.ne'
    simp only [← Set.image_smul]
    rw [Set.image_inter hinj]
    simp only [Set.image_smul]
    rw [smul_set_eq_of_cone hS hr, smul_unitBall_of_pos hr]
  rw [h, Measure.addHaar_smul, abs_of_nonneg (pow_nonneg hr.le _)]

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
/-- The measure of a set is the supremum of its measures in the balls of radii `k + 1`. -/
private lemma measure_eq_iSup_inter_ball (A : Set E) :
    μ A = ⨆ k : ℕ, μ (A ∩ ball (0 : E) (k + 1)) := by
  have hmono : Monotone fun k : ℕ ↦ A ∩ ball (0 : E) (k + 1) := fun a b hab ↦
    Set.inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hab 1))
  rw [← hmono.measure_iUnion, ← Set.inter_iUnion]
  have : (⋃ k : ℕ, ball (0 : E) (k + 1)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact Set.mem_iUnion.2 ⟨k, by simpa using hk.trans (by linarith)⟩
  rw [this, Set.inter_univ]

/-- A measurable cone has the same proportion of every set that is closed under shrinking the norm
of its points. -/
theorem addHaar_inter_mul_eq_of_radial (hS : ∀ c : ℝ, 0 < c → ∀ x ∈ S, c • x ∈ S) {T : Set E}
    (hT : ∀ x ∈ T, ∀ y : E, ‖y‖ ≤ ‖x‖ → y ∈ T) :
    μ (S ∩ T) * μ (ball (0 : E) 1) = μ (S ∩ ball (0 : E) 1) * μ T := by
  set K : Set ℝ := {r | 0 < r ∧ ball (0 : E) r ⊆ T} with hK
  have hKx : ∀ x ∈ T, x ≠ 0 → ‖x‖ ∈ K := fun x hx hx0 ↦
    ⟨norm_pos_iff.2 hx0, fun y hy ↦ hT x hx y (le_of_lt (mem_ball_zero_iff.1 hy))⟩
  by_cases hbdd : BddAbove K
  · by_cases hne : K.Nonempty
    · -- a bounded nonempty family of radii: `T` is a ball up to its boundary sphere
      set R := sSup K with hR
      have hRpos : 0 < R := by
        obtain ⟨r, hr⟩ := hne
        exact lt_of_lt_of_le hr.1 (le_csSup hbdd hr)
      have hball : ball (0 : E) R ⊆ T := fun y hy ↦ by
        obtain ⟨r, hrK, hyr⟩ := exists_lt_of_lt_csSup hne (mem_ball_zero_iff.1 hy)
        exact hrK.2 (mem_ball_zero_iff.2 hyr)
      have hsub : T ⊆ closedBall (0 : E) R := fun x hx ↦ by
        by_cases hx0 : x = 0
        · simp [hx0, hRpos.le]
        · exact mem_closedBall_zero_iff.2 (le_csSup hbdd (hKx x hx hx0))
      have hT1 : μ T = μ (ball (0 : E) R) := by
        refine le_antisymm ?_ (measure_mono hball)
        calc μ T ≤ μ (closedBall (0 : E) R) := measure_mono hsub
          _ = μ (ball (0 : E) R) := Measure.addHaar_closedBall_eq_addHaar_ball μ 0 R
      have hT2 : μ (S ∩ T) = μ (S ∩ ball (0 : E) R) := by
        refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ hball))
        calc μ (S ∩ T) ≤ μ ((S ∩ ball (0 : E) R) ∪ sphere (0 : E) R) := by
              refine measure_mono fun x hx ↦ ?_
              have := hsub hx.2
              rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 this) with h | h
              · exact Or.inl ⟨hx.1, mem_ball_zero_iff.2 h⟩
              · exact Or.inr (mem_sphere_zero_iff_norm.2 h)
          _ ≤ μ (S ∩ ball (0 : E) R) + μ (sphere (0 : E) R) := measure_union_le _ _
          _ = μ (S ∩ ball (0 : E) R) := by rw [Measure.addHaar_sphere, add_zero]
      rw [hT1, hT2, addHaar_inter_ball_of_cone μ hS hRpos, Measure.addHaar_ball_of_pos μ 0 hRpos]
      ring
    · -- no radius works, so `T ⊆ {0}`
      have : T ⊆ {0} := fun x hx ↦ by
        by_contra hx0
        exact hne ⟨‖x‖, hKx x hx hx0⟩
      have h0 : μ T = 0 := measure_mono_null this (measure_singleton 0)
      rw [h0, measure_mono_null (Set.inter_subset_right.trans this) (measure_singleton 0)]
      simp
  · -- arbitrarily large radii work, so `T` is the whole space
    have hTuniv : T = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨r, hrK, hxr⟩ := not_bddAbove_iff.1 hbdd ‖x‖
      exact hrK.2 (mem_ball_zero_iff.2 hxr)
    subst hTuniv
    rw [Set.inter_univ, measure_eq_iSup_inter_ball μ S, measure_eq_iSup_inter_ball μ Set.univ,
      ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine iSup_congr fun k ↦ ?_
    have hk : (0 : ℝ) < k + 1 := by positivity
    rw [addHaar_inter_ball_of_cone μ hS hk, Set.univ_inter, Measure.addHaar_ball_of_pos μ 0 hk]
    ring

/-- A measurable cone has the same proportion of every law whose density is a nonnegative
decreasing function of the norm: `ρ S * vol (ball 0 1) = vol (S ∩ ball 0 1) * ρ univ`. -/
theorem withDensity_cone_mul_eq (hS : ∀ c : ℝ, 0 < c → ∀ x ∈ S, c • x ∈ S)
    (hSm : MeasurableSet S) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ g r)
    (hanti : AntitoneOn g (Set.Ici 0)) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) S * μ (ball (0 : E) 1) =
      μ (S ∩ ball (0 : E) 1) * μ.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) Set.univ := by
  have hf : Measurable fun x : E ↦ g ‖x‖ := hg.comp measurable_norm
  have hlt : ∀ t : ℝ, MeasurableSet {x : E | t < g ‖x‖} := fun t ↦
    measurableSet_lt measurable_const hf
  have hnn : ∀ A : Set E, 0 ≤ᵐ[μ.restrict A] fun x : E ↦ g ‖x‖ := fun A ↦
    Filter.Eventually.of_forall fun x ↦ hg0 _
  have hcake : ∀ A : Set E, MeasurableSet A →
      μ.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) A =
        ∫⁻ t in Set.Ioi 0, μ (A ∩ {x : E | t < g ‖x‖}) := fun A hA ↦ by
    rw [withDensity_apply _ hA, lintegral_eq_lintegral_meas_lt _ (hnn A) hf.aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    rw [Measure.restrict_apply (hlt t), Set.inter_comm]
  have hrad : ∀ t : ℝ, μ (S ∩ {x : E | t < g ‖x‖}) * μ (ball (0 : E) 1) =
      μ (S ∩ ball (0 : E) 1) * μ {x : E | t < g ‖x‖} := fun t ↦
    addHaar_inter_mul_eq_of_radial μ hS fun x hx y hy ↦ lt_of_lt_of_le hx
      (hanti (Set.mem_Ici.2 (norm_nonneg y)) (Set.mem_Ici.2 ((norm_nonneg y).trans hy)) hy)
  rw [hcake S hSm, hcake Set.univ MeasurableSet.univ,
    ← lintegral_mul_const' _ _ (measure_ball_lt_top).ne,
    ← lintegral_const_mul' _ _ (measure_inter_lt_top_of_right_ne_top measure_ball_lt_top.ne).ne]
  simp only [Set.univ_inter]
  exact lintegral_congr hrad

/-- **Two radial laws give a cone the same probability.** If two probability measures on `E` have
densities with respect to Haar measure that are decreasing functions of the norm, they give the
same mass to every measurable cone.

This covers exactly the laws with an antitone radial density. The statement for all
rotation-invariant laws is also true, but its proof needs Haar measure on the orthogonal group of
`E`, which Mathlib does not have. -/
theorem withDensity_cone_eq (hS : ∀ c : ℝ, 0 < c → ∀ x ∈ S, c • x ∈ S)
    (hSm : MeasurableSet S) {g h : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ r, 0 ≤ g r)
    (hganti : AntitoneOn g (Set.Ici 0)) (hh : Measurable h) (hh0 : ∀ r, 0 ≤ h r)
    (hhanti : AntitoneOn h (Set.Ici 0))
    (hgp : μ.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) Set.univ = 1)
    (hhp : μ.withDensity (fun x ↦ ENNReal.ofReal (h ‖x‖)) Set.univ = 1) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (g ‖x‖)) S =
      μ.withDensity (fun x ↦ ENNReal.ofReal (h ‖x‖)) S := by
  have h1 := withDensity_cone_mul_eq μ hS hSm hg hg0 hganti
  have h2 := withDensity_cone_mul_eq μ hS hSm hh hh0 hhanti
  rw [hgp, mul_one] at h1
  rw [hhp, mul_one] at h2
  have hω0 : μ (ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hω : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  exact (ENNReal.mul_left_inj hω0 hω).1 (h1.trans h2.symm)

end MeasureTheory
