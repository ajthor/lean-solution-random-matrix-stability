module

public import Mathlib.Probability.Independence.Basic

/-!
# Independent random variables almost surely differ

If `X` and `Y` are independent real random variables and the law of `X` has no atoms, then
`X = Y` has probability zero.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Two independent real random variables, one of which has an atomless law, are almost surely
different. -/
theorem IndepFun.measure_eq_eq_zero {X Y : Ω → ℝ} (h : IndepFun X Y μ) (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) (hat : ∀ a : ℝ, μ.map X {a} = 0) : μ {ω | X ω = Y ω} = 0 := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have h1 : μ {ω | X ω = Y ω} = μ.map (fun ω ↦ (X ω, Y ω)) {p | p.1 = p.2} := by
    rw [Measure.map_apply_of_aemeasurable hXY hdiag]; rfl
  have h2 := h.map_prod_eq_prod_map_map hX hY
  rw [h1, h2, Measure.prod_apply_symm hdiag]
  simp [hat]

end ProbabilityTheory
