import Mathlib

open MeasureTheory ProbabilityTheory

namespace Hoeffding

variable {ι : Type*} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem hoeffding_inequality [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (s : Finset ι) (a b : ι → ℝ)
    (hindep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hX : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ (∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ x, X i x ∂μ}
      ≤ Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  set c : ι → NNReal := fun i => (‖b i - a i‖₊ / 2) ^ 2 with hc_def
  set Y : ι → Ω → ℝ := fun i ω => X i ω - ∫ x, X i x ∂μ with hY_def

  have hsubY : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ :=
    fun i _ => hasSubgaussianMGF_of_mem_Icc (hmeas i) (hX i)

  have hindepY : iIndepFun Y μ :=
    hindep.comp (fun i z => z - ∫ x, X i x ∂μ) (fun i => by fun_prop)

  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubY hε

  have hc : ∀ i, (c i : ℝ) = (b i - a i) ^ 2 / 4 := by
    intro i
    simp only [hc_def, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnnorm, Real.norm_eq_abs]
    rw [div_pow, sq_abs]; norm_num
  have hsum : ((∑ i ∈ s, c i : NNReal) : ℝ) = (∑ i ∈ s, (b i - a i) ^ 2) / 4 := by
    rw [NNReal.coe_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => hc i)
  have hexp : -ε ^ 2 / (2 * ((∑ i ∈ s, c i : NNReal) : ℝ))
      = -2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
    rw [hsum]; ring
  rw [hexp] at key

  simp only [hY_def, Finset.sum_sub_distrib] at key
  exact key

end Hoeffding
