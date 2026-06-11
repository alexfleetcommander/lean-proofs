import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Kernel.Condexp

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BoundedAzuma

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω}

theorem hasCondSubgaussianMGF_of_mem_Icc
    (hm : m ≤ mΩ) [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hX : Measurable X)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (h0 : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ := by

  refine ⟨?_integrable_exp_mul, ?_mgf_le⟩
  case _integrable_exp_mul =>

    intro t
    rw [condExpKernel_comp_trim hm]

    refine Integrable.of_bound
      ((Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable)
      (Real.exp (|t| * max |a| |b|)) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * X ω ≤ |t * X ω| := le_abs_self _
      _ = |t| * |X ω| := abs_mul t (X ω)
      _ ≤ |t| * max |a| |b| :=
          mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hω.1 hω.2) (abs_nonneg t)
  case _mgf_le =>

    have hXint : Integrable X μ :=
      Integrable.of_bound hX.aestronglyMeasurable (max |a| |b|)
        (by filter_upwards [hb] with ω hω
            rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hω.1 hω.2)

    have hb_fiber : ∀ᵐ ω' ∂(μ.trim hm), ∀ᵐ x ∂(condExpKernel μ m ω'), X x ∈ Set.Icc a b :=
      Measure.ae_ae_of_ae_comp (by rw [condExpKernel_comp_trim hm]; exact hb)

    have h0trim : μ[X | m] =ᵐ[μ.trim hm] 0 :=
      (StronglyMeasurable.ae_eq_trim_iff hm stronglyMeasurable_condExp
        stronglyMeasurable_const).mpr h0
    have hmean : ∀ᵐ ω' ∂(μ.trim hm), ∫ x, X x ∂(condExpKernel μ m ω') = 0 := by
      filter_upwards [(condExp_ae_eq_trim_integral_condExpKernel hm hXint).symm, h0trim]
        with ω' h1 h2
      simpa [h2] using h1

    filter_upwards [hb_fiber, hmean] with ω' hb' h0'
    exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      hX.aemeasurable hb' h0').mgf_le

theorem azuma_hoeffding_bounded
    {Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} {c : ℕ → ℝ} {ℱ : Filtration ℕ mΩ}
    (hadapt : StronglyAdapted ℱ Y)
    (hmeas : ∀ i, Measurable (Y i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-(c i)) (c i))
    (hmean0 : ∫ ω, Y 0 ω ∂μ = 0)
    (hmart : ∀ i, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω}
      ≤ Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i) ^ 2)) := by
  have hSG : HasSubgaussianMGF (Y 0) ((‖c 0 - -(c 0)‖₊ / 2) ^ 2) μ :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hmeas 0).aemeasurable (hbound 0) hmean0
  have hCond : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1))
      ((‖c (i + 1) - -(c (i + 1))‖₊ / 2) ^ 2) μ :=
    fun i => hasCondSubgaussianMGF_of_mem_Icc (ℱ.le i) (hmeas (i + 1))
      (hbound (i + 1)) (hmart i)
  have key : μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω}
      ≤ Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n,
          ((‖c i - -(c i)‖₊ / 2) ^ 2 : NNReal))) :=
    measure_sum_ge_le_of_hasCondSubgaussianMGF hadapt hSG n
      (fun i _ => hCond i) hε

  have hterm : ∀ i, (((‖c i - -(c i)‖₊ / 2) ^ 2 : NNReal) : ℝ) = (c i) ^ 2 := by
    intro i
    push_cast
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_mul, abs_two,
        mul_div_cancel_left₀ _ (two_ne_zero), sq_abs]
  calc μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω}
      ≤ Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n,
          ((‖c i - -(c i)‖₊ / 2) ^ 2 : NNReal))) := key
    _ = Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i) ^ 2)) := by
        rw [NNReal.coe_sum, Finset.sum_congr rfl (fun i _ => hterm i)]

end BoundedAzuma
