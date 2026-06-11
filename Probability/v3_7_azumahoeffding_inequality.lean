import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace AzumaUpstream

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

def shift (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq i := ℱ (i + 1)
  mono' i j hij := ℱ.mono' (by omega)
  le' i := ℱ.le' (i + 1)

theorem azuma_hoeffding_martingale [StandardBorelSpace Ω] [IsZeroOrProbabilityMeasure μ]
    {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {c : ℕ → NNReal} {n : ℕ}
    (hadapt : Adapted ℱ M)
    (h0 : HasSubgaussianMGF (fun ω => M 1 ω - M 0 ω) (c 0) μ)
    (hcond : ∀ i, HasCondSubgaussianMGF (ℱ (i + 1)) (ℱ.le (i + 1))
              (fun ω => M (i + 2) ω - M (i + 1) ω) (c (i + 1)) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ M n ω - M 0 ω}
      ≤ Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, c i)) := by
  set Y : ℕ → Ω → ℝ := fun i ω => M (i + 1) ω - M i ω with hY

  have hadaptY : StronglyAdapted (shift ℱ) Y := fun i =>
    (hadapt (i + 1)).stronglyMeasurable.sub
      ((hadapt i).stronglyMeasurable.mono (ℱ.mono' (Nat.le_succ i)))

  have key := measure_sum_ge_le_of_hasCondSubgaussianMGF (ℱ := shift ℱ) (Y := Y) (cY := c)
    hadaptY h0 n (fun i _ => hcond i) hε

  have hset : {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} = {ω | ε ≤ M n ω - M 0 ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, hY, Finset.sum_range_sub (fun k => M k ω) n]
  rwa [hset] at key

end AzumaUpstream
