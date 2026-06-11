import Mathlib

open scoped BigOperators

namespace Minimax

variable {I J : Type*} [Fintype I] [Fintype J]

def payoff (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

theorem payoff_add_left (A : I → J → ℝ) (x x' : I → ℝ) (y : J → ℝ) :
    payoff A (x + x') y = payoff A x y + payoff A x' y := by
  simp only [payoff, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem payoff_smul_left (A : I → J → ℝ) (c : ℝ) (x : I → ℝ) (y : J → ℝ) :
    payoff A (c • x) y = c * payoff A x y := by
  simp only [payoff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

theorem payoff_add_right (A : I → J → ℝ) (x : I → ℝ) (y y' : J → ℝ) :
    payoff A x (y + y') = payoff A x y + payoff A x y' := by
  simp only [payoff, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem payoff_smul_right (A : I → J → ℝ) (c : ℝ) (x : I → ℝ) (y : J → ℝ) :
    payoff A x (c • y) = c * payoff A x y := by
  simp only [payoff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

theorem minimax_easy {α β : Type*} {L : Type*} [CompleteLattice L] (f : α → β → L) :
    ⨆ a, ⨅ b, f a b ≤ ⨅ b, ⨆ a, f a b :=
  iSup_iInf_le_iInf_iSup f

theorem payoff_eq_col (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    payoff A x y = ∑ j, y j * (∑ i, x i * A i j) := by
  rw [payoff, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem payoff_eq_row (A : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) :
    payoff A x y = ∑ i, x i * (∑ j, A i j * y j) := by
  rw [payoff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem le_payoff_of_forall_le {A : I → J → ℝ} {x : I → ℝ} {y : J → ℝ} {v : ℝ}
    (hy : y ∈ stdSimplex ℝ J) (h : ∀ j, v ≤ ∑ i, x i * A i j) :
    v ≤ payoff A x y := by
  rw [payoff_eq_col]
  calc v = v * ∑ j, y j := by rw [hy.2, mul_one]
    _ = ∑ j, v * y j := by rw [Finset.mul_sum]
    _ ≤ ∑ j, y j * (∑ i, x i * A i j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_comm v (y j)]
        exact mul_le_mul_of_nonneg_left (h j) (hy.1 j)

theorem payoff_le_of_forall_le {A : I → J → ℝ} {x : I → ℝ} {y : J → ℝ} {v : ℝ}
    (hx : x ∈ stdSimplex ℝ I) (h : ∀ i, (∑ j, A i j * y j) ≤ v) :
    payoff A x y ≤ v := by
  rw [payoff_eq_row]
  calc ∑ i, x i * (∑ j, A i j * y j)
      ≤ ∑ i, x i * v := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (h i) (hx.1 i)
    _ = (∑ i, x i) * v := by rw [Finset.sum_mul]
    _ = v := by rw [hx.2, one_mul]

theorem saddle_of_pure_guarantees {A : I → J → ℝ} {xs : I → ℝ} {ys : J → ℝ} {v : ℝ}
    (hx : xs ∈ stdSimplex ℝ I) (hy : ys ∈ stdSimplex ℝ J)
    (hcol : ∀ j, v ≤ ∑ i, xs i * A i j)
    (hrow : ∀ i, (∑ j, A i j * ys j) ≤ v) :
    payoff A xs ys = v ∧
    (∀ y ∈ stdSimplex ℝ J, payoff A xs ys ≤ payoff A xs y) ∧
    (∀ x ∈ stdSimplex ℝ I, payoff A x ys ≤ payoff A xs ys) := by
  have hge : v ≤ payoff A xs ys := le_payoff_of_forall_le hy hcol
  have hle : payoff A xs ys ≤ v := payoff_le_of_forall_le hx hrow
  have hval : payoff A xs ys = v := le_antisymm hle hge
  refine ⟨hval, fun y hyΔ => ?_, fun x hxΔ => ?_⟩
  · rw [hval]; exact le_payoff_of_forall_le hyΔ hcol
  · rw [hval]; exact payoff_le_of_forall_le hxΔ hrow

noncomputable def gRow (A : I → J → ℝ) [Nonempty J] (x : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => ∑ i, x i * A i j)

noncomputable def gCol (A : I → J → ℝ) [Nonempty I] (y : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ j, A i j * y j)

theorem gRow_le_gCol (A : I → J → ℝ) [Nonempty I] [Nonempty J]
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ stdSimplex ℝ I) (hy : y ∈ stdSimplex ℝ J) :
    gRow A x ≤ gCol A y := by
  have h1 : gRow A x ≤ payoff A x y := by
    unfold gRow
    exact le_payoff_of_forall_le hy (fun j => Finset.inf'_le _ (Finset.mem_univ j))
  have h2 : payoff A x y ≤ gCol A y := by
    unfold gCol
    exact payoff_le_of_forall_le hx
      (fun i => Finset.le_sup' (fun i => ∑ j, A i j * y j) (Finset.mem_univ i))
  exact le_trans h1 h2

theorem exists_row_maximizer (A : I → J → ℝ) [Nonempty I] [Nonempty J] :
    ∃ v : ℝ, ∃ xs ∈ stdSimplex ℝ I,
      (∀ j, v ≤ ∑ i, xs i * A i j) ∧ (∀ x ∈ stdSimplex ℝ I, gRow A x ≤ v) := by
  classical
  have hcont : Continuous (gRow A) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact ContinuousAt.finset_inf'_apply Finset.univ_nonempty
      (fun j _ => (continuous_finset_sum _
        (fun i _ => (continuous_apply i).mul continuous_const)).continuousAt)
  have hcompact : IsCompact (stdSimplex ℝ I) := isCompact_stdSimplex I
  have hne : (stdSimplex ℝ I).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩
  obtain ⟨xs, hxs, hmax⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
  exact ⟨gRow A xs, xs, hxs, fun j => Finset.inf'_le _ (Finset.mem_univ j), fun x hx => hmax hx⟩

theorem minimax_value_exists (A : I → J → ℝ) [Nonempty I] [Nonempty J] :
    ∃ v : ℝ, ∃ xs ∈ stdSimplex ℝ I, ∃ ys ∈ stdSimplex ℝ J,
      (∀ j, v ≤ ∑ i, xs i * A i j) ∧ (∀ i, (∑ j, A i j * ys j) ≤ v) := by
  classical
  obtain ⟨v, xs, hxs, hrowg, hmax⟩ := exists_row_maximizer A
  suffices hB : ∃ ys ∈ stdSimplex ℝ J, ∀ i, (∑ j, A i j * ys j) ≤ v by
    obtain ⟨ys, hys, hcolg⟩ := hB; exact ⟨v, xs, hxs, ys, hys, hrowg, hcolg⟩
  by_contra hcon
  push_neg at hcon

  set Φ : (J → ℝ) → (I → ℝ) := fun y i => ∑ j, A i j * y j with hΦ
  have hΦlin : IsLinearMap ℝ Φ := by
    refine ⟨fun y y' => ?_, fun c y => ?_⟩
    · funext i; simp only [hΦ, Pi.add_apply, mul_add]; rw [Finset.sum_add_distrib]
    · funext i; simp only [hΦ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hΦcont : Continuous Φ := by
    apply continuous_pi; intro i
    exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  set C : Set (I → ℝ) := Φ '' (stdSimplex ℝ J) with hC
  set D : Set (I → ℝ) := {z | ∀ i, z i ≤ v} with hD
  have hCconvex : Convex ℝ C := (convex_stdSimplex ℝ J).is_linear_image hΦlin
  have hCcompact : IsCompact C := (isCompact_stdSimplex J).image hΦcont
  have hDconvex : Convex ℝ D := by
    intro z hz z' hz' a b ha hb hab i
    have he : (a • z + b • z') i = a * z i + b * z' i := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Set.mem_setOf_eq] at hz hz'
    show (a • z + b • z') i ≤ v
    rw [he]
    calc a * z i + b * z' i ≤ a * v + b * v := by gcongr; exacts [hz i, hz' i]
      _ = (a + b) * v := by ring
      _ = v := by rw [hab, one_mul]
  have hDclosed : IsClosed D := by
    rw [hD, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
  have hdisj : Disjoint D C := by
    rw [Set.disjoint_left]
    rintro z hzD ⟨y, hy, rfl⟩
    obtain ⟨i, hi⟩ := hcon y hy
    rw [Set.mem_setOf_eq] at hzD
    exact absurd (hzD i) (not_le.2 hi)
  obtain ⟨f, u, w, hfD, huw, hfC⟩ :=
    geometric_hahn_banach_closed_compact hDconvex hDclosed hCconvex hCcompact hdisj

  have hf_rep : ∀ z : I → ℝ, f z = ∑ i, z i * f (Pi.single i 1) := by
    intro z
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Pi.single i (z i) : I → ℝ) = z i • (Pi.single i 1 : I → ℝ) := by
      funext i'; by_cases h : i' = i
      · subst h; simp [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
      · simp [Pi.single_eq_of_ne h, Pi.smul_apply, smul_eq_mul]
    rw [hs, map_smul, smul_eq_mul]

  have hconstD : (fun _ : I => v) ∈ D := fun i => le_refl v
  have hfconst : f (fun _ : I => v) < u := hfD _ hconstD

  have hp_nonneg : ∀ i, 0 ≤ f (Pi.single i 1) := by
    intro i
    by_contra hneg
    push_neg at hneg
    set t : ℝ := (u - f (fun _ : I => v)) / (- f (Pi.single i 1)) with ht
    have hnegpos : 0 < - f (Pi.single i 1) := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hnegpos.le
    have hdt : ((fun _ : I => v) - t • (Pi.single i 1 : I → ℝ)) ∈ D := by
      intro i'
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne i' i with h | h
      · subst h; rw [Pi.single_eq_same, mul_one]; linarith
      · rw [Pi.single_eq_of_ne h, mul_zero]; linarith
    have hflt : f ((fun _ : I => v) - t • (Pi.single i 1 : I → ℝ)) < u := hfD _ hdt
    have hfdt : f ((fun _ : I => v) - t • (Pi.single i 1 : I → ℝ))
        = f (fun _ : I => v) - t * f (Pi.single i 1) := by
      rw [map_sub, map_smul, smul_eq_mul]
    have hteq : t * (- f (Pi.single i 1)) = u - f (fun _ : I => v) := by
      rw [ht]; exact div_mul_cancel₀ _ hnegpos.ne'
    have hu : f (fun _ : I => v) - t * f (Pi.single i 1) = u := by
      have h2 : t * f (Pi.single i 1) = -(t * (- f (Pi.single i 1))) := by ring
      rw [h2, hteq]; ring
    rw [hfdt, hu] at hflt
    exact lt_irrefl u hflt

  set P : ℝ := ∑ i, f (Pi.single i 1) with hP
  have hPpos : 0 < P := by
    rcases lt_or_eq_of_le (Finset.sum_nonneg fun i _ => hp_nonneg i) with h | h
    · exact h
    · exfalso

      have hpzero : ∀ i, f (Pi.single i 1) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp_nonneg i).mp h.symm i (Finset.mem_univ i)
      have hf0 : ∀ z : I → ℝ, f z = 0 := fun z => by
        rw [hf_rep z]; exact Finset.sum_eq_zero fun i _ => by rw [hpzero i, mul_zero]
      have hcC : Φ (Pi.single (Classical.arbitrary J) 1) ∈ C :=
        ⟨_, single_mem_stdSimplex ℝ _, rfl⟩
      have hwc := hfC _ hcC
      rw [hf0] at hwc
      rw [hf0] at hfconst
      linarith

  set x' : I → ℝ := fun i => f (Pi.single i 1) / P with hx'
  have hx'simplex : x' ∈ stdSimplex ℝ I := by
    refine ⟨fun i => div_nonneg (hp_nonneg i) hPpos.le, ?_⟩
    show (∑ i, f (Pi.single i 1) / P) = 1
    rw [← Finset.sum_div, ← hP, div_self (ne_of_gt hPpos)]

  have hkey : ∀ j, v < ∑ i, x' i * A i j := by
    intro j
    have hcC : Φ (Pi.single j 1) ∈ C := ⟨_, single_mem_stdSimplex ℝ j, rfl⟩
    have hw : w < f (Φ (Pi.single j 1)) := hfC _ hcC
    have hΦsingle : ∀ i, Φ (Pi.single j 1) i = A i j := fun i => by
      simp only [hΦ]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
          (fun j' _ hj' => by rw [Pi.single_eq_of_ne hj', mul_zero]),
        Pi.single_eq_same, mul_one]
    have hfΦ : f (Φ (Pi.single j 1)) = ∑ i, f (Pi.single i 1) * A i j := by
      rw [hf_rep]; exact Finset.sum_congr rfl fun i _ => by rw [hΦsingle i]; ring
    have hfconstP : f (fun _ : I => v) = v * P := by
      have hc : f (fun _ : I => v) = ∑ i, v * f (Pi.single i 1) := by
        rw [hf_rep]
      rw [hc, ← Finset.mul_sum, ← hP]
    rw [hfΦ] at hw
    have hvP : v * P < ∑ i, f (Pi.single i 1) * A i j := by rw [← hfconstP]; linarith
    rw [show (∑ i, x' i * A i j) = (∑ i, f (Pi.single i 1) * A i j) / P from by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [hx']; ring]
    rw [lt_div_iff₀ hPpos]; linarith

  have hgRow : v < gRow A x' := by rw [gRow, Finset.lt_inf'_iff]; exact fun j _ => hkey j
  exact absurd (hmax x' hx'simplex) (not_le.2 hgRow)

theorem minimax_saddle (A : I → J → ℝ) [Nonempty I] [Nonempty J] :
    ∃ v : ℝ, ∃ xs ∈ stdSimplex ℝ I, ∃ ys ∈ stdSimplex ℝ J,
      payoff A xs ys = v ∧
      (∀ y ∈ stdSimplex ℝ J, payoff A xs ys ≤ payoff A xs y) ∧
      (∀ x ∈ stdSimplex ℝ I, payoff A x ys ≤ payoff A xs ys) := by
  obtain ⟨v, xs, hxs, ys, hys, hcol, hrow⟩ := minimax_value_exists A
  exact ⟨v, xs, hxs, ys, hys, saddle_of_pure_guarantees hxs hys hcol hrow⟩

theorem minimax_value_exists_of_saddle (A : I → J → ℝ) {i₀ : I} {j₀ : J}
    (hcol : ∀ i, A i j₀ ≤ A i₀ j₀) (hrow : ∀ j, A i₀ j₀ ≤ A i₀ j) :
    ∃ v : ℝ, ∃ xs ∈ stdSimplex ℝ I, ∃ ys ∈ stdSimplex ℝ J,
      (∀ j, v ≤ ∑ i, xs i * A i j) ∧ (∀ i, (∑ j, A i j * ys j) ≤ v) := by
  classical
  refine ⟨A i₀ j₀, Pi.single i₀ 1, single_mem_stdSimplex ℝ i₀,
          Pi.single j₀ 1, single_mem_stdSimplex ℝ j₀, ?_, ?_⟩
  · intro j
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
          (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul]),
        Pi.single_eq_same, one_mul]
    exact hrow j
  · intro i
    rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀)
          (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]),
        Pi.single_eq_same, mul_one]
    exact hcol i

theorem minimax_value_exists_2x2_mixed (A : Fin 2 → Fin 2 → ℝ)
    (hs : 0 < A 0 0 + A 1 1 - A 0 1 - A 1 0)
    (h1 : A 1 0 ≤ A 1 1) (h2 : A 0 1 ≤ A 0 0)
    (h3 : A 0 1 ≤ A 1 1) (h4 : A 1 0 ≤ A 0 0) :
    ∃ v : ℝ, ∃ xs ∈ stdSimplex ℝ (Fin 2), ∃ ys ∈ stdSimplex ℝ (Fin 2),
      (∀ j, v ≤ ∑ i, xs i * A i j) ∧ (∀ i, (∑ j, A i j * ys j) ≤ v) := by
  have hs0 : A 0 0 + A 1 1 - A 0 1 - A 1 0 ≠ 0 := ne_of_gt hs
  refine ⟨(A 0 0 * A 1 1 - A 0 1 * A 1 0) / (A 0 0 + A 1 1 - A 0 1 - A 1 0),
          ![(A 1 1 - A 1 0) / (A 0 0 + A 1 1 - A 0 1 - A 1 0),
            (A 0 0 - A 0 1) / (A 0 0 + A 1 1 - A 0 1 - A 1 0)], ?_,
          ![(A 1 1 - A 0 1) / (A 0 0 + A 1 1 - A 0 1 - A 1 0),
            (A 0 0 - A 1 0) / (A 0 0 + A 1 1 - A 0 1 - A 1 0)], ?_, ?_, ?_⟩
  ·
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        exact div_nonneg (by linarith) hs.le
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp
      ring
  ·
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        exact div_nonneg (by linarith) hs.le
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      field_simp
      ring
  ·
    intro j
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    apply le_of_eq
    fin_cases j <;> (field_simp; ring)
  ·
    intro i
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    apply le_of_eq
    fin_cases i <;> (field_simp; ring)

end Minimax
