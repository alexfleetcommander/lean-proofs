import Mathlib

namespace PoA

variable {N : Type*} [Fintype N] [DecidableEq N]
variable {S : N → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

abbrev Profile (S : N → Type*) := ∀ i, S i

abbrev CostGame (N : Type*) (S : N → Type*) := N → Profile S → ℝ

abbrev deviate (s : Profile S) (i : N) (t : S i) : Profile S := Function.update s i t

def IsNash (C : CostGame N S) (s : Profile S) : Prop :=
  ∀ (i : N) (t : S i), C i s ≤ C i (deviate s i t)

def IsPotential (C : CostGame N S) (Φ : Profile S → ℝ) : Prop :=
  ∀ (i : N) (s : Profile S) (t : S i),
    C i (deviate s i t) - C i s = Φ (deviate s i t) - Φ s

omit [Fintype N] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in

theorem nash_of_potential_min (C : CostGame N S) (Φ : Profile S → ℝ)
    (hΦ : IsPotential C Φ) (s : Profile S) (hmin : ∀ s', Φ s ≤ Φ s') :
    IsNash C s := by
  intro i t

  have hpot : C i (deviate s i t) - C i s = Φ (deviate s i t) - Φ s := hΦ i s t

  have hpos : 0 ≤ Φ (deviate s i t) - Φ s := sub_nonneg.mpr (hmin _)
  have : 0 ≤ C i (deviate s i t) - C i s := by rw [hpot]; exact hpos
  linarith

theorem exists_nash_of_potential (C : CostGame N S) (Φ : Profile S → ℝ)
    (hΦ : IsPotential C Φ) : ∃ s : Profile S, IsNash C s := by
  obtain ⟨s, hs⟩ := Finite.exists_min Φ
  exact ⟨s, nash_of_potential_min C Φ hΦ s hs⟩

def IsPotentialGame (C : CostGame N S) : Prop := ∃ Φ : Profile S → ℝ, IsPotential C Φ

theorem PotentialGame.exists_nash (C : CostGame N S) (h : IsPotentialGame C) :
    ∃ s : Profile S, IsNash C s := by
  obtain ⟨Φ, hΦ⟩ := h
  exact exists_nash_of_potential C Φ hΦ

def SocialCost (C : CostGame N S) (s : Profile S) : ℝ := ∑ i, C i s

def Smooth (C : CostGame N S) (lam mu : ℝ) : Prop :=
  ∀ s s' : Profile S,
    ∑ i, C i (deviate s i (s' i)) ≤ lam * SocialCost C s' + mu * SocialCost C s

omit [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in

theorem smooth_nash_le (C : CostGame N S) (lam mu : ℝ)
    (hsm : Smooth C lam mu) (hmu : mu < 1)
    {s : Profile S} (hs : IsNash C s) (s' : Profile S) :
    SocialCost C s ≤ lam / (1 - mu) * SocialCost C s' := by

  have hnash : SocialCost C s ≤ ∑ i, C i (deviate s i (s' i)) :=
    Finset.sum_le_sum (fun i _ => hs i (s' i))

  have hcombine : SocialCost C s ≤ lam * SocialCost C s' + mu * SocialCost C s :=
    le_trans hnash (hsm s s')

  have h1mu : (0 : ℝ) < 1 - mu := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1mu]
  nlinarith [hcombine]

noncomputable def OPT (C : CostGame N S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (SocialCost C)

theorem OPT_le (C : CostGame N S) (s : Profile S) : OPT C ≤ SocialCost C s :=
  Finset.inf'_le (SocialCost C) (Finset.mem_univ s)

theorem exists_opt (C : CostGame N S) : ∃ s : Profile S, SocialCost C s = OPT C := by
  obtain ⟨o, ho⟩ := Finite.exists_min (SocialCost C)
  exact ⟨o, le_antisymm
    (Finset.le_inf' Finset.univ_nonempty (SocialCost C) (fun b _ => ho b)) (OPT_le C o)⟩

theorem smooth_nash_le_opt (C : CostGame N S) (lam mu : ℝ)
    (hsm : Smooth C lam mu) (hmu : mu < 1)
    {s : Profile S} (hs : IsNash C s) :
    SocialCost C s ≤ lam / (1 - mu) * OPT C := by
  obtain ⟨o, ho⟩ := exists_opt C
  have h := smooth_nash_le C lam mu hsm hmu hs o
  rwa [ho] at h

theorem smooth_potential_game_nash_le_opt (C : CostGame N S) (lam mu : ℝ)
    (hsm : Smooth C lam mu) (hmu : mu < 1) (hpot : IsPotentialGame C) :
    ∃ s : Profile S, IsNash C s ∧ SocialCost C s ≤ lam / (1 - mu) * OPT C := by
  obtain ⟨s, hs⟩ := PotentialGame.exists_nash C hpot
  exact ⟨s, hs, smooth_nash_le_opt C lam mu hsm hmu hs⟩

section PriceOfAnarchyRatio
open scoped Classical

noncomputable def NashSet (C : CostGame N S) : Finset (Profile S) :=
  Finset.univ.filter (IsNash C)

set_option linter.dupNamespace false in

noncomputable def PoA (C : CostGame N S) (hne : (NashSet C).Nonempty) : ℝ :=
  (NashSet C).sup' hne (SocialCost C) / OPT C

theorem smooth_poa_le (C : CostGame N S) (lam mu : ℝ)
    (hsm : Smooth C lam mu) (hmu : mu < 1) (hopt : 0 < OPT C)
    (hne : (NashSet C).Nonempty) :
    PoA C hne ≤ lam / (1 - mu) := by
  unfold PoA
  rw [div_le_iff₀ hopt]
  refine Finset.sup'_le hne (SocialCost C) (fun s hs => ?_)
  have hsn : IsNash C s := (Finset.mem_filter.mp hs).2
  exact smooth_nash_le_opt C lam mu hsm hmu hsn

end PriceOfAnarchyRatio

section Congestion

variable {E : Type*} [Fintype E] [DecidableEq E]

def Strat (N E : Type*) : N → Type _ := fun _ => Finset E

instance instFintypeStrat (i : N) : Fintype (Strat N E i) :=
  inferInstanceAs (Fintype (Finset E))
instance instNonemptyStrat (i : N) : Nonempty (Strat N E i) :=
  inferInstanceAs (Nonempty (Finset E))

theorem affine_scalar (x y : ℕ) :
    (y : ℝ) * ((x : ℝ) + 1) ≤ 5 / 3 * (y : ℝ) ^ 2 + 1 / 3 * (x : ℝ) ^ 2 := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
  rcases Nat.lt_or_ge y 2 with hy2 | hy2
  · interval_cases y
    · push_cast; nlinarith [sq_nonneg (x : ℝ)]
    · rcases Nat.lt_or_ge x 2 with hx2 | hx2
      · interval_cases x <;> norm_num
      · have hx2' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
        push_cast
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (x:ℝ) - 1) (by linarith : (0:ℝ) ≤ (x:ℝ) - 2)]
  · have hy2' : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
    nlinarith [sq_nonneg (2 * (x : ℝ) - 3 * (y : ℝ)),
               mul_nonneg hy (by linarith : (0:ℝ) ≤ (y:ℝ) - 2), hy]

def loadN (s : ∀ _ : N, Finset E) (e : E) : ℕ :=
  (Finset.univ.filter (fun i => e ∈ s i)).card

def lat (a b : E → ℝ) (e : E) (x : ℝ) : ℝ := a e * x + b e

def cost (a b : E → ℝ) : CostGame N (Strat N E) :=
  fun i s => ∑ e ∈ s i, lat a b e (loadN s e : ℝ)

omit [Fintype E] [DecidableEq E] in

theorem lat_mono (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (e : E) {x y : ℝ} (h : x ≤ y) :
    lat a b e x ≤ lat a b e y := by
  unfold lat; nlinarith [ha e]

omit [Fintype E] in

theorem loadN_update_le (s : ∀ _ : N, Finset E) (i : N) (t : Finset E) (e : E) :
    loadN (Function.update s i t) e ≤ loadN s e + 1 := by
  unfold loadN
  have hsub : Finset.univ.filter (fun j => e ∈ Function.update s i t j)
      ⊆ insert i (Finset.univ.filter (fun j => e ∈ s j)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases eq_or_ne j i with rfl | hji
    · exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hji] at hj
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩)
  calc (Finset.univ.filter (fun j => e ∈ Function.update s i t j)).card
      ≤ (insert i (Finset.univ.filter (fun j => e ∈ s j))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun j => e ∈ s j)).card + 1 := Finset.card_insert_le _ _

omit [DecidableEq N] in

theorem sum_over_used (s : ∀ _ : N, Finset E) (h : E → ℝ) :
    ∑ i, ∑ e ∈ s i, h e = ∑ e, (loadN s e : ℝ) * h e := by
  have step1 : ∀ i, ∑ e ∈ s i, h e = ∑ e, if e ∈ s i then h e else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext e; simp
  simp_rw [step1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hfac : ∀ i, (if e ∈ s i then h e else 0) = (if e ∈ s i then (1:ℝ) else 0) * h e :=
    fun i => by split <;> simp
  simp_rw [hfac, ← Finset.sum_mul]
  congr 1
  simp [loadN, Finset.sum_boole]

omit [DecidableEq N] in

theorem socialCost_cong (a b : E → ℝ) (s : ∀ _ : N, Finset E) :
    SocialCost (cost a b) s = ∑ e, (loadN s e : ℝ) * lat a b e (loadN s e : ℝ) := by
  simp only [SocialCost, cost]
  exact sum_over_used s _

def rosInner (a b : E → ℝ) (e : E) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, lat a b e ((k + 1 : ℕ) : ℝ)

def rosenthal (a b : E → ℝ) (s : ∀ _ : N, Finset E) : ℝ :=
  ∑ e, rosInner a b e (loadN s e)

omit [Fintype E] [DecidableEq E] in

theorem rosInner_succ (a b : E → ℝ) (e : E) (n : ℕ) :
    rosInner a b e (n + 1) = rosInner a b e n + lat a b e ((n + 1 : ℕ) : ℝ) := by
  unfold rosInner; rw [Finset.sum_range_succ]

omit [Fintype E] in

theorem loadN_update_real (s : ∀ _ : N, Finset E) (i : N) (t : Finset E) (e : E) :
    (loadN (Function.update s i t) e : ℝ) - (loadN s e : ℝ)
      = (if e ∈ t then (1:ℝ) else 0) - (if e ∈ s i then (1:ℝ) else 0) := by
  have hcast : ∀ (σ : ∀ _ : N, Finset E),
      (loadN σ e : ℝ) = ∑ j, (if e ∈ σ j then (1:ℝ) else 0) := by
    intro σ
    unfold loadN
    rw [Finset.sum_boole]
  rw [hcast, hcast, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj; rw [Function.update_of_ne hj]; ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [Fintype E] in

theorem rosInner_diff_eq (a b : E → ℝ) (s : ∀ _ : N, Finset E) (i : N) (t : Finset E) (e : E) :
    rosInner a b e (loadN (Function.update s i t) e) - rosInner a b e (loadN s e)
      = (if e ∈ t then lat a b e (loadN (Function.update s i t) e : ℝ) else 0)
        - (if e ∈ s i then lat a b e (loadN s e : ℝ) else 0) := by
  have hreal : (loadN (Function.update s i t) e : ℝ) - (loadN s e : ℝ)
      = (if e ∈ t then (1:ℝ) else 0) - (if e ∈ s i then (1:ℝ) else 0) :=
    loadN_update_real s i t e
  by_cases hA : e ∈ s i <;> by_cases hB : e ∈ t <;>
    simp only [hA, hB, if_true, if_false] at hreal ⊢
  · have hnn : loadN (Function.update s i t) e = loadN s e := by
      have : (loadN (Function.update s i t) e : ℝ) = (loadN s e : ℝ) := by linarith
      exact_mod_cast this
    rw [hnn]; ring
  · have hnat : loadN s e = loadN (Function.update s i t) e + 1 := by
      have : (loadN s e : ℝ) = ((loadN (Function.update s i t) e + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [hnat, rosInner_succ]; ring
  · have hnat : loadN (Function.update s i t) e = loadN s e + 1 := by
      have : (loadN (Function.update s i t) e : ℝ) = ((loadN s e + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    rw [hnat, rosInner_succ]; ring
  · have hnn : loadN (Function.update s i t) e = loadN s e := by
      have : (loadN (Function.update s i t) e : ℝ) = (loadN s e : ℝ) := by linarith
      exact_mod_cast this
    rw [hnn]; ring

omit [DecidableEq N] in

theorem sum_indicator_mem (u : Finset E) (f : E → ℝ) :
    ∑ e, (if e ∈ u then f e else 0) = ∑ e ∈ u, f e := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem cost_potential_id (a b : E → ℝ) (s : ∀ _ : N, Finset E) (i : N) (t : Finset E) :
    cost a b i (Function.update s i t) - cost a b i s
      = rosenthal a b (Function.update s i t) - rosenthal a b s := by
  have hcost_s' : cost a b i (Function.update s i t)
      = ∑ e, (if e ∈ t then lat a b e (loadN (Function.update s i t) e : ℝ) else 0) := by
    rw [sum_indicator_mem]
    show (∑ e ∈ (Function.update s i t) i, lat a b e (loadN (Function.update s i t) e : ℝ)) = _
    rw [Function.update_self]
  have hcost_s : cost a b i s
      = ∑ e, (if e ∈ s i then lat a b e (loadN s e : ℝ) else 0) := by
    rw [sum_indicator_mem]; rfl
  have hros : rosenthal a b (Function.update s i t) - rosenthal a b s
      = ∑ e, ((if e ∈ t then lat a b e (loadN (Function.update s i t) e : ℝ) else 0)
              - (if e ∈ s i then lat a b e (loadN s e : ℝ) else 0)) := by
    unfold rosenthal
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun e _ => rosInner_diff_eq a b s i t e)
  rw [hcost_s', hcost_s, hros, Finset.sum_sub_distrib]

end Congestion

section RestrictedCongestion

variable {E : Type*} [Fintype E] [DecidableEq E]

def RStrat (A : ∀ _ : N, Finset (Finset E)) : N → Type _ :=
  fun i => {t : Finset E // t ∈ A i}

instance instFintypeRStrat (A : ∀ _ : N, Finset (Finset E)) (i : N) :
    Fintype (RStrat A i) :=
  inferInstanceAs (Fintype {t : Finset E // t ∈ A i})

omit [Fintype N] [DecidableEq N] [Fintype E] [DecidableEq E] in

theorem nonempty_rstrat {A : ∀ _ : N, Finset (Finset E)} (hA : ∀ i, (A i).Nonempty) :
    ∀ i, Nonempty (RStrat A i) :=
  fun i => (hA i).elim (fun t ht => ⟨⟨t, ht⟩⟩)

variable {A : ∀ _ : N, Finset (Finset E)}

def eraseA (s : Profile (RStrat A)) : ∀ _ : N, Finset E := fun i => (s i).val

def rcost (a b : E → ℝ) : CostGame N (RStrat A) :=
  fun i s => cost a b i (eraseA s)

omit [Fintype N] [Fintype E] [DecidableEq E] in

theorem erase_deviate (s : Profile (RStrat A)) (i : N) (t : RStrat A i) :
    eraseA (deviate s i t) = Function.update (eraseA s) i t.val := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · show (Function.update s j t j).val = Function.update (eraseA s) j t.val j
    rw [Function.update_self, Function.update_self]
  · show (Function.update s i t j).val = Function.update (eraseA s) i t.val j
    rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rfl

omit [DecidableEq N] [Fintype E] in

theorem rsocial_eq (a b : E → ℝ) (s : Profile (RStrat A)) :
    SocialCost (rcost a b) s = SocialCost (cost a b) (eraseA s) := rfl

theorem rcost_smooth (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) :
    Smooth (S := RStrat A) (rcost a b) (5 / 3) (1 / 3) := by
  intro s s'

  have hdev : ∀ i, rcost a b i (deviate s i (s' i))
      ≤ ∑ e ∈ eraseA s' i, lat a b e ((loadN (eraseA s) e : ℝ) + 1) := by
    intro i
    have h1 : rcost a b i (deviate s i (s' i))
        = cost a b i (Function.update (eraseA s) i (s' i).val) := by
      show cost a b i (eraseA (deviate s i (s' i)))
          = cost a b i (Function.update (eraseA s) i (s' i).val)
      rw [erase_deviate]
    rw [h1]
    show (∑ e ∈ (Function.update (eraseA s) i (s' i).val) i,
        lat a b e (loadN (Function.update (eraseA s) i (s' i).val) e : ℝ)) ≤ _
    rw [Function.update_self]
    refine Finset.sum_le_sum (fun e _ => ?_)
    refine lat_mono a b ha e ?_
    have hcard : loadN (Function.update (eraseA s) i (s' i).val) e ≤ loadN (eraseA s) e + 1 :=
      loadN_update_le (eraseA s) i (s' i).val e
    calc (loadN (Function.update (eraseA s) i (s' i).val) e : ℝ)
        ≤ ((loadN (eraseA s) e + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (loadN (eraseA s) e : ℝ) + 1 := by push_cast; ring
  have key : ∑ i, rcost a b i (deviate s i (s' i))
      ≤ ∑ e, (loadN (eraseA s') e : ℝ) * lat a b e ((loadN (eraseA s) e : ℝ) + 1) := by
    calc ∑ i, rcost a b i (deviate s i (s' i))
        ≤ ∑ i, ∑ e ∈ eraseA s' i, lat a b e ((loadN (eraseA s) e : ℝ) + 1) :=
          Finset.sum_le_sum (fun i _ => hdev i)
      _ = ∑ e, (loadN (eraseA s') e : ℝ) * lat a b e ((loadN (eraseA s) e : ℝ) + 1) :=
          sum_over_used (eraseA s') _

  have perres : ∑ e, (loadN (eraseA s') e : ℝ) * lat a b e ((loadN (eraseA s) e : ℝ) + 1)
      ≤ ∑ e, ((5/3) * ((loadN (eraseA s') e : ℝ) * lat a b e (loadN (eraseA s') e : ℝ))
            + (1/3) * ((loadN (eraseA s) e : ℝ) * lat a b e (loadN (eraseA s) e : ℝ))) := by
    refine Finset.sum_le_sum (fun e _ => ?_)
    have hsc := affine_scalar (loadN (eraseA s) e) (loadN (eraseA s') e)
    have hX : (0:ℝ) ≤ (loadN (eraseA s) e : ℝ) := Nat.cast_nonneg _
    have hY : (0:ℝ) ≤ (loadN (eraseA s') e : ℝ) := Nat.cast_nonneg _
    unfold lat
    nlinarith [hsc, ha e, hb e, hX, hY,
               mul_nonneg (ha e) (sub_nonneg.mpr hsc),
               mul_nonneg (hb e) hX, mul_nonneg (hb e) hY]

  calc ∑ i, rcost a b i (deviate s i (s' i))
      ≤ ∑ e, (loadN (eraseA s') e : ℝ) * lat a b e ((loadN (eraseA s) e : ℝ) + 1) := key
    _ ≤ ∑ e, ((5/3) * ((loadN (eraseA s') e : ℝ) * lat a b e (loadN (eraseA s') e : ℝ))
            + (1/3) * ((loadN (eraseA s) e : ℝ) * lat a b e (loadN (eraseA s) e : ℝ))) := perres
    _ = (5/3) * (∑ e, (loadN (eraseA s') e : ℝ) * lat a b e (loadN (eraseA s') e : ℝ))
          + (1/3) * (∑ e, (loadN (eraseA s) e : ℝ) * lat a b e (loadN (eraseA s) e : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (5/3) * SocialCost (rcost a b) s' + (1/3) * SocialCost (rcost a b) s := by
        rw [rsocial_eq a b s', rsocial_eq a b s,
            socialCost_cong a b (eraseA s'), socialCost_cong a b (eraseA s)]

theorem rcongestion_poa (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    [∀ i, Nonempty (RStrat A i)]
    {s : Profile (RStrat A)} (hs : IsNash (rcost a b) s) :
    SocialCost (rcost a b) s ≤ 5 / 2 * OPT (S := RStrat A) (rcost a b) := by
  have h := smooth_nash_le_opt (rcost a b) (5/3) (1/3) (rcost_smooth a b ha hb)
    (by norm_num) hs
  have he : (5:ℝ) / 3 / (1 - 1/3) = 5/2 := by norm_num
  rwa [he] at h

def rrosenthal (a b : E → ℝ) (s : Profile (RStrat A)) : ℝ :=
  rosenthal a b (eraseA s)

theorem rcost_isPotential (a b : E → ℝ) :
    IsPotential (S := RStrat A) (rcost a b) (rrosenthal a b) := by
  intro i s t
  show cost a b i (eraseA (deviate s i t)) - cost a b i (eraseA s)
      = rosenthal a b (eraseA (deviate s i t)) - rosenthal a b (eraseA s)
  rw [erase_deviate]
  exact cost_potential_id a b (eraseA s) i t.val

theorem rcost_isPotentialGame (a b : E → ℝ) :
    IsPotentialGame (S := RStrat A) (rcost a b) :=
  ⟨rrosenthal a b, rcost_isPotential a b⟩

theorem rcongestion_exists_nash (a b : E → ℝ) [∀ i, Nonempty (RStrat A i)] :
    ∃ s : Profile (RStrat A), IsNash (rcost a b) s :=
  PotentialGame.exists_nash (rcost a b) (rcost_isPotentialGame a b)

theorem rcongestion_poa_existence (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    [∀ i, Nonempty (RStrat A i)] :
    ∃ s : Profile (RStrat A), IsNash (rcost a b) s
      ∧ SocialCost (rcost a b) s ≤ 5 / 2 * OPT (S := RStrat A) (rcost a b) := by
  obtain ⟨s, hs⟩ := rcongestion_exists_nash (A := A) a b
  exact ⟨s, hs, rcongestion_poa a b ha hb hs⟩

end RestrictedCongestion

section W1Witness
open scoped Classical

def W1A : ∀ _ : Fin 2, Finset (Finset (Fin 1)) := fun _ => {{0}}

def W1a : Fin 1 → ℝ := fun _ => 1

def W1b : Fin 1 → ℝ := fun _ => 0

instance instNonemptyW1 : ∀ i, Nonempty (RStrat W1A i) :=
  nonempty_rstrat (fun _ => ⟨{0}, Finset.mem_singleton_self _⟩)

theorem w1_strat_eq (i : Fin 2) (t : RStrat W1A i) : t.val = {0} :=
  Finset.mem_singleton.mp t.property

theorem w1_erase (s : Profile (RStrat W1A)) :
    eraseA s = fun _ => ({0} : Finset (Fin 1)) := by
  funext i
  exact w1_strat_eq i (s i)

theorem w1_load : ∀ e : Fin 1,
    loadN (fun _ : Fin 2 => ({0} : Finset (Fin 1))) e = 2 := by decide

theorem w1_cost (i : Fin 2) (s : Profile (RStrat W1A)) :
    rcost W1a W1b i s = 2 := by
  show cost W1a W1b i (eraseA s) = 2
  rw [w1_erase s]
  show (∑ e ∈ ({0} : Finset (Fin 1)),
      lat W1a W1b e (loadN (fun _ : Fin 2 => ({0} : Finset (Fin 1))) e : ℝ)) = 2
  rw [Finset.sum_singleton, w1_load 0]
  show W1a 0 * ((2 : ℕ) : ℝ) + W1b 0 = 2
  norm_num [W1a, W1b]

theorem w1_social (s : Profile (RStrat W1A)) :
    SocialCost (rcost W1a W1b) s = 4 := by
  show (∑ i : Fin 2, rcost W1a W1b i s) = 4
  rw [Fin.sum_univ_two, w1_cost, w1_cost]
  norm_num

theorem w1_opt : OPT (S := RStrat W1A) (rcost W1a W1b) = 4 := by
  obtain ⟨o, ho⟩ := exists_opt (S := RStrat W1A) (rcost W1a W1b)
  rw [← ho]
  exact w1_social o

theorem w1_opt_pos : 0 < OPT (S := RStrat W1A) (rcost W1a W1b) := by
  rw [w1_opt]
  norm_num

theorem w1_nash (s : Profile (RStrat W1A)) : IsNash (rcost W1a W1b) s := by
  intro i t
  rw [w1_cost i s, w1_cost i (deviate s i t)]

theorem w1_ha : ∀ e, 0 ≤ W1a e := fun _ => zero_le_one
theorem w1_hb : ∀ e, 0 ≤ W1b e := fun _ => le_refl 0

theorem w1_nash_nonempty :
    (NashSet (S := RStrat W1A) (rcost W1a W1b)).Nonempty := by
  obtain ⟨s⟩ : Nonempty (Profile (RStrat W1A)) := inferInstance
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, w1_nash s⟩⟩

theorem w1_poa_le :
    PoA (S := RStrat W1A) (rcost W1a W1b) w1_nash_nonempty ≤ 5 / 2 := by
  have h := smooth_poa_le (S := RStrat W1A) (rcost W1a W1b) (5/3) (1/3)
    (rcost_smooth W1a W1b w1_ha w1_hb) (by norm_num) w1_opt_pos w1_nash_nonempty
  have he : (5:ℝ) / 3 / (1 - 1/3) = 5/2 := by norm_num
  rwa [he] at h

end W1Witness

section W2Witness

def W2A : ∀ _ : Fin 2, Finset (Finset (Fin 2)) := fun _ => {{0}, {1}}

def W2a : Fin 2 → ℝ := fun _ => 1

def W2b : Fin 2 → ℝ := fun _ => 0

instance instNonemptyW2 : ∀ i, Nonempty (RStrat W2A i) :=
  nonempty_rstrat (fun _ => ⟨{0}, Finset.mem_insert_self _ _⟩)

def w2_split : Profile (RStrat W2A) := fun i => ⟨{i}, by fin_cases i <;> decide⟩

def w2_both : Profile (RStrat W2A) := fun _ => ⟨{0}, Finset.mem_insert_self _ _⟩

def w2_dev0 : RStrat W2A 0 := ⟨{1}, by decide⟩

theorem w2_cost_raw (i : Fin 2) (σ : ∀ _ : Fin 2, Finset (Fin 2)) :
    cost W2a W2b i σ = ((∑ e ∈ σ i, loadN σ e : ℕ) : ℝ) := by
  show (∑ e ∈ σ i, lat W2a W2b e (loadN σ e : ℝ)) = _
  push_cast
  refine Finset.sum_congr rfl (fun e _ => ?_)
  show W2a e * (loadN σ e : ℝ) + W2b e = (loadN σ e : ℝ)
  norm_num [W2a, W2b]

theorem w2_dev_le : ∀ (i : Fin 2) (v : Finset (Fin 2)),
    v ∈ ({{0}, {1}} : Finset (Finset (Fin 2))) →
    (∑ e ∈ ({i} : Finset (Fin 2)), loadN (fun j : Fin 2 => ({j} : Finset (Fin 2))) e)
      ≤ ∑ e ∈ v, loadN (Function.update (fun j : Fin 2 => ({j} : Finset (Fin 2))) i v) e := by
  decide

theorem w2_split_nash : IsNash (rcost W2a W2b) w2_split := by
  intro i t
  show cost W2a W2b i (eraseA w2_split) ≤ cost W2a W2b i (eraseA (deviate w2_split i t))
  rw [erase_deviate, w2_cost_raw, w2_cost_raw,
      show eraseA w2_split = (fun j : Fin 2 => ({j} : Finset (Fin 2))) from rfl,
      Function.update_self]
  exact Nat.cast_le.mpr (w2_dev_le i t.val t.property)

theorem w2_both_not_nash : ¬ IsNash (rcost W2a W2b) w2_both := by
  intro h
  have hd := h 0 w2_dev0
  have hL : rcost W2a W2b 0 w2_both = ((2 : ℕ) : ℝ) := by
    show cost W2a W2b 0 (eraseA w2_both) = _
    rw [w2_cost_raw, show eraseA w2_both = (fun _ : Fin 2 => ({0} : Finset (Fin 2))) from rfl]
    norm_cast
  have hR : rcost W2a W2b 0 (deviate w2_both 0 w2_dev0) = ((1 : ℕ) : ℝ) := by
    show cost W2a W2b 0 (eraseA (deviate w2_both 0 w2_dev0)) = _
    rw [erase_deviate, w2_cost_raw,
        show eraseA w2_both = (fun _ : Fin 2 => ({0} : Finset (Fin 2))) from rfl]
    norm_cast
  rw [hL, hR] at hd
  norm_num at hd

theorem w2_social (s : Profile (RStrat W2A)) :
    SocialCost (rcost W2a W2b) s
      = ((∑ i, ∑ e ∈ eraseA s i, loadN (eraseA s) e : ℕ) : ℝ) := by
  show (∑ i, cost W2a W2b i (eraseA s)) = _
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by rw [w2_cost_raw]; push_cast; rfl)

theorem w2_social_lb : ∀ σ : ∀ _ : Fin 2, Finset (Fin 2),
    σ 0 ∈ W2A 0 → σ 1 ∈ W2A 1 → 2 ≤ ∑ i, ∑ e ∈ σ i, loadN σ e := by
  decide

theorem w2_opt : OPT (S := RStrat W2A) (rcost W2a W2b) = 2 := by
  refine le_antisymm ?_ ?_
  · have hub := OPT_le (S := RStrat W2A) (rcost W2a W2b) w2_split
    have hsplit : SocialCost (rcost W2a W2b) w2_split = 2 := by
      rw [w2_social, show eraseA w2_split = (fun j : Fin 2 => ({j} : Finset (Fin 2))) from rfl]
      norm_cast
    rwa [hsplit] at hub
  · obtain ⟨o, ho⟩ := exists_opt (S := RStrat W2A) (rcost W2a W2b)
    rw [← ho, w2_social]
    exact_mod_cast w2_social_lb (eraseA o) (o 0).property (o 1).property

theorem w2_opt_pos : 0 < OPT (S := RStrat W2A) (rcost W2a W2b) := by
  rw [w2_opt]
  norm_num

end W2Witness

end PoA
