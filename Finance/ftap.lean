import Mathlib

open scoped BigOperators

namespace FTAP

variable {Ω : Type*} [Fintype Ω]

def IsArbitrage (g : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ g ω) ∧ (∃ ω, 0 < g ω)

def NoArbitrage (K : Submodule ℝ (Ω → ℝ)) : Prop :=
  ∀ g ∈ K, ¬ IsArbitrage g

structure IsEMM (q : Ω → ℝ) (K : Submodule ℝ (Ω → ℝ)) : Prop where
  pos        : ∀ ω, 0 < q ω
  total      : ∑ ω, q ω = 1
  martingale : ∀ g ∈ K, ∑ ω, q ω * g ω = 0

theorem noArbitrage_of_isEMM {q : Ω → ℝ} {K : Submodule ℝ (Ω → ℝ)}
    (hq : IsEMM q K) : NoArbitrage K := by
  intro g hgK harb
  obtain ⟨hge, ω0, hg0⟩ := harb
  have hpos : 0 < ∑ ω, q ω * g ω := by
    apply Finset.sum_pos'
    · intro ω _; exact mul_nonneg (hq.pos ω).le (hge ω)
    · exact ⟨ω0, Finset.mem_univ ω0, mul_pos (hq.pos ω0) hg0⟩
  rw [hq.martingale g hgK] at hpos
  exact lt_irrefl 0 hpos

theorem not_isArbitrage_of_isEMM {q : Ω → ℝ} {K : Submodule ℝ (Ω → ℝ)}
    (hq : IsEMM q K) {g : Ω → ℝ} (hgK : g ∈ K) : ¬ IsArbitrage g :=
  noArbitrage_of_isEMM hq g hgK

variable {d : ℕ}

noncomputable def assetNet (S0 : Fin d → ℝ) (S1 : Fin d → Ω → ℝ) (R : ℝ) (i : Fin d) : Ω → ℝ :=
  fun ω => S1 i ω / R - S0 i

noncomputable def portfolioNet (S0 : Fin d → ℝ) (S1 : Fin d → Ω → ℝ) (R : ℝ) (θ : Fin d → ℝ) : Ω → ℝ :=
  ∑ i, θ i • assetNet S0 S1 R i

noncomputable def attainable (S0 : Fin d → ℝ) (S1 : Fin d → Ω → ℝ) (R : ℝ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range (assetNet S0 S1 R))

omit [Fintype Ω] in

theorem assetNet_mem_attainable (S0 : Fin d → ℝ) (S1 : Fin d → Ω → ℝ) (R : ℝ) (i : Fin d) :
    assetNet S0 S1 R i ∈ attainable S0 S1 R :=
  Submodule.subset_span ⟨i, rfl⟩

omit [Fintype Ω] in

theorem portfolioNet_mem_attainable (S0 : Fin d → ℝ) (S1 : Fin d → Ω → ℝ) (R : ℝ)
    (θ : Fin d → ℝ) : portfolioNet S0 S1 R θ ∈ attainable S0 S1 R :=
  Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (assetNet_mem_attainable S0 S1 R i))

theorem disjoint_stdSimplex_of_noArbitrage {K : Submodule ℝ (Ω → ℝ)}
    (hNA : NoArbitrage K) : Disjoint (stdSimplex ℝ Ω) (K : Set (Ω → ℝ)) := by
  rw [Set.disjoint_left]
  rintro g ⟨hge, hsum⟩ hgK
  refine hNA g hgK ⟨hge, ?_⟩
  by_contra h
  push_neg at h
  have hzero : ∀ ω, g ω = 0 := fun ω => le_antisymm (h ω) (hge ω)
  have hs0 : (∑ ω, g ω) = 0 := by simp [hzero]
  rw [hsum] at hs0
  exact one_ne_zero hs0

theorem exists_separating_of_noArbitrage [Nonempty Ω] {K : Submodule ℝ (Ω → ℝ)}
    (hNA : NoArbitrage K) :
    ∃ (f : (Ω → ℝ) →L[ℝ] ℝ) (u v : ℝ),
      (∀ g ∈ stdSimplex ℝ Ω, f g < u) ∧ u < v ∧ (∀ g ∈ (K : Set (Ω → ℝ)), v < f g) :=
  geometric_hahn_banach_compact_closed (convex_stdSimplex ℝ Ω) (isCompact_stdSimplex Ω)
    K.convex K.closed_of_finiteDimensional (disjoint_stdSimplex_of_noArbitrage hNA)

omit [Fintype Ω] in

theorem eqZero_on_of_lt {f : (Ω → ℝ) →L[ℝ] ℝ} {v : ℝ} {K : Submodule ℝ (Ω → ℝ)}
    (hsep : ∀ g ∈ (K : Set (Ω → ℝ)), v < f g) {b : Ω → ℝ} (hb : b ∈ K) : f b = 0 := by
  by_contra hne
  have h1 : v < f (((v - 1) / f b) • b) := hsep _ (K.smul_mem _ hb)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
  linarith

theorem isEMM_of_noArbitrage [Nonempty Ω] {K : Submodule ℝ (Ω → ℝ)}
    (hNA : NoArbitrage K) : ∃ q : Ω → ℝ, IsEMM q K := by
  classical
  obtain ⟨f, u, v, hsimplex, huv, hKsep⟩ := exists_separating_of_noArbitrage hNA
  have hf0 : ∀ g ∈ K, f g = 0 := fun g hg => eqZero_on_of_lt hKsep hg
  have hv0 : v < 0 := by have h := hKsep 0 K.zero_mem; rwa [map_zero] at h
  have hu0 : u < 0 := lt_trans huv hv0

  have hbasis : ∀ ω, (Pi.single ω (1 : ℝ)) ∈ stdSimplex ℝ Ω := by
    intro ω
    refine ⟨fun ω' => ?_, ?_⟩
    · by_cases h : ω' = ω <;> simp [Pi.single_apply, h]
    · simp [Pi.single_apply, Finset.sum_ite_eq']

  have hfneg : ∀ ω, f (Pi.single ω 1) < 0 := fun ω => lt_trans (hsimplex _ (hbasis ω)) hu0

  have hf_rep : ∀ g : Ω → ℝ, f g = ∑ ω, g ω * f (Pi.single ω 1) := by
    intro g
    conv_lhs => rw [← Finset.univ_sum_single g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hs : (Pi.single ω (g ω) : Ω → ℝ) = g ω • (Pi.single ω 1 : Ω → ℝ) := by
      funext ω'
      by_cases h : ω' = ω
      · subst h; simp [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
      · simp [Pi.single_eq_of_ne h, Pi.smul_apply, smul_eq_mul]
    rw [hs, map_smul, smul_eq_mul]

  set Z : ℝ := ∑ ω, - f (Pi.single ω 1) with hZdef
  have hZpos : 0 < Z := by
    rw [hZdef]
    refine Finset.sum_pos (fun ω _ => ?_) ⟨Classical.arbitrary Ω, Finset.mem_univ _⟩
    linarith [hfneg ω]
  refine ⟨fun ω => (- f (Pi.single ω 1)) / Z,
          fun ω => div_pos (by linarith [hfneg ω]) hZpos, ?_, ?_⟩
  ·
    rw [← Finset.sum_div, ← hZdef, div_self (ne_of_gt hZpos)]
  ·
    intro g hg
    have hsum_fg : ∑ ω, f (Pi.single ω 1) * g ω = 0 := by
      have e : ∑ ω, f (Pi.single ω 1) * g ω = ∑ ω, g ω * f (Pi.single ω 1) :=
        Finset.sum_congr rfl fun ω _ => by ring
      rw [e, ← hf_rep g, hf0 g hg]
    have key : ∑ ω, (- f (Pi.single ω 1)) * g ω = 0 := by
      have e : ∑ ω, (- f (Pi.single ω 1)) * g ω = (-1) * ∑ ω, f (Pi.single ω 1) * g ω := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
      rw [e, hsum_fg, mul_zero]
    have hdiv : ∑ ω, (- f (Pi.single ω 1)) / Z * g ω
              = (∑ ω, (- f (Pi.single ω 1)) * g ω) / Z := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hdiv, key, zero_div]

theorem ftap_finite [Nonempty Ω] (K : Submodule ℝ (Ω → ℝ)) :
    NoArbitrage K ↔ ∃ q : Ω → ℝ, IsEMM q K :=
  ⟨fun hNA => isEMM_of_noArbitrage hNA,
   fun ⟨_, hq⟩ => noArbitrage_of_isEMM hq⟩

def Equivalent (q P : Ω → ℝ) : Prop := ∀ ω, (0 < q ω ↔ 0 < P ω)

structure IsEMMwrt (q P : Ω → ℝ) (K : Submodule ℝ (Ω → ℝ)) : Prop where
  equiv      : Equivalent q P
  total      : ∑ ω, q ω = 1
  martingale : ∀ g ∈ K, ∑ ω, q ω * g ω = 0

theorem ftap_finite_wrt [Nonempty Ω] {P : Ω → ℝ} (hP : ∀ ω, 0 < P ω)
    (K : Submodule ℝ (Ω → ℝ)) : NoArbitrage K ↔ ∃ q : Ω → ℝ, IsEMMwrt q P K := by
  constructor
  · intro hNA
    obtain ⟨q, hq⟩ := isEMM_of_noArbitrage hNA
    exact ⟨q, ⟨fun ω => ⟨fun _ => hP ω, fun _ => hq.pos ω⟩, hq.total, hq.martingale⟩⟩
  · rintro ⟨q, hq⟩
    exact noArbitrage_of_isEMM ⟨fun ω => (hq.equiv ω).mpr (hP ω), hq.total, hq.martingale⟩

theorem risk_neutral_pricing {d : ℕ} {S0 : Fin d → ℝ} {S1 : Fin d → Ω → ℝ} {R : ℝ}
    {q : Ω → ℝ} (hq : IsEMM q (attainable S0 S1 R)) (i : Fin d) :
    S0 i = (∑ ω, q ω * S1 i ω) / R := by
  have h0 : ∑ ω, q ω * assetNet S0 S1 R i ω = 0 :=
    hq.martingale _ (assetNet_mem_attainable S0 S1 R i)
  have hterm : ∀ ω, q ω * assetNet S0 S1 R i ω = q ω * S1 i ω / R - q ω * S0 i := by
    intro ω; simp only [assetNet]; ring
  have e : ∑ ω, q ω * assetNet S0 S1 R i ω = (∑ ω, q ω * S1 i ω) / R - S0 i := by
    rw [Finset.sum_congr rfl (fun ω _ => hterm ω), Finset.sum_sub_distrib,
        ← Finset.sum_div, ← Finset.sum_mul, hq.total, one_mul]
  rw [e] at h0
  linarith

variable {T d : ℕ}

def incr (price : Fin (T + 1) → Fin d → Ω → ℝ) (t : Fin T) (i : Fin d) (ω : Ω) : ℝ :=
  price t.succ i ω - price t.castSucc i ω

noncomputable def elemGain (info : Fin (T + 1) → Ω → ℕ) (price : Fin (T + 1) → Fin d → Ω → ℝ)
    (t : Fin T) (i : Fin d) (ℓ : ℕ) : Ω → ℝ :=
  fun ω => (if info t.castSucc ω = ℓ then (1 : ℝ) else 0) * incr price t i ω

noncomputable def gainsK (info : Fin (T + 1) → Ω → ℕ) (price : Fin (T + 1) → Fin d → Ω → ℝ) :
    Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range fun p : Fin T × Fin d × ℕ => elemGain info price p.1 p.2.1 p.2.2)

structure IsMMeasure (q : Ω → ℝ) (info : Fin (T + 1) → Ω → ℕ)
    (price : Fin (T + 1) → Fin d → Ω → ℝ) : Prop where
  pos        : ∀ ω, 0 < q ω
  total      : ∑ ω, q ω = 1
  martingale : ∀ (t : Fin T) (i : Fin d) (ℓ : ℕ), (∑ ω, q ω * elemGain info price t i ℓ ω) = 0

theorem isEMM_of_isMMeasure {q : Ω → ℝ} {info : Fin (T + 1) → Ω → ℕ}
    {price : Fin (T + 1) → Fin d → Ω → ℝ} (hq : IsMMeasure q info price) :
    IsEMM q (gainsK info price) := by
  refine ⟨hq.pos, hq.total, ?_⟩
  let φ : (Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∑ ω, q ω * g ω
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add]; rw [Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring }
  have key : gainsK info price ≤ LinearMap.ker φ := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨t, i, ℓ⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact hq.martingale t i ℓ
  intro g hg
  have hk := key hg
  rwa [LinearMap.mem_ker] at hk

theorem isMMeasure_of_isEMM {q : Ω → ℝ} {info : Fin (T + 1) → Ω → ℕ}
    {price : Fin (T + 1) → Fin d → Ω → ℝ} (hq : IsEMM q (gainsK info price)) :
    IsMMeasure q info price :=
  ⟨hq.pos, hq.total, fun t i ℓ => hq.martingale _ (Submodule.subset_span ⟨(t, i, ℓ), rfl⟩)⟩

theorem ftap_multiperiod [Nonempty Ω] (info : Fin (T + 1) → Ω → ℕ)
    (price : Fin (T + 1) → Fin d → Ω → ℝ) :
    NoArbitrage (gainsK info price) ↔ ∃ q : Ω → ℝ, IsMMeasure q info price :=
  ⟨fun hNA => let ⟨q, hq⟩ := isEMM_of_noArbitrage hNA; ⟨q, isMMeasure_of_isEMM hq⟩,
   fun ⟨_, hq⟩ => noArbitrage_of_isEMM (isEMM_of_isMMeasure hq)⟩

end FTAP
