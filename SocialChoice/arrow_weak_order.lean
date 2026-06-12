import Support.ArrowImpossibility

namespace ArrowWeak

universe u

structure WeakPref (A : Type u) where
  R     : A → A → Prop
  refl  : ∀ a, R a a
  trans : ∀ a b c, R a b → R b c → R a c
  total : ∀ a b, R a b ∨ R b a

namespace WeakPref

variable {A : Type u}

def P (p : WeakPref A) (a b : A) : Prop := p.R a b ∧ ¬ p.R b a

def I (p : WeakPref A) (a b : A) : Prop := p.R a b ∧ p.R b a

theorem R_of_P {p : WeakPref A} {a b : A} (h : p.P a b) : p.R a b := h.1

theorem not_R_of_P {p : WeakPref A} {a b : A} (h : p.P a b) : ¬ p.R b a := h.2

theorem R_of_not_R {p : WeakPref A} {a b : A} (h : ¬ p.R b a) : p.R a b :=
  (p.total a b).resolve_right h

theorem P_of_not_R {p : WeakPref A} {a b : A} (h : ¬ p.R b a) : p.P a b :=
  ⟨R_of_not_R h, h⟩

theorem P_irrefl (p : WeakPref A) (a : A) : ¬ p.P a a :=
  fun h => h.2 (p.refl a)

theorem P_asymm {p : WeakPref A} {a b : A} (h : p.P a b) : ¬ p.P b a :=
  fun h' => h.2 h'.1

theorem not_P_iff {p : WeakPref A} {a b : A} : ¬ p.P a b ↔ p.R b a := by
  constructor
  · intro h
    by_cases hba : p.R b a
    · exact hba
    · exact absurd (P_of_not_R hba) h
  · intro hba hP
    exact hP.2 hba

theorem P.trans {p : WeakPref A} {a b c : A} (hab : p.P a b) (hbc : p.P b c) :
    p.P a c :=
  ⟨p.trans a b c hab.1 hbc.1, fun hca => hab.2 (p.trans b c a hbc.1 hca)⟩

theorem P_of_P_of_R {p : WeakPref A} {a b c : A} (hab : p.P a b)
    (hbc : p.R b c) : p.P a c :=
  ⟨p.trans a b c hab.1 hbc, fun hca => hab.2 (p.trans b c a hbc hca)⟩

theorem P_of_R_of_P {p : WeakPref A} {a b c : A} (hab : p.R a b)
    (hbc : p.P b c) : p.P a c :=
  ⟨p.trans a b c hab hbc.1, fun hca => hbc.2 (p.trans c a b hca hab)⟩

theorem I_refl (p : WeakPref A) (a : A) : p.I a a :=
  ⟨p.refl a, p.refl a⟩

theorem I.symm {p : WeakPref A} {a b : A} (h : p.I a b) : p.I b a :=
  ⟨h.2, h.1⟩

theorem I.trans {p : WeakPref A} {a b c : A} (hab : p.I a b) (hbc : p.I b c) :
    p.I a c :=
  ⟨p.trans a b c hab.1 hbc.1, p.trans c b a hbc.2 hab.2⟩

theorem I_equivalence (p : WeakPref A) : Equivalence p.I :=
  ⟨fun a => I_refl p a, fun h => h.symm, fun h h' => h.trans h'⟩

theorem trichotomy (p : WeakPref A) (a b : A) :
    p.P a b ∨ p.P b a ∨ p.I a b := by
  rcases p.total a b with hab | hba
  · by_cases hba : p.R b a
    · exact Or.inr (Or.inr ⟨hab, hba⟩)
    · exact Or.inl ⟨hab, hba⟩
  · by_cases hab : p.R a b
    · exact Or.inr (Or.inr ⟨hab, hba⟩)
    · exact Or.inr (Or.inl ⟨hba, hab⟩)

def ofLinear (q : Arrow.Pref A) : WeakPref A where
  R     := q.rel
  refl  := q.refl
  trans := q.trans
  total := q.total

@[simp] theorem ofLinear_R (q : Arrow.Pref A) (a b : A) :
    (ofLinear q).R a b ↔ q.rel a b := Iff.rfl

theorem ofLinear_P_iff (q : Arrow.Pref A) (a b : A) :
    (ofLinear q).P a b ↔ q.lt a b := by
  constructor
  · rintro ⟨hab, hnba⟩
    refine ⟨hab, fun he => ?_⟩
    subst he
    exact hnba (q.refl a)
  · rintro ⟨hab, hne⟩
    exact ⟨hab, fun hba => hne (q.antisymm a b hab hba)⟩

theorem ofLinear_I_eq (q : Arrow.Pref A) {a b : A} (h : (ofLinear q).I a b) :
    a = b :=
  q.antisymm a b h.1 h.2

theorem ofLinear_not_I_of_ne (q : Arrow.Pref A) {a b : A} (hne : a ≠ b) :
    ¬ (ofLinear q).I a b :=
  fun h => hne (ofLinear_I_eq q h)

end WeakPref

abbrev WProfile (n : ℕ) (A : Type u) := Fin n → WeakPref A

abbrev SWF (n : ℕ) (A : Type u) := WProfile n A → WeakPref A

variable {n : ℕ} {A : Type u}

def WeakPareto (F : SWF n A) : Prop :=
  ∀ (ρ : WProfile n A) (a b : A), (∀ i, (ρ i).P a b) → (F ρ).P a b

def IIA (F : SWF n A) : Prop :=
  ∀ (ρ σ : WProfile n A) (a b : A),
    (∀ i, ((ρ i).R a b ↔ (σ i).R a b) ∧ ((ρ i).R b a ↔ (σ i).R b a)) →
    ((F ρ).R a b ↔ (F σ).R a b)

def Dictator (d : Fin n) (F : SWF n A) : Prop :=
  ∀ (ρ : WProfile n A) (a b : A), (ρ d).P a b → (F ρ).P a b

def StrictTop (p : WeakPref A) (b : A) : Prop := ∀ x, x ≠ b → p.P b x

def StrictBottom (p : WeakPref A) (b : A) : Prop := ∀ x, x ≠ b → p.P x b

namespace WeakPref

open Classical in

noncomputable def moveAbove (p : WeakPref A) (c a : A) : WeakPref A where
  R := fun x y =>
    if x = c then (y = c ∨ p.R a y)
    else if y = c then p.P x a
    else p.R x y
  refl := by
    intro x
    by_cases hx : x = c
    · rw [if_pos hx]
      exact Or.inl hx
    · rw [if_neg hx, if_neg hx]
      exact p.refl x
  trans := by
    intro x y z hxy hyz
    by_cases hx : x = c
    · rw [if_pos hx] at hxy ⊢
      by_cases hz : z = c
      · exact Or.inl hz
      · refine Or.inr ?_
        by_cases hy : y = c
        · rw [if_pos hy] at hyz
          exact hyz.resolve_left hz
        · rw [if_neg hy, if_neg hz] at hyz
          exact p.trans a y z (hxy.resolve_left hy) hyz
    · rw [if_neg hx] at hxy ⊢
      by_cases hy : y = c
      · rw [if_pos hy] at hxy hyz
        by_cases hz : z = c
        · rw [if_pos hz]
          exact hxy
        · rw [if_neg hz]
          exact p.trans x a z hxy.1 (hyz.resolve_left hz)
      · rw [if_neg hy] at hxy
        rw [if_neg hy] at hyz
        by_cases hz : z = c
        · rw [if_pos hz] at hyz ⊢
          exact ⟨p.trans x y a hxy hyz.1,
                 fun hax => hyz.2 (p.trans a x y hax hxy)⟩
        · rw [if_neg hz] at hyz ⊢
          exact p.trans x y z hxy hyz
  total := by
    intro x y
    dsimp only
    by_cases hx : x = c
    · rw [if_pos hx]
      by_cases hy : y = c
      · exact Or.inl (Or.inl hy)
      · by_cases hay : p.R a y
        · exact Or.inl (Or.inr hay)
        · rw [if_neg hy, if_pos hx]
          exact Or.inr ⟨(p.total y a).resolve_right hay, hay⟩
    · by_cases hy : y = c
      · rw [if_neg hx, if_pos hy, if_pos hy]
        by_cases hax : p.R a x
        · exact Or.inr (Or.inr hax)
        · exact Or.inl ⟨(p.total x a).resolve_right hax, hax⟩
      · rw [if_neg hx, if_neg hy, if_neg hy, if_neg hx]
        exact p.total x y

open Classical in

theorem moveAbove_R_iff (p : WeakPref A) (c a x y : A) :
    (moveAbove p c a).R x y ↔
      if x = c then (y = c ∨ p.R a y)
      else if y = c then p.P x a
      else p.R x y := Iff.rfl

theorem moveAbove_P (p : WeakPref A) {c a : A} (hca : c ≠ a) :
    (moveAbove p c a).P c a := by
  constructor
  · rw [moveAbove_R_iff, if_pos rfl]
    exact Or.inr (p.refl a)
  · rw [moveAbove_R_iff, if_neg (Ne.symm hca), if_pos rfl]
    exact P_irrefl p a

theorem moveAbove_R_of_ne (p : WeakPref A) {c a x y : A}
    (hx : x ≠ c) (hy : y ≠ c) :
    (moveAbove p c a).R x y ↔ p.R x y := by
  rw [moveAbove_R_iff, if_neg hx, if_neg hy]

theorem moveAbove_agree_b (p : WeakPref A) {b c a : A}
    (hcb : c ≠ b) (hab : a ≠ b)
    (hext : StrictTop p b ∨ StrictBottom p b) :
    ((moveAbove p c a).R c b ↔ p.R c b) ∧
    ((moveAbove p c a).R b c ↔ p.R b c) := by
  rcases hext with htop | hbot
  ·
    constructor
    · rw [moveAbove_R_iff, if_pos rfl]
      exact iff_of_false
        (fun h => (htop a hab).2 (h.resolve_left hcb.symm))
        (htop c hcb).2
    · rw [moveAbove_R_iff, if_neg (Ne.symm hcb), if_pos rfl]
      exact iff_of_true (htop a hab) (htop c hcb).1
  ·
    constructor
    · rw [moveAbove_R_iff, if_pos rfl]
      exact iff_of_true (Or.inr (hbot a hab).1) (hbot c hcb).1
    · rw [moveAbove_R_iff, if_neg (Ne.symm hcb), if_pos rfl]
      exact iff_of_false
        (fun h => (hbot a hab).2 h.1)
        (hbot c hcb).2

end WeakPref

open WeakPref

theorem exists_third [Fintype A] (hcard : 3 ≤ Fintype.card A) (x y : A) :
    ∃ z : A, z ≠ x ∧ z ≠ y := by
  classical
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset A) ⊆ {x, y} := by
    intro z _
    by_cases hzx : z = x
    · simp [hzx]
    · simp [h z hzx]
  have hle : Fintype.card A ≤ ({x, y} : Finset A).card := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card hsub
  have h2 : ({x, y} : Finset A).card ≤ 2 := by
    refine (Finset.card_insert_le x {y}).trans ?_
    simp
  omega

theorem extremal_lemma [Fintype A] (hcard : 3 ≤ Fintype.card A)
    {F : SWF n A} (hPar : WeakPareto F) (hIIA : IIA F)
    (ρ : WProfile n A) (b : A)
    (hext : ∀ i, StrictTop (ρ i) b ∨ StrictBottom (ρ i) b) :
    StrictTop (F ρ) b ∨ StrictBottom (F ρ) b := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnt, hnb⟩ := hcon
  simp only [StrictTop] at hnt
  simp only [StrictBottom] at hnb
  push_neg at hnt hnb
  obtain ⟨a₀, ha₀b, ha₀⟩ := hnt
  obtain ⟨c₀, hc₀b, hc₀⟩ := hnb
  have hRa₀ : (F ρ).R a₀ b := not_P_iff.mp ha₀
  have hRc₀ : (F ρ).R b c₀ := not_P_iff.mp hc₀

  obtain ⟨a, c, hab, hcb, hac, hRab, hRbc⟩ :
      ∃ a c : A, a ≠ b ∧ c ≠ b ∧ a ≠ c ∧ (F ρ).R a b ∧ (F ρ).R b c := by
    by_cases haceq : a₀ = c₀
    · subst haceq
      obtain ⟨d, hda, hdb⟩ := exists_third hcard a₀ b
      rcases (F ρ).total d b with hdRb | hbRd
      · exact ⟨d, a₀, hdb, ha₀b, hda, hdRb, hRc₀⟩
      · exact ⟨a₀, d, ha₀b, hdb, fun h => hda h.symm, hRa₀, hbRd⟩
    · exact ⟨a₀, c₀, ha₀b, hc₀b, haceq, hRa₀, hRc₀⟩

  set σ : WProfile n A := fun i => moveAbove (ρ i) c a with hσ

  have hab_agree : ∀ i,
      ((ρ i).R a b ↔ (σ i).R a b) ∧ ((ρ i).R b a ↔ (σ i).R b a) := by
    intro i
    exact ⟨(moveAbove_R_of_ne (ρ i) hac (fun h => hcb h.symm)).symm,
           (moveAbove_R_of_ne (ρ i) (fun h => hcb h.symm) hac).symm⟩

  have hbc_agree : ∀ i,
      ((ρ i).R b c ↔ (σ i).R b c) ∧ ((ρ i).R c b ↔ (σ i).R c b) := by
    intro i
    obtain ⟨h1, h2⟩ :=
      moveAbove_agree_b (ρ i) (fun h => hcb h) hab (hext i)
    exact ⟨h2.symm, h1.symm⟩

  have hFab : (F σ).R a b := (hIIA ρ σ a b hab_agree).mp hRab
  have hFbc : (F σ).R b c := (hIIA ρ σ b c hbc_agree).mp hRbc

  have hPca : (F σ).P c a :=
    hPar σ c a (fun i => moveAbove_P (ρ i) (fun h => hac h.symm))

  exact hPca.2 ((F σ).trans a b c hFab hFbc)

noncomputable def linOf [Fintype A] (bump : A → ℕ) : WeakPref A :=
  ofLinear (Arrow.prefFromKey
    (fun z => Arrow.baseKey z + Fintype.card A * bump z)
    (Arrow.baseKey_bump_injective bump))

theorem linOf_P [Fintype A] (bump : A → ℕ) {s t : A} (h : bump t < bump s) :
    (linOf bump).P s t :=
  (ofLinear_P_iff _ s t).mpr (Arrow.bumped_lt bump h)

open Classical in

noncomputable def topBump (b : A) : A → ℕ := fun z => if z = b then 1 else 0

open Classical in

noncomputable def botBump (b : A) : A → ℕ := fun z => if z = b then 0 else 1

open Classical in

noncomputable def chainBump (x b : A) : A → ℕ :=
  fun z => if z = x then 2 else if z = b then 1 else 0

theorem topBump_self (b : A) : topBump b b = 1 := by simp [topBump]

theorem topBump_of_ne {b z : A} (h : z ≠ b) : topBump b z = 0 := by
  simp [topBump, h]

theorem botBump_self (b : A) : botBump b b = 0 := by simp [botBump]

theorem botBump_of_ne {b z : A} (h : z ≠ b) : botBump b z = 1 := by
  simp [botBump, h]

theorem chainBump_x (x b : A) : chainBump x b x = 2 := by simp [chainBump]

theorem chainBump_b {x b : A} (h : x ≠ b) : chainBump x b b = 1 := by
  simp [chainBump, Ne.symm h]

theorem chainBump_of_ne {x b z : A} (hzx : z ≠ x) (hzb : z ≠ b) :
    chainBump x b z = 0 := by simp [chainBump, hzx, hzb]

theorem chain_P_xb [Fintype A] {x b : A} (hxb : x ≠ b) :
    (linOf (chainBump x b)).P x b :=
  linOf_P _ (by rw [chainBump_b hxb, chainBump_x]; omega)

theorem chain_P_by [Fintype A] {x b y : A} (hxb : x ≠ b) (hyx : y ≠ x)
    (hyb : y ≠ b) : (linOf (chainBump x b)).P b y :=
  linOf_P _ (by rw [chainBump_of_ne hyx hyb, chainBump_b hxb]; omega)

theorem chain_P_xy [Fintype A] {x b y : A} (hyx : y ≠ x) (hyb : y ≠ b) :
    (linOf (chainBump x b)).P x y :=
  linOf_P _ (by rw [chainBump_of_ne hyx hyb, chainBump_x]; omega)

noncomputable def stepProfile [Fintype A] (b : A) (j : ℕ) : WProfile n A :=
  fun i => if i.val < j then linOf (topBump b) else linOf (botBump b)

theorem stepProfile_eq_top [Fintype A] {b : A} {j : ℕ} {i : Fin n}
    (h : i.val < j) : stepProfile b j i = linOf (topBump b) := by
  simp only [stepProfile]
  rw [if_pos h]

theorem stepProfile_eq_bot [Fintype A] {b : A} {j : ℕ} {i : Fin n}
    (h : ¬ i.val < j) : stepProfile b j i = linOf (botBump b) := by
  simp only [stepProfile]
  rw [if_neg h]

theorem stepProfile_P_top [Fintype A] {b : A} {j : ℕ} {i : Fin n}
    (h : i.val < j) {z : A} (hz : z ≠ b) : (stepProfile b j i).P b z := by
  rw [stepProfile_eq_top h]
  exact linOf_P _ (by rw [topBump_of_ne hz, topBump_self]; omega)

theorem stepProfile_P_bot [Fintype A] {b : A} {j : ℕ} {i : Fin n}
    (h : ¬ i.val < j) {z : A} (hz : z ≠ b) : (stepProfile b j i).P z b := by
  rw [stepProfile_eq_bot h]
  exact linOf_P _ (by rw [botBump_self, botBump_of_ne hz]; omega)

theorem stepProfile_extremal [Fintype A] (b : A) (j : ℕ) (i : Fin n) :
    StrictTop (stepProfile b j i) b ∨ StrictBottom (stepProfile b j i) b := by
  by_cases h : i.val < j
  · exact Or.inl fun z hz => stepProfile_P_top h hz
  · exact Or.inr fun z hz => stepProfile_P_bot h hz

namespace WeakPref

def moveTop (p : WeakPref A) (b : A) : WeakPref A where
  R := fun x y => x = b ∨ (y ≠ b ∧ p.R x y)
  refl := by
    intro x
    by_cases hx : x = b
    · exact Or.inl hx
    · exact Or.inr ⟨hx, p.refl x⟩
  trans := by
    intro x y z hxy hyz
    rcases hxy with hx | ⟨hy, hxy⟩
    · exact Or.inl hx
    · rcases hyz with hy' | ⟨hz, hyz⟩
      · exact absurd hy' hy
      · exact Or.inr ⟨hz, p.trans x y z hxy hyz⟩
  total := by
    intro x y
    by_cases hx : x = b
    · exact Or.inl (Or.inl hx)
    · by_cases hy : y = b
      · exact Or.inr (Or.inl hy)
      · rcases p.total x y with h | h
        · exact Or.inl (Or.inr ⟨hy, h⟩)
        · exact Or.inr (Or.inr ⟨hx, h⟩)

def moveBot (p : WeakPref A) (b : A) : WeakPref A where
  R := fun x y => y = b ∨ (x ≠ b ∧ p.R x y)
  refl := by
    intro x
    by_cases hx : x = b
    · exact Or.inl hx
    · exact Or.inr ⟨hx, p.refl x⟩
  trans := by
    intro x y z hxy hyz
    rcases hyz with hz | ⟨hy, hyz⟩
    · exact Or.inl hz
    · rcases hxy with hy' | ⟨hx, hxy⟩
      · exact absurd hy' hy
      · exact Or.inr ⟨hx, p.trans x y z hxy hyz⟩
  total := by
    intro x y
    by_cases hy : y = b
    · exact Or.inl (Or.inl hy)
    · by_cases hx : x = b
      · exact Or.inr (Or.inl hx)
      · rcases p.total x y with h | h
        · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr (Or.inr ⟨hy, h⟩)

theorem moveTop_strictTop (p : WeakPref A) (b : A) :
    StrictTop (moveTop p b) b := by
  intro z hz
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | ⟨hb, -⟩)
  · exact hz h
  · exact hb rfl

theorem moveBot_strictBot (p : WeakPref A) (b : A) :
    StrictBottom (moveBot p b) b := by
  intro z hz
  refine ⟨Or.inl rfl, ?_⟩
  rintro (h | ⟨hb, -⟩)
  · exact hz h
  · exact hb rfl

theorem moveTop_R_of_ne (p : WeakPref A) {b x y : A} (hx : x ≠ b)
    (hy : y ≠ b) : (moveTop p b).R x y ↔ p.R x y := by
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h hx
    · exact h
  · exact fun h => Or.inr ⟨hy, h⟩

theorem moveBot_R_of_ne (p : WeakPref A) {b x y : A} (hx : x ≠ b)
    (hy : y ≠ b) : (moveBot p b).R x y ↔ p.R x y := by
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h hy
    · exact h
  · exact fun h => Or.inr ⟨hx, h⟩

end WeakPref

theorem R_pair_eq_of_P {p q : WeakPref A} {s t : A} (hp : p.P s t)
    (hq : q.P s t) : (p.R s t ↔ q.R s t) ∧ (p.R t s ↔ q.R t s) :=
  ⟨iff_of_true hp.1 hq.1, iff_of_false hp.2 hq.2⟩

theorem R_pair_eq_of_P' {p q : WeakPref A} {s t : A} (hp : p.P t s)
    (hq : q.P t s) : (p.R s t ↔ q.R s t) ∧ (p.R t s ↔ q.R t s) :=
  ⟨iff_of_false hp.2 hq.2, iff_of_true hp.1 hq.1⟩

theorem IIA_P_transfer {F : SWF n A} (hIIA : IIA F) {ρ σ : WProfile n A}
    {a b : A}
    (h : ∀ i, ((ρ i).R a b ↔ (σ i).R a b) ∧ ((ρ i).R b a ↔ (σ i).R b a))
    (hP : (F ρ).P a b) : (F σ).P a b :=
  ⟨(hIIA ρ σ a b h).mp hP.1,
   fun hba => hP.2 ((hIIA ρ σ b a fun i => ⟨(h i).2, (h i).1⟩).mpr hba)⟩

theorem pivot_dictates [Fintype A] {F : SWF n A} (hIIA : IIA F) {b : A}
    {k : ℕ} (hk : 1 ≤ k) (hd : k - 1 < n)
    (hbot : StrictBottom (F (stepProfile b (k - 1))) b)
    (htop : StrictTop (F (stepProfile b k)) b)
    (ρ : WProfile n A) (x y : A) (hxb : x ≠ b) (hyb : y ≠ b)
    (hPxy : (ρ ⟨k - 1, hd⟩).P x y) : (F ρ).P x y := by
  by_cases hxy : x = y
  · subst hxy
    exact absurd hPxy (P_irrefl _ x)
  have hyx : y ≠ x := Ne.symm hxy

  set σ : WProfile n A := fun i =>
    if i.val < k - 1 then moveTop (ρ i) b
    else if i.val = k - 1 then linOf (chainBump x b)
    else moveBot (ρ i) b with hσ
  have hσ_lt : ∀ i : Fin n, i.val < k - 1 → σ i = moveTop (ρ i) b := by
    intro i h
    simp only [hσ]
    rw [if_pos h]
  have hσ_eq : ∀ i : Fin n, i.val = k - 1 → σ i = linOf (chainBump x b) := by
    intro i h
    have h1 : ¬ i.val < k - 1 := by omega
    simp only [hσ]
    rw [if_neg h1, if_pos h]
  have hσ_gt : ∀ i : Fin n, k - 1 < i.val → σ i = moveBot (ρ i) b := by
    intro i h
    have h1 : ¬ i.val < k - 1 := by omega
    have h2 : ¬ i.val = k - 1 := by omega
    simp only [hσ]
    rw [if_neg h1, if_neg h2]

  have agree1 : ∀ i : Fin n,
      ((stepProfile b (k - 1) i).R x b ↔ (σ i).R x b) ∧
      ((stepProfile b (k - 1) i).R b x ↔ (σ i).R b x) := by
    intro i
    rcases Nat.lt_trichotomy i.val (k - 1) with h | h | h
    · rw [hσ_lt i h]
      exact R_pair_eq_of_P' (stepProfile_P_top h hxb)
        (moveTop_strictTop (ρ i) b x hxb)
    · rw [hσ_eq i h]
      exact R_pair_eq_of_P (stepProfile_P_bot (by omega) hxb)
        (chain_P_xb hxb)
    · rw [hσ_gt i h]
      exact R_pair_eq_of_P (stepProfile_P_bot (by omega) hxb)
        (moveBot_strictBot (ρ i) b x hxb)

  have agree2 : ∀ i : Fin n,
      ((stepProfile b k i).R b y ↔ (σ i).R b y) ∧
      ((stepProfile b k i).R y b ↔ (σ i).R y b) := by
    intro i
    rcases Nat.lt_trichotomy i.val (k - 1) with h | h | h
    · rw [hσ_lt i h]
      exact R_pair_eq_of_P (stepProfile_P_top (by omega) hyb)
        (moveTop_strictTop (ρ i) b y hyb)
    · rw [hσ_eq i h]
      exact R_pair_eq_of_P (stepProfile_P_top (by omega) hyb)
        (chain_P_by hxb hyx hyb)
    · rw [hσ_gt i h]
      exact R_pair_eq_of_P' (stepProfile_P_bot (by omega) hyb)
        (moveBot_strictBot (ρ i) b y hyb)

  have agree3 : ∀ i : Fin n,
      ((σ i).R x y ↔ (ρ i).R x y) ∧ ((σ i).R y x ↔ (ρ i).R y x) := by
    intro i
    rcases Nat.lt_trichotomy i.val (k - 1) with h | h | h
    · rw [hσ_lt i h]
      exact ⟨moveTop_R_of_ne (ρ i) hxb hyb, moveTop_R_of_ne (ρ i) hyb hxb⟩
    · have hi : i = ⟨k - 1, hd⟩ := Fin.ext h
      rw [hσ_eq i h, hi]
      exact R_pair_eq_of_P (chain_P_xy hyx hyb) hPxy
    · rw [hσ_gt i h]
      exact ⟨moveBot_R_of_ne (ρ i) hxb hyb, moveBot_R_of_ne (ρ i) hyb hxb⟩
  have hs1 : (F σ).P x b := IIA_P_transfer hIIA agree1 (hbot x hxb)
  have hs2 : (F σ).P b y := IIA_P_transfer hIIA agree2 (htop y hyb)
  exact IIA_P_transfer hIIA agree3 (hs1.trans hs2)

theorem exists_pivot [Fintype A] (hcard : 3 ≤ Fintype.card A) {F : SWF n A}
    (hPar : WeakPareto F) (hIIA : IIA F) (b : A) :
    ∃ d : Fin n,
      StrictBottom (F (stepProfile b d.val)) b ∧
      StrictTop (F (stepProfile b (d.val + 1))) b ∧
      ∀ (ρ : WProfile n A) (x y : A), x ≠ b → y ≠ b →
        (ρ d).P x y → (F ρ).P x y := by
  classical

  have hbot0 : StrictBottom (F (stepProfile b 0)) b := by
    intro z hz
    exact hPar _ z b fun i => stepProfile_P_bot (by omega) hz
  have htopn : StrictTop (F (stepProfile b n)) b := by
    intro z hz
    exact hPar _ b z fun i => stepProfile_P_top i.isLt hz
  have hex : ∃ j, StrictTop (F (stepProfile b j)) b := ⟨n, htopn⟩

  obtain ⟨k, hk_top, hk_min⟩ :
      ∃ k, StrictTop (F (stepProfile b k)) b ∧
        ∀ m, m < k → ¬ StrictTop (F (stepProfile b m)) b :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hk_le : k ≤ n := by
    by_contra h
    exact hk_min n (by omega) htopn
  have hk_pos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_top
    obtain ⟨z, hz, -⟩ := exists_third hcard b b
    exact P_asymm (hbot0 z hz) (hk_top z hz)

  have hprev_bot : StrictBottom (F (stepProfile b (k - 1))) b := by
    have hext := extremal_lemma hcard hPar hIIA (stepProfile b (k - 1)) b
      (stepProfile_extremal b (k - 1))
    exact hext.resolve_left (hk_min (k - 1) (by omega))
  have hd : k - 1 < n := by omega
  refine ⟨⟨k - 1, hd⟩, hprev_bot, ?_,
    pivot_dictates hIIA hk_pos hd hprev_bot hk_top⟩
  show StrictTop (F (stepProfile b (k - 1 + 1))) b
  rw [Nat.sub_add_cancel hk_pos]
  exact hk_top

theorem pivot_unique [Fintype A] (hcard : 3 ≤ Fintype.card A) {F : SWF n A}
    {b b' : A} (hbb' : b ≠ b') {d d' : Fin n}
    (hbot : StrictBottom (F (stepProfile b d.val)) b)
    (htop : StrictTop (F (stepProfile b (d.val + 1))) b)
    (hdict' : ∀ (ρ : WProfile n A) (x y : A), x ≠ b' → y ≠ b' →
      (ρ d').P x y → (F ρ).P x y) :
    d' = d := by
  obtain ⟨a, hab, hab'⟩ := exists_third hcard b b'
  rcases Nat.lt_trichotomy d'.val d.val with hlt | heq | hgt
  ·

    have hv : (stepProfile b d.val d').P b a := stepProfile_P_top hlt hab
    exact absurd (hdict' _ b a hbb' hab' hv) (P_asymm (hbot a hab))
  · exact Fin.ext heq
  ·

    have hv : (stepProfile b (d.val + 1) d').P a b :=
      stepProfile_P_bot (by omega) hab
    exact absurd (hdict' _ a b hab' hbb' hv) (P_asymm (htop a hab))

theorem arrow_weak_order [Fintype A] (hcard : 3 ≤ Fintype.card A)
    (_hn : 1 ≤ n) {F : SWF n A} (hPar : WeakPareto F) (hIIA : IIA F) :
    ∃ d : Fin n, Dictator d F := by
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b⟩ := hA
  obtain ⟨d, hbot, htop, hdict⟩ := exists_pivot hcard hPar hIIA b
  refine ⟨d, ?_⟩
  intro ρ x y hPxy
  by_cases hb : x ≠ b ∧ y ≠ b
  · exact hdict ρ x y hb.1 hb.2 hPxy
  ·

    obtain ⟨c, hcx, hcy⟩ := exists_third hcard x y
    have hcb : c ≠ b := by
      intro he
      rcases not_and_or.mp hb with h | h
      · rw [not_ne_iff] at h
        exact hcx (he.trans h.symm)
      · rw [not_ne_iff] at h
        exact hcy (he.trans h.symm)
    obtain ⟨e, -, -, hdicte⟩ := exists_pivot hcard hPar hIIA c
    have hed : e = d := pivot_unique hcard (Ne.symm hcb) hbot htop hdicte
    refine hdicte ρ x y (Ne.symm hcx) (Ne.symm hcy) ?_
    rw [hed]
    exact hPxy

end ArrowWeak
