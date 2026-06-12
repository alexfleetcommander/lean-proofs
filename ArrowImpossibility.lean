import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.unusedSectionVars false

namespace Arrow

universe u

structure Pref (A : Type u) where
  rel        : A → A → Prop
  refl       : ∀ a, rel a a
  trans      : ∀ a b c, rel a b → rel b c → rel a c
  total      : ∀ a b, rel a b ∨ rel b a
  antisymm   : ∀ a b, rel a b → rel b a → a = b
  decRel     : DecidableRel rel

namespace Pref
variable {A : Type u}

instance instDec (p : Pref A) : DecidableRel p.rel := p.decRel

def lt (p : Pref A) (a b : A) : Prop := p.rel a b ∧ a ≠ b

lemma lt_irrefl (p : Pref A) (a : A) : ¬ p.lt a a := fun ⟨_, hne⟩ => hne rfl

end Pref

abbrev Profile (V A : Type u) := V → Pref A

abbrev SWF (V A : Type u) := Profile V A → Pref A

variable {V A : Type u}

def Pareto (F : SWF V A) : Prop :=
  ∀ (R : Profile V A) (a b : A),
    (∀ v, (R v).lt a b) → (F R).lt a b

def IIA (F : SWF V A) : Prop :=
  ∀ (R R' : Profile V A) (a b : A),
    (∀ v, (R v).rel a b ↔ (R' v).rel a b) →
    ((F R).rel a b ↔ (F R').rel a b)

def Dictator (F : SWF V A) (d : V) : Prop :=
  ∀ (R : Profile V A) (a b : A),
    (R d).lt a b → (F R).lt a b

def Dictatorial (F : SWF V A) : Prop :=
  ∃ d : V, Dictator F d

def Decisive (F : SWF V A) (G : Set V) (a b : A) : Prop :=
  ∀ R : Profile V A, (∀ v ∈ G, (R v).lt a b) → (F R).lt a b

def AlmostDecisive (F : SWF V A) (G : Set V) (a b : A) : Prop :=
  ∀ R : Profile V A,
    (∀ v ∈ G, (R v).lt a b) → (∀ v, v ∉ G → (R v).lt b a) →
    (F R).lt a b

theorem pareto_univ_decisive (F : SWF V A) (hP : Pareto F)
    (a b : A) : Decisive F Set.univ a b := by
  intro R hR
  exact hP R a b (fun v => hR v (Set.mem_univ v))

theorem dictator_of_singleton_decisive (F : SWF V A) (d : V)
    (h : ∀ a b, Decisive F ({d} : Set V) a b) : Dictator F d := by
  intro R a b hd
  refine h a b R ?_
  intro v hv
  rw [Set.mem_singleton_iff] at hv
  subst hv
  exact hd

theorem exists_three_distinct [Fintype A] (h : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨t, _, ht3⟩ :=
    Finset.exists_subset_card_eq
      (show 3 ≤ (Finset.univ : Finset A).card by
        rw [Finset.card_univ]; exact h)
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp ht3
  exact ⟨a, b, c, hab, hac, hbc⟩

def prefFromKey {A : Type u} (key : A → ℕ) (hinj : Function.Injective key) :
    Pref A where
  rel      := fun a b => key b ≤ key a
  refl     := fun a => le_refl (key a)
  trans    := fun _ _ _ hab hbc => le_trans hbc hab
  total    := fun a b => le_total (key b) (key a)
  antisymm := fun _ _ hab hba => hinj (le_antisymm hba hab)
  decRel   := fun a b => Nat.decLe (key b) (key a)

theorem prefFromKey_lt {A : Type u} (key : A → ℕ)
    (hinj : Function.Injective key) (a b : A) :
    (prefFromKey key hinj).lt a b ↔ key b < key a := by
  simp only [Pref.lt, prefFromKey]
  constructor
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne hle (fun he => hne (hinj he.symm))
  · intro hlt
    exact ⟨le_of_lt hlt, fun he => by subst he; exact lt_irrefl _ hlt⟩

noncomputable def baseKey [Fintype A] : A → ℕ :=
  fun x => (Fintype.equivFin A x).val

theorem baseKey_injective [Fintype A] :
    Function.Injective (baseKey (A := A)) := by
  intro x y h
  exact (Fintype.equivFin A).injective (Fin.val_injective h)

theorem baseKey_lt [Fintype A] (x : A) : baseKey x < Fintype.card A :=
  (Fintype.equivFin A x).isLt

theorem baseKey_bump_injective [Fintype A] (bump : A → ℕ) :
    Function.Injective (fun x => baseKey x + Fintype.card A * bump x) := by
  intro x y h
  simp only at h
  have hmod : baseKey x = baseKey y := by
    have hh := congrArg (· % Fintype.card A) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (baseKey_lt x),
           Nat.mod_eq_of_lt (baseKey_lt y)] using hh
  exact baseKey_injective hmod

theorem bumped_lt [Fintype A] (bump : A → ℕ) {a b : A} (h : bump b < bump a) :
    (prefFromKey (fun x => baseKey x + Fintype.card A * bump x)
      (baseKey_bump_injective bump)).lt a b := by
  rw [prefFromKey_lt]
  have hmul : Fintype.card A * (bump b + 1) ≤ Fintype.card A * bump a :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  nlinarith [baseKey_lt b, baseKey_lt a, hmul]

theorem bumped_rel_iff [Fintype A] (bump : A → ℕ) {a b : A}
    (hne : bump a ≠ bump b) :
    (prefFromKey (fun x => baseKey x + Fintype.card A * bump x)
      (baseKey_bump_injective bump)).rel a b ↔ bump b < bump a := by
  show (baseKey b + Fintype.card A * bump b
          ≤ baseKey a + Fintype.card A * bump a) ↔ bump b < bump a
  constructor
  · intro hle
    rcases Nat.lt_or_ge (bump b) (bump a) with h | h
    · exact h
    ·
      have hab : bump a < bump b := lt_of_le_of_ne h hne
      have hmul : Fintype.card A * (bump a + 1) ≤ Fintype.card A * bump b :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hab)
      nlinarith [baseKey_lt a, baseKey_lt b, hmul]
  · intro hlt
    have hmul : Fintype.card A * (bump b + 1) ≤ Fintype.card A * bump a :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
    nlinarith [baseKey_lt b, baseKey_lt a, hmul]

theorem exists_singleton_split [Fintype V] {G : Set V} (h2 : 2 ≤ G.ncard) :
    ∃ x, x ∈ G ∧ (G \ {x}).Nonempty
        ∧ (G \ {x}).ncard < G.ncard ∧ ({x} : Set V).ncard < G.ncard := by
  have hfin : G.Finite := G.toFinite
  have hpos : 0 < G.ncard := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos hfin).mp hpos
  have hdiff : (G \ {x}).ncard = G.ncard - 1 :=
    Set.ncard_diff_singleton_of_mem hx hfin
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · rw [← Set.ncard_pos (G \ {x}).toFinite, hdiff]; omega
  · rw [hdiff]; omega
  · rw [Set.ncard_singleton]; omega

private theorem dec_imp_ad {F : SWF V A} {G : Set V} {p q : A}
    (hd : Decisive F G p q) : AlmostDecisive F G p q := by
  intro R hmem _; exact hd R hmem

private theorem exists_third [Fintype A] (hcard : 3 ≤ Fintype.card A)
    (x y : A) : ∃ z : A, z ≠ x ∧ z ≠ y := by
  classical
  obtain ⟨c₁, c₂, c₃, h12, h13, h23⟩ := exists_three_distinct hcard
  by_cases hx1 : c₁ = x
  · by_cases hy2 : c₂ = y
    · refine ⟨c₃, ?_, ?_⟩
      · exact fun he => h13 (hx1.trans he.symm)
      · exact fun he => h23 (hy2.trans he.symm)
    · by_cases hx2 : c₂ = x
      · exact absurd (hx1.trans hx2.symm) h12
      · exact ⟨c₂, hx2, hy2⟩
  · by_cases hy1 : c₁ = y
    · by_cases hx2 : c₂ = x
      · by_cases hy3 : c₃ = y
        · exact absurd (hy1.trans hy3.symm) h13
        · by_cases hx3 : c₃ = x
          · exact absurd (hx2.trans hx3.symm) h23
          · exact ⟨c₃, hx3, hy3⟩
      · refine ⟨c₂, hx2, ?_⟩
        exact fun he => h12 (hy1.trans he.symm)
    · exact ⟨c₁, hx1, hy1⟩

private theorem expand_first [Fintype A] {F : SWF V A} (hP : Pareto F)
    (hIIA : IIA F) {G : Set V} {p q : A} (hpq : p ≠ q)
    (had : AlmostDecisive F G p q) {r : A} (hrp : r ≠ p) (hrq : r ≠ q) :
    Decisive F G p r := by
  classical
  intro R' hmem
  have hpr : p ≠ r := fun he => hrp he.symm
  have hqp := hpq.symm
  have hqr : q ≠ r := fun he => hrq he.symm
  have hrp' := hrp
  set bumpFor : V → A → ℕ := fun v z =>
    if v ∈ G then (if z = p then 3 else if z = q then 2 else if z = r then 1 else 0)
    else (if z = q then 3
          else if (R' v).rel p r then (if z = p then 2 else if z = r then 1 else 0)
          else (if z = r then 2 else if z = p then 1 else 0)) with hbump
  set R : Profile V A := fun v =>
    prefFromKey (fun z => baseKey z + Fintype.card A * bumpFor v z)
      (baseKey_bump_injective (bumpFor v)) with hR
  have relcmp : ∀ (v : V) (s t : A), bumpFor v s ≠ bumpFor v t →
      ((R v).rel s t ↔ bumpFor v t < bumpFor v s) := by
    intro v s t hst; rw [hR]; exact bumped_rel_iff (bumpFor v) hst
  have ltcmp : ∀ (v : V) (s t : A), bumpFor v t < bumpFor v s → (R v).lt s t := by
    intro v s t h; rw [hR]; exact bumped_lt (bumpFor v) h

  have hsoc_pq : (F R).lt p q := by
    refine had R ?_ ?_
    · intro v hv; refine ltcmp v p q ?_
      simp [hbump, hv, hpq, hqp, hpr, hrp, hrq, hqr]
    · intro v hv; refine ltcmp v q p ?_
      by_cases hrel : (R' v).rel p r <;>
        simp [hbump, hv, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_qr : (F R).lt q r := by
    refine hP R q r ?_
    intro v; refine ltcmp v q r ?_
    by_cases hvG : v ∈ G
    · simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
    · by_cases hrel : (R' v).rel p r <;>
        simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_pr : (F R).lt p r :=
    ⟨(F R).trans p q r hsoc_pq.1 hsoc_qr.1, hpr⟩

  have agree : ∀ v, (R v).rel p r ↔ (R' v).rel p r := by
    intro v
    by_cases hvG : v ∈ G
    · have hbne : bumpFor v p ≠ bumpFor v r := by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
      have hL : (R v).rel p r := (relcmp v p r hbne).mpr (by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr])
      exact iff_of_true hL (hmem v hvG).1
    · by_cases hrel : (R' v).rel p r
      · have hbne : bumpFor v p ≠ bumpFor v r := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hL : (R v).rel p r := (relcmp v p r hbne).mpr (by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr])
        exact iff_of_true hL hrel
      · have hbne : bumpFor v p ≠ bumpFor v r := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hLnot : ¬ (R v).rel p r := by
          rw [relcmp v p r hbne]
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        exact iff_of_false hLnot hrel
  exact ⟨(hIIA R R' p r agree).mp hsoc_pr.1, hpr⟩

private theorem expand_second [Fintype A] {F : SWF V A} (hP : Pareto F)
    (hIIA : IIA F) {G : Set V} {p q : A} (hpq : p ≠ q)
    (had : AlmostDecisive F G p q) {r : A} (hrp : r ≠ p) (hrq : r ≠ q) :
    Decisive F G r q := by
  classical
  intro R' hmem
  have hpr : p ≠ r := fun he => hrp he.symm
  have hqp := hpq.symm
  have hqr : q ≠ r := fun he => hrq he.symm
  set bumpFor : V → A → ℕ := fun v z =>
    if v ∈ G then (if z = r then 3 else if z = p then 2 else if z = q then 1 else 0)
    else (if z = p then 1
          else if (R' v).rel r q then (if z = r then 3 else if z = q then 2 else 0)
          else (if z = q then 3 else if z = r then 2 else 0)) with hbump
  set R : Profile V A := fun v =>
    prefFromKey (fun z => baseKey z + Fintype.card A * bumpFor v z)
      (baseKey_bump_injective (bumpFor v)) with hR
  have relcmp : ∀ (v : V) (s t : A), bumpFor v s ≠ bumpFor v t →
      ((R v).rel s t ↔ bumpFor v t < bumpFor v s) := by
    intro v s t hst; rw [hR]; exact bumped_rel_iff (bumpFor v) hst
  have ltcmp : ∀ (v : V) (s t : A), bumpFor v t < bumpFor v s → (R v).lt s t := by
    intro v s t h; rw [hR]; exact bumped_lt (bumpFor v) h

  have hsoc_pq : (F R).lt p q := by
    refine had R ?_ ?_
    · intro v hv; refine ltcmp v p q ?_
      simp [hbump, hv, hpq, hqp, hpr, hrp, hrq, hqr]
    · intro v hv; refine ltcmp v q p ?_
      by_cases hrel : (R' v).rel r q <;>
        simp [hbump, hv, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_rp : (F R).lt r p := by
    refine hP R r p ?_
    intro v; refine ltcmp v r p ?_
    by_cases hvG : v ∈ G
    · simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
    · by_cases hrel : (R' v).rel r q <;>
        simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_rq : (F R).lt r q :=
    ⟨(F R).trans r p q hsoc_rp.1 hsoc_pq.1, hrq⟩

  have agree : ∀ v, (R v).rel r q ↔ (R' v).rel r q := by
    intro v
    by_cases hvG : v ∈ G
    · have hbne : bumpFor v r ≠ bumpFor v q := by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
      have hL : (R v).rel r q := (relcmp v r q hbne).mpr (by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr])
      exact iff_of_true hL (hmem v hvG).1
    · by_cases hrel : (R' v).rel r q
      · have hbne : bumpFor v r ≠ bumpFor v q := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hL : (R v).rel r q := (relcmp v r q hbne).mpr (by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr])
        exact iff_of_true hL hrel
      · have hbne : bumpFor v r ≠ bumpFor v q := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hLnot : ¬ (R v).rel r q := by
          rw [relcmp v r q hbne]
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        exact iff_of_false hLnot hrel
  exact ⟨(hIIA R R' r q agree).mp hsoc_rq.1, hrq⟩

theorem field_expansion [Fintype A] (F : SWF V A) (hP : Pareto F)
    (hIIA : IIA F) (hcard : 3 ≤ Fintype.card A) {G : Set V}
    (hGne : G.Nonempty) {a b : A} (hab : a ≠ b)
    (h : AlmostDecisive F G a b) :
    ∀ x y : A, Decisive F G x y := by
  classical

  have F1 : ∀ z, z ≠ a → AlmostDecisive F G a z := by
    intro z hza
    by_cases hzb : z = b
    · exact hzb ▸ h
    ·
      have hzra : z ≠ a := hza
      have hzrb : z ≠ b := hzb
      exact dec_imp_ad (expand_first hP hIIA hab h hzra hzrb)

  have F2 : ∀ w z, w ≠ a → z ≠ a → w ≠ z → Decisive F G w z := by
    intro w z hwa hza hwz
    have haz : AlmostDecisive F G a z := F1 z hza
    have hza_ne : a ≠ z := fun he => hza he.symm

    exact expand_second hP hIIA hza_ne haz hwa hwz
  intro x y
  by_cases hxy : x = y
  ·
    intro R hmem
    obtain ⟨v, hv⟩ := hGne
    have hltxy : (R v).lt x y := hmem v hv
    have hltxx : (R v).lt x x := hxy ▸ hltxy
    exact absurd hltxx ((R v).lt_irrefl x)
  ·
    by_cases hxa : x = a
    ·
      have hya_ne : y ≠ a := by
        intro hya; exact hxy (hxa.trans hya.symm)
      obtain ⟨w, hwx, hwy⟩ := exists_third hcard x y
      have hwa : w ≠ a := hxa ▸ hwx
      have haw_ne : a ≠ w := fun he => hwa he.symm
      have haw_ad : AlmostDecisive F G a w := F1 w hwa

      have hyw : y ≠ w := fun he => hwy he.symm
      have hdec : Decisive F G a y :=
        expand_first hP hIIA haw_ne haw_ad hya_ne hyw
      exact hxa ▸ hdec
    · by_cases hya : y = a
      ·

        obtain ⟨w, hwx, hwy⟩ := exists_third hcard x y
        have hwa : w ≠ a := hya ▸ hwy
        have hxw : x ≠ w := fun he => hwx he.symm
        have hadxw : AlmostDecisive F G x w :=
          dec_imp_ad (F2 x w hxa hwa hxw)
        have hax : a ≠ x := fun he => hxa he.symm
        have haw : a ≠ w := fun he => hwa he.symm
        have hdec : Decisive F G x a :=
          expand_first hP hIIA hxw hadxw hax haw
        exact hya ▸ hdec
      ·
        exact F2 x y hxa hya hxy

theorem decisive_contraction [Fintype V] [Fintype A] (F : SWF V A) (hP : Pareto F)
    (hIIA : IIA F) (hcard : 3 ≤ Fintype.card A) {G : Set V}
    (hG : ∀ x y : A, Decisive F G x y) (hsize : 2 ≤ G.ncard) :
    ∃ G' : Set V, G' ⊆ G ∧ G'.ncard < G.ncard ∧ G'.Nonempty ∧
      ∃ a b : A, a ≠ b ∧ AlmostDecisive F G' a b := by
  classical
  obtain ⟨x, hxG, _hG2ne, hlt2, hlt1⟩ := exists_singleton_split hsize
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct hcard
  have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm

  set bumpFor : V → A → ℕ := fun v z =>
    if v = x then (if z = a then 3 else if z = b then 2 else if z = c then 1 else 0)
    else if v ∈ G then (if z = c then 3 else if z = a then 2 else if z = b then 1 else 0)
    else (if z = b then 3 else if z = c then 2 else if z = a then 1 else 0)
    with hbump
  set R : Profile V A := fun v =>
    prefFromKey (fun z => baseKey z + Fintype.card A * bumpFor v z)
      (baseKey_bump_injective (bumpFor v)) with hR

  have relcmp : ∀ (v : V) (p q : A), bumpFor v p ≠ bumpFor v q →
      ((R v).rel p q ↔ bumpFor v q < bumpFor v p) := by
    intro v p q hpq
    rw [hR]; exact bumped_rel_iff (bumpFor v) hpq

  have ltcmp : ∀ (v : V) (p q : A), bumpFor v q < bumpFor v p → (R v).lt p q := by
    intro v p q h
    rw [hR]; exact bumped_lt (bumpFor v) h

  have hsoc_ab : (F R).lt a b := by
    refine hG a b R ?_
    intro v hv
    refine ltcmp v a b ?_
    by_cases hvx : v = x
    · simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
    · simp [hbump, hvx, hv, hab, hba, hac, hca, hbc, hcb]
  by_cases hac_soc : (F R).lt a c
  ·
    refine ⟨{x}, Set.singleton_subset_iff.mpr hxG, hlt1,
            ⟨x, Set.mem_singleton x⟩, a, c, hac, ?_⟩
    intro R' hin hout
    have agree : ∀ v, (R v).rel a c ↔ (R' v).rel a c := by
      intro v
      by_cases hvx : v = x
      · have hbne : bumpFor v a ≠ bumpFor v c := by
          simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
        have hL : (R v).rel a c :=
          (relcmp v a c hbne).mpr (by
            simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb])
        have hRr : (R' v).rel a c :=
          (hin v (Set.mem_singleton_iff.mpr hvx)).1
        exact iff_of_true hL hRr
      · have hvin : v ∈ G ∨ v ∉ G := em _
        have hbne : bumpFor v a ≠ bumpFor v c := by
          rcases hvin with hg | hg <;>
            simp [hbump, hvx, hg, hab, hba, hac, hca, hbc, hcb]
        have hLnot : ¬ (R v).rel a c := by
          rw [relcmp v a c hbne]
          rcases hvin with hg | hg <;>
            simp [hbump, hvx, hg, hab, hba, hac, hca, hbc, hcb]
        have hRnot : ¬ (R' v).rel a c := by
          intro hr
          have hca' : (R' v).rel c a :=
            (hout v ((fun h => hvx (Set.mem_singleton_iff.mp h)))).1
          exact hac ((R' v).antisymm a c hr hca')
        exact iff_of_false hLnot hRnot
    have : (F R').rel a c := ((hIIA R R' a c agree).mp hac_soc.1)
    exact ⟨this, hac⟩
  ·
    have hca_soc : (F R).rel c a := by
      rcases (F R).total a c with h | h
      · exact absurd ⟨h, hac⟩ hac_soc
      · exact h
    have hcb_soc : (F R).lt c b :=
      ⟨(F R).trans c a b hca_soc hsoc_ab.1, hcb⟩
    refine ⟨G \ {x}, Set.diff_subset, hlt2,
            _hG2ne, c, b, hcb, ?_⟩
    intro R' hin hout
    have agree : ∀ v, (R v).rel c b ↔ (R' v).rel c b := by
      intro v
      by_cases hvx : v = x
      ·
        have hbne : bumpFor v c ≠ bumpFor v b := by
          simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
        have hLnot : ¬ (R v).rel c b := by
          rw [relcmp v c b hbne]
          simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
        have hRnot : ¬ (R' v).rel c b := by
          intro hr
          have hvout : v ∉ G \ {x} :=
            fun h => h.2 (Set.mem_singleton_iff.mpr hvx)
          have hbc' : (R' v).rel b c := (hout v hvout).1
          exact hcb ((R' v).antisymm c b hr hbc')
        exact iff_of_false hLnot hRnot
      · by_cases hvG : v ∈ G
        · have hvin : v ∈ G \ {x} := ⟨hvG, (fun h => hvx (Set.mem_singleton_iff.mp h))⟩
          have hbne : bumpFor v c ≠ bumpFor v b := by
            simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb]
          have hL : (R v).rel c b :=
            (relcmp v c b hbne).mpr (by
              simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb])
          have hRr : (R' v).rel c b := (hin v hvin).1
          exact iff_of_true hL hRr
        · have hbne : bumpFor v c ≠ bumpFor v b := by
            simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb]
          have hLnot : ¬ (R v).rel c b := by
            rw [relcmp v c b hbne]
            simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb]
          have hRnot : ¬ (R' v).rel c b := by
            intro hr
            have hvout : v ∉ G \ {x} := fun h => hvG h.1
            have hbc' : (R' v).rel b c := (hout v hvout).1
            exact hcb ((R' v).antisymm c b hr hbc')
          exact iff_of_false hLnot hRnot
    have : (F R').rel c b := ((hIIA R R' c b agree).mp hcb_soc.1)
    exact ⟨this, hcb⟩

theorem dictatorial_of_decisive [Fintype V] [Fintype A] (F : SWF V A)
    (hP : Pareto F) (hIIA : IIA F) (hcard : 3 ≤ Fintype.card A) :
    ∀ n : ℕ, ∀ G : Set V, G.ncard = n → G.Nonempty →
      (∀ x y : A, Decisive F G x y) → Dictatorial F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hGn hGne hGdec
    have hfin : G.Finite := G.toFinite
    have hpos : 0 < n := hGn ▸ (Set.ncard_pos hfin).mpr hGne
    rcases Nat.lt_or_ge n 2 with hlt | hge
    ·
      have hn1 : n = 1 := by omega
      rw [hn1] at hGn
      obtain ⟨d, hd⟩ := Set.ncard_eq_one.mp hGn
      refine ⟨d, dictator_of_singleton_decisive F d ?_⟩
      intro a b
      rw [← hd]; exact hGdec a b
    ·
      have hsize : 2 ≤ G.ncard := by rw [hGn]; exact hge
      obtain ⟨G', _hsub, hlt', hG'ne, a, b, hab, hG'ad⟩ :=
        decisive_contraction F hP hIIA hcard hGdec hsize
      have hG'dec : ∀ x y : A, Decisive F G' x y :=
        field_expansion F hP hIIA hcard hG'ne hab hG'ad
      exact ih G'.ncard (by rw [hGn] at hlt'; exact hlt')
        G' rfl hG'ne hG'dec

theorem arrow_impossibility
    (V A : Type u) [Fintype V] [Nonempty V] [Fintype A]
    (hcard : 3 ≤ Fintype.card A)
    (F : SWF V A) (hP : Pareto F) (hIIA : IIA F) :
    Dictatorial F := by
  refine dictatorial_of_decisive F hP hIIA hcard
    (Set.univ : Set V).ncard Set.univ rfl Set.univ_nonempty ?_
  intro x y
  exact pareto_univ_decisive F hP x y

end Arrow
