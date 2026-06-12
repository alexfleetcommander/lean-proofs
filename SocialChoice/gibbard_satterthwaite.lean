import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Support.ArrowImpossibility

set_option linter.unusedSectionVars false

namespace GibbardSatterthwaite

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

lemma lt_irrefl (p : Pref A) (a : A) : ¬ p.lt a a := by
  rintro ⟨_, hne⟩; exact hne rfl

end Pref

abbrev Profile (V A : Type u) := V → Pref A

abbrev SCF (V A : Type u) := Profile V A → A

variable {V A : Type u} [DecidableEq V]

def StrategyProof (f : SCF V A) : Prop :=
  ∀ (R : Profile V A) (v : V) (p' : Pref A),
    ¬ (R v).lt (f (Function.update R v p')) (f R)

def Surjective' (f : SCF V A) : Prop :=
  ∀ a : A, ∃ R : Profile V A, f R = a

def Dictator (f : SCF V A) (d : V) : Prop :=
  ∀ (R : Profile V A) (a : A), (R d).rel (f R) a

def Dictatorial (f : SCF V A) : Prop :=
  ∃ d : V, Dictator f d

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

def liftBump [DecidableEq A] (R : Profile V A) (a b : A) (v : V) (x : A) : ℕ :=
  if x = a then (if (R v).rel a b then 2 else 1)
  else if x = b then (if (R v).rel a b then 1 else 2)
  else 0

noncomputable def liftPair [Fintype A] [DecidableEq A]
    (R : Profile V A) (a b : A) : Profile V A := fun v =>
  prefFromKey
    (fun x => baseKey x + Fintype.card A * liftBump R a b v x)
    (baseKey_bump_injective (liftBump R a b v))

section LiftPairLemmas

variable {V A : Type u} [Fintype A] [DecidableEq A]

theorem liftPair_lt_outside_a
    (R : Profile V A) {a b x : A} (v : V) (hxa : x ≠ a) (hxb : x ≠ b) :
    ((liftPair R a b) v).lt a x := by
  unfold liftPair
  apply bumped_lt (liftBump R a b v)
  show liftBump R a b v x < liftBump R a b v a
  unfold liftBump
  have hxa' : ¬ x = a := hxa
  have hxb' : ¬ x = b := hxb

  rw [if_neg hxa', if_neg hxb']

  rw [if_pos rfl]
  by_cases hrab : (R v).rel a b
  · rw [if_pos hrab]; omega
  · rw [if_neg hrab]; omega

theorem liftPair_lt_outside_b
    (R : Profile V A) {a b x : A} (hab : a ≠ b) (v : V)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    ((liftPair R a b) v).lt b x := by
  unfold liftPair
  apply bumped_lt (liftBump R a b v)
  show liftBump R a b v x < liftBump R a b v b
  unfold liftBump
  have hxa' : ¬ x = a := hxa
  have hxb' : ¬ x = b := hxb
  have hba : ¬ b = a := fun h => hab h.symm

  rw [if_neg hxa', if_neg hxb']

  rw [if_neg hba, if_pos rfl]

  by_cases hrab : (R v).rel a b
  · rw [if_pos hrab]; omega
  · rw [if_neg hrab]; omega

theorem liftPair_pair_matches
    (R : Profile V A) {a b : A} (hab : a ≠ b) (v : V) :
    ((liftPair R a b) v).rel a b ↔ (R v).rel a b := by
  have hba : ¬ b = a := fun h => hab h.symm
  by_cases hrab : (R v).rel a b
  · refine iff_of_true ?_ hrab
    have hlt : ((liftPair R a b) v).lt a b := by
      unfold liftPair
      apply bumped_lt (liftBump R a b v)
      show liftBump R a b v b < liftBump R a b v a
      unfold liftBump
      rw [if_neg hba, if_pos rfl, if_pos hrab]
      rw [if_pos rfl, if_pos hrab]
      omega
    exact hlt.1
  · refine iff_of_false ?_ hrab
    have hltba : ((liftPair R a b) v).lt b a := by
      unfold liftPair
      apply bumped_lt (liftBump R a b v)
      show liftBump R a b v a < liftBump R a b v b
      unfold liftBump
      rw [if_pos rfl, if_neg hrab]
      rw [if_neg hba, if_pos rfl, if_neg hrab]
      omega
    intro hrel
    have heq : a = b := (liftPair R a b v).antisymm a b hrel hltba.1
    exact hab heq

end LiftPairLemmas

theorem maskin_single_voter {f : SCF V A} (hSP : StrategyProof f)
    (R : Profile V A) (v : V) (p' : Pref A) {x : A}
    (hxR : f R = x)
    (hmono_v : ∀ y, p'.lt y x → (R v).lt y x) :
    f (Function.update R v p') = x := by
  classical
  set R' := Function.update R v p' with hR'def
  set y := f R' with hydef

  have hSP1 : ¬ (R v).lt y x := by
    have := hSP R v p'
    rw [← hR'def, hxR, ← hydef] at this
    exact this

  have hupdate : Function.update R' v (R v) = R := by
    funext w
    by_cases hwv : w = v
    · rw [hwv, Function.update_self]
    · rw [Function.update_of_ne hwv, hR'def, Function.update_of_ne hwv]

  have hR'v_eq : R' v = p' := by rw [hR'def]; exact Function.update_self v p' R
  have hSP2 : ¬ p'.lt x y := by
    have := hSP R' v (R v)
    rw [hupdate, hxR, ← hydef] at this
    rw [hR'v_eq] at this
    exact this
  by_contra hne

  rcases p'.total x y with hxy | hyx
  ·
    have hxy_ne : x ≠ y := fun he => hne he.symm
    exact hSP2 ⟨hxy, hxy_ne⟩
  ·
    have hyx_ne : y ≠ x := hne
    exact hSP1 (hmono_v y ⟨hyx, hyx_ne⟩)

theorem maskin_monotone [Fintype V] {f : SCF V A} (hSP : StrategyProof f)
    {R R' : Profile V A} {x : A} (hxR : f R = x)
    (hmono : ∀ (v : V) (y : A), (R' v).lt y x → (R v).lt y x) :
    f R' = x := by
  classical

  suffices hclaim : ∀ S : Finset V,
      f (fun w => if w ∈ S then R' w else R w) = x by
    have h_univ := hclaim Finset.univ
    have hmix_univ_eq : (fun w => if w ∈ (Finset.univ : Finset V) then R' w else R w) = R' := by
      funext w; rw [if_pos (Finset.mem_univ w)]
    rw [hmix_univ_eq] at h_univ
    exact h_univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hmix_empty_eq : (fun w => if w ∈ (∅ : Finset V) then R' w else R w) = R := by
      funext w; rw [if_neg (Finset.not_mem_empty w)]
    rw [hmix_empty_eq]; exact hxR
  | @insert v S hvS ih =>

    have hupdate :
        (fun w => if w ∈ insert v S then R' w else R w)
          = Function.update (fun w => if w ∈ S then R' w else R w) v (R' v) := by
      funext w
      by_cases hwv : w = v
      ·
        rw [hwv]
        show (if v ∈ insert v S then R' v else R v)
              = Function.update (fun w' => if w' ∈ S then R' w' else R w') v (R' v) v
        rw [Function.update_self]
        rw [if_pos (Finset.mem_insert_self v S)]
      · show (if w ∈ insert v S then R' w else R w)
              = Function.update (fun w' => if w' ∈ S then R' w' else R w') v (R' v) w
        rw [Function.update_of_ne hwv]
        show (if w ∈ insert v S then R' w else R w) = (if w ∈ S then R' w else R w)
        by_cases hwS : w ∈ S
        · have h_ins : w ∈ insert v S := Finset.mem_insert_of_mem hwS
          rw [if_pos h_ins, if_pos hwS]
        · have h_notins : w ∉ insert v S := by
            intro h
            rcases Finset.mem_insert.mp h with heq | hin
            · exact hwv heq
            · exact hwS hin
          rw [if_neg h_notins, if_neg hwS]
    rw [hupdate]

    apply maskin_single_voter hSP _ v (R' v) ih
    intro y hy

    show (if v ∈ S then R' v else R v).lt y x
    rw [if_neg hvS]
    exact hmono v y hy

theorem strategy_proof_unanimity [Fintype V] {f : SCF V A}
    (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) (a : A)
    (htop : ∀ (v : V) (x : A), x ≠ a → (R v).lt a x) : f R = a := by
  obtain ⟨R_a, hRa⟩ := hSurj a
  apply maskin_monotone hSP hRa
  intro v y hlt
  exfalso
  by_cases hya : y = a
  · rw [hya] at hlt; exact (R v).lt_irrefl a hlt
  · have hay : (R v).lt a y := htop v y hya
    exact hya ((R v).antisymm a y hay.1 hlt.1).symm

section PhaseCFoundation
variable [Fintype A] [DecidableEq A]

theorem liftBump_symmetric (R : Profile V A) (a b : A) (v : V) (x : A) :
    liftBump R b a v x = liftBump R a b v x := by
  unfold liftBump
  by_cases hxa : x = a
  ·
    rw [hxa]

    by_cases hab : a = b
    ·
      rw [hab]
    · have hba : ¬ a = b := hab
      rw [if_neg hba, if_pos rfl, if_pos rfl]

      by_cases hrel : (R v).rel a b
      ·

        have hrel_ba_neg : ¬ (R v).rel b a := by
          intro hba_rel
          exact hab ((R v).antisymm a b hrel hba_rel)
        rw [if_pos hrel, if_neg hrel_ba_neg]
      ·
        have hrel_ba : (R v).rel b a := by
          rcases (R v).total a b with h | h
          · exact absurd h hrel
          · exact h
        rw [if_neg hrel, if_pos hrel_ba]
  · by_cases hxb : x = b
    ·
      rw [hxb]
      by_cases hba : b = a
      · rw [hba]
      · have hab : ¬ b = a := hba
        rw [if_pos rfl, if_neg hba, if_pos rfl]
        by_cases hrel : (R v).rel a b
        · have hrel_ba_neg : ¬ (R v).rel b a := by
            intro hba_rel
            exact hba ((R v).antisymm b a hba_rel hrel)
          rw [if_pos hrel, if_neg hrel_ba_neg]
        · have hrel_ba : (R v).rel b a := by
            rcases (R v).total a b with h | h
            · exact absurd h hrel
            · exact h
          rw [if_neg hrel, if_pos hrel_ba]
    ·
      have hxa' : ¬ x = a := hxa
      have hxb' : ¬ x = b := hxb
      rw [if_neg hxa', if_neg hxb', if_neg hxb', if_neg hxa']

theorem liftPair_symmetric (R : Profile V A) (a b : A) :
    liftPair R b a = liftPair R a b := by
  funext v
  unfold liftPair
  congr 1
  funext x
  rw [liftBump_symmetric]

def Frel (f : SCF V A) (R : Profile V A) (a b : A) : Prop :=
  a = b ∨ (a ≠ b ∧ f (liftPair R a b) = a)

noncomputable instance Frel_decidable (f : SCF V A) (R : Profile V A) (a b : A) :
    Decidable (Frel f R a b) := by
  unfold Frel
  exact instDecidableOr

theorem Frel_refl (f : SCF V A) (R : Profile V A) (a : A) : Frel f R a a :=
  Or.inl rfl

theorem Frel_pareto [Fintype V] {f : SCF V A} (hSP : StrategyProof f)
    (hSurj : Surjective' f)
    (R : Profile V A) (a b : A)
    (hPareto : ∀ v, (R v).lt a b) :
    Frel f R a b := by
  classical

  by_cases hab : a = b
  ·
    exact Or.inl hab
  · refine Or.inr ⟨hab, ?_⟩

    apply strategy_proof_unanimity hSP hSurj (liftPair R a b) a
    intro v x hxa

    by_cases hxb : x = b
    ·
      rw [hxb]
      have hrab : (R v).rel a b := (hPareto v).1
      unfold liftPair
      apply bumped_lt (liftBump R a b v)
      show liftBump R a b v b < liftBump R a b v a
      unfold liftBump
      have hba : ¬ b = a := fun h => hab h.symm
      rw [if_neg hba, if_pos rfl, if_pos hrab]
      rw [if_pos rfl, if_pos hrab]
      omega
    ·
      exact liftPair_lt_outside_a R v hxa hxb

theorem Frel_antisymm {f : SCF V A} (R : Profile V A) (a b : A)
    (hab : Frel f R a b) (hba : Frel f R b a) : a = b := by
  rcases hab with rfl | ⟨hab_ne, hab_eq⟩
  · rfl
  rcases hba with rfl | ⟨hba_ne, hba_eq⟩
  · rfl

  rw [liftPair_symmetric] at hba_eq
  exact absurd (hab_eq.symm.trans hba_eq) hab_ne

theorem liftPair_winner_in_pair [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) {a b : A} (hab : a ≠ b) :
    f (liftPair R a b) = a ∨ f (liftPair R a b) = b := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨hne_a, hne_b⟩ := hne
  set c := f (liftPair R a b) with hc_def
  have hca : c ≠ a := by rw [hc_def]; exact hne_a
  have hcb : c ≠ b := by rw [hc_def]; exact hne_b

  set abump : A → ℕ := fun x => if x = a then 1 else 0 with habump_def

  let aPref := prefFromKey (fun x => baseKey x + Fintype.card A * abump x)
                  (baseKey_bump_injective abump)
  set R_a : Profile V A := fun _ => aPref with hR_a_def

  have hf_Ra : f R_a = a := by
    apply strategy_proof_unanimity hSP hSurj R_a a
    intro v x hxa
    show aPref.lt a x
    apply bumped_lt abump
    show (if x = a then 1 else 0) < (if a = a then 1 else 0)
    rw [if_pos rfl, if_neg hxa]
    omega

  have hf_Ra_c : f R_a = c := by
    refine maskin_monotone hSP hc_def.symm ?_
    intro v y hy

    have hy_key : baseKey c + Fintype.card A * abump c
                  < baseKey y + Fintype.card A * abump y :=
      (prefFromKey_lt _ _ y c).mp hy
    have habump_c : abump c = 0 := by
      show (if c = a then 1 else 0) = 0; rw [if_neg hca]

    by_cases hya : y = a
    ·
      rw [hya]
      apply liftPair_lt_outside_a R v hca hcb
    · by_cases hyb : y = b
      ·
        rw [hyb]
        apply liftPair_lt_outside_b R hab v hca hcb
      ·

        have habump_y : abump y = 0 := by
          show (if y = a then 1 else 0) = 0; rw [if_neg hya]
        rw [habump_c, habump_y] at hy_key
        simp at hy_key

        unfold liftPair
        rw [prefFromKey_lt]
        have hlift_c : liftBump R a b v c = 0 := by
          unfold liftBump; rw [if_neg hca, if_neg hcb]
        have hlift_y : liftBump R a b v y = 0 := by
          unfold liftBump; rw [if_neg hya, if_neg hyb]
        rw [hlift_c, hlift_y]
        simp
        exact hy_key

  rw [hf_Ra] at hf_Ra_c
  exact hca hf_Ra_c.symm

theorem Frel_total [Fintype V] {f : SCF V A}
    (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) (a b : A) :
    Frel f R a b ∨ Frel f R b a := by
  by_cases hab : a = b
  · exact Or.inl (Or.inl hab)
  · rcases liftPair_winner_in_pair hSP hSurj R hab with h | h
    ·
      exact Or.inl (Or.inr ⟨hab, h⟩)
    ·
      refine Or.inr (Or.inr ⟨fun h' => hab h'.symm, ?_⟩)
      rw [liftPair_symmetric]
      exact h

theorem liftPair_eq_of_agree (R R' : Profile V A) (a b : A)
    (hagree : ∀ v, (R v).rel a b ↔ (R' v).rel a b) :
    liftPair R a b = liftPair R' a b := by
  funext v
  unfold liftPair
  congr 1
  funext x
  congr 1
  unfold liftBump
  by_cases hrab : (R v).rel a b
  · have hrab' : (R' v).rel a b := (hagree v).mp hrab
    simp only [if_pos hrab, if_pos hrab']
  · have hrab' : ¬ (R' v).rel a b := fun h => hrab ((hagree v).mpr h)
    simp only [if_neg hrab, if_neg hrab']

theorem Frel_IIA {f : SCF V A} (R R' : Profile V A) (a b : A)
    (hagree : ∀ v, (R v).rel a b ↔ (R' v).rel a b) :
    Frel f R a b ↔ Frel f R' a b := by
  unfold Frel
  rw [liftPair_eq_of_agree R R' a b hagree]

def liftBumpTriple [DecidableEq A] (R : Profile V A) (a b c : A)
    (v : V) (x : A) : ℕ :=
  if x = a then
    1 + (if (R v).rel a b then 1 else 0) + (if (R v).rel a c then 1 else 0)
  else if x = b then
    1 + (if ¬ (R v).rel a b then 1 else 0) + (if (R v).rel b c then 1 else 0)
  else if x = c then
    1 + (if ¬ (R v).rel a c then 1 else 0) + (if ¬ (R v).rel b c then 1 else 0)
  else 0

noncomputable def liftTriple [Fintype A] [DecidableEq A]
    (R : Profile V A) (a b c : A) : Profile V A := fun v =>
  prefFromKey
    (fun x => baseKey x + Fintype.card A * liftBumpTriple R a b c v x)
    (baseKey_bump_injective (liftBumpTriple R a b c v))

theorem liftTriple_winner_in_triple [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f (liftTriple R a b c) = a ∨ f (liftTriple R a b c) = b
      ∨ f (liftTriple R a b c) = c := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨hne_a, hne_b, hne_c⟩ := hne
  set d := f (liftTriple R a b c) with hd_def
  have hda : d ≠ a := by rw [hd_def]; exact hne_a
  have hdb : d ≠ b := by rw [hd_def]; exact hne_b
  have hdc : d ≠ c := by rw [hd_def]; exact hne_c

  set abump : A → ℕ := fun x => if x = a then 1 else 0 with habump_def
  let aPref := prefFromKey (fun x => baseKey x + Fintype.card A * abump x)
                  (baseKey_bump_injective abump)
  set R_a : Profile V A := fun _ => aPref with hR_a_def

  have hf_Ra : f R_a = a := by
    apply strategy_proof_unanimity hSP hSurj R_a a
    intro v x hxa
    show aPref.lt a x
    apply bumped_lt abump
    show (if x = a then 1 else 0) < (if a = a then 1 else 0)
    rw [if_pos rfl, if_neg hxa]
    omega

  have hf_Ra_d : f R_a = d := by
    refine maskin_monotone hSP hd_def.symm ?_
    intro v y hy

    have hy_key : baseKey d + Fintype.card A * abump d
                  < baseKey y + Fintype.card A * abump y :=
      (prefFromKey_lt _ _ y d).mp hy
    have habump_d : abump d = 0 := by
      show (if d = a then 1 else 0) = 0; rw [if_neg hda]

    by_cases hya : y = a
    ·
      rw [hya]
      unfold liftTriple
      apply bumped_lt (liftBumpTriple R a b c v)
      show liftBumpTriple R a b c v d < liftBumpTriple R a b c v a
      unfold liftBumpTriple
      rw [if_neg hda, if_neg hdb, if_neg hdc]
      rw [if_pos rfl]
      split_ifs <;> omega
    · by_cases hyb : y = b
      ·
        rw [hyb]
        unfold liftTriple
        apply bumped_lt (liftBumpTriple R a b c v)
        show liftBumpTriple R a b c v d < liftBumpTriple R a b c v b
        unfold liftBumpTriple
        rw [if_neg hda, if_neg hdb, if_neg hdc]
        have hba : ¬ b = a := fun h => hab h.symm
        rw [if_neg hba, if_pos rfl]
        split_ifs <;> omega
      · by_cases hyc : y = c
        ·
          rw [hyc]
          unfold liftTriple
          apply bumped_lt (liftBumpTriple R a b c v)
          show liftBumpTriple R a b c v d < liftBumpTriple R a b c v c
          unfold liftBumpTriple
          rw [if_neg hda, if_neg hdb, if_neg hdc]
          have hca : ¬ c = a := fun h => hac h.symm
          have hcb : ¬ c = b := fun h => hbc h.symm
          rw [if_neg hca, if_neg hcb, if_pos rfl]
          split_ifs <;> omega
        ·
          have habump_y : abump y = 0 := by
            show (if y = a then 1 else 0) = 0; rw [if_neg hya]
          rw [habump_d, habump_y] at hy_key
          simp at hy_key
          unfold liftTriple
          rw [prefFromKey_lt]
          have hlift_d : liftBumpTriple R a b c v d = 0 := by
            unfold liftBumpTriple
            rw [if_neg hda, if_neg hdb, if_neg hdc]
          have hlift_y : liftBumpTriple R a b c v y = 0 := by
            unfold liftBumpTriple
            rw [if_neg hya, if_neg hyb, if_neg hyc]
          rw [hlift_d, hlift_y]
          simp
          exact hy_key
  rw [hf_Ra] at hf_Ra_d
  exact hda hf_Ra_d.symm

theorem liftTriple_above_b_supset [Fintype A] [DecidableEq A]
    (R : Profile V A) {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (v : V) (y : A)
    (hlift : ((liftPair R a b) v).lt y b) :
    ((liftTriple R a b c) v).lt y b := by

  by_cases hya : y = a
  ·

    rw [hya] at hlift ⊢
    have hrab : (R v).rel a b := by
      unfold liftPair at hlift
      have hkey : baseKey b + Fintype.card A * liftBump R a b v b
                  < baseKey a + Fintype.card A * liftBump R a b v a :=
        (prefFromKey_lt _ _ a b).mp hlift
      have hba_ne : ¬ b = a := fun h => hab h.symm
      by_cases hrab' : (R v).rel a b
      · exact hrab'
      · exfalso

        have h_a : liftBump R a b v a = 1 := by
          unfold liftBump; rw [if_pos rfl, if_neg hrab']
        have h_b : liftBump R a b v b = 2 := by
          unfold liftBump
          rw [if_neg hba_ne, if_pos rfl, if_neg hrab']
        rw [h_a, h_b] at hkey
        nlinarith [baseKey_lt a, baseKey_lt b]

    unfold liftTriple
    apply bumped_lt (liftBumpTriple R a b c v)
    show liftBumpTriple R a b c v b < liftBumpTriple R a b c v a
    unfold liftBumpTriple
    have hba_ne : ¬ b = a := fun h => hab h.symm
    rw [if_pos rfl, if_neg hba_ne, if_pos rfl, if_pos hrab]
    have hnotrab : ¬ ¬ (R v).rel a b := fun h => h hrab
    rw [if_neg hnotrab]

    by_cases hrbc : (R v).rel b c
    · have hrac : (R v).rel a c := (R v).trans a b c hrab hrbc
      rw [if_pos hrbc, if_pos hrac]
      omega
    · rw [if_neg hrbc]
      split_ifs <;> omega
  ·
    exfalso
    by_cases hyb : y = b
    · rw [hyb] at hlift; exact (liftPair R a b v).lt_irrefl b hlift
    ·
      have hkey_lt : baseKey b + Fintype.card A * liftBump R a b v b
                    < baseKey y + Fintype.card A * liftBump R a b v y := by
        unfold liftPair at hlift
        exact (prefFromKey_lt _ _ y b).mp hlift
      have hlift_y : liftBump R a b v y = 0 := by
        unfold liftBump
        rw [if_neg hya, if_neg hyb]
      rw [hlift_y] at hkey_lt

      have hlift_b_pos : 1 ≤ liftBump R a b v b := by
        unfold liftBump
        have hba_ne : ¬ b = a := fun h => hab h.symm
        rw [if_neg hba_ne, if_pos rfl]
        split_ifs <;> omega
      nlinarith [baseKey_lt y, baseKey_lt b]

theorem liftTriple_above_c_supset [Fintype A] [DecidableEq A]
    (R : Profile V A) {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : V) (y : A)
    (hlift : ((liftPair R b c) v).lt y c) :
    ((liftTriple R a b c) v).lt y c := by
  by_cases hyb : y = b
  · rw [hyb] at hlift ⊢
    have hrbc : (R v).rel b c := by
      unfold liftPair at hlift
      have hkey : baseKey c + Fintype.card A * liftBump R b c v c
                  < baseKey b + Fintype.card A * liftBump R b c v b :=
        (prefFromKey_lt _ _ b c).mp hlift
      have hcb_ne : ¬ c = b := fun h => hbc h.symm
      by_cases hrbc' : (R v).rel b c
      · exact hrbc'
      · exfalso
        have h_b : liftBump R b c v b = 1 := by
          unfold liftBump; rw [if_pos rfl, if_neg hrbc']
        have h_c : liftBump R b c v c = 2 := by
          unfold liftBump
          rw [if_neg hcb_ne, if_pos rfl, if_neg hrbc']
        rw [h_b, h_c] at hkey
        nlinarith [baseKey_lt b, baseKey_lt c]

    unfold liftTriple
    apply bumped_lt (liftBumpTriple R a b c v)
    show liftBumpTriple R a b c v c < liftBumpTriple R a b c v b
    unfold liftBumpTriple
    have hba_ne : ¬ b = a := fun h => hab h.symm
    have hca_ne : ¬ c = a := fun h => hac h.symm
    have hcb_ne : ¬ c = b := fun h => hbc h.symm
    rw [if_neg hca_ne, if_neg hcb_ne, if_pos rfl]
    rw [if_neg hba_ne, if_pos rfl]

    have hnotrbc : ¬ ¬ (R v).rel b c := fun h => h hrbc
    rw [if_pos hrbc, if_neg hnotrbc]

    by_cases hrab : (R v).rel a b
    · have hrac : (R v).rel a c := (R v).trans a b c hrab hrbc
      have hnotrab : ¬ ¬ (R v).rel a b := fun h => h hrab
      have hnotrac : ¬ ¬ (R v).rel a c := fun h => h hrac
      rw [if_neg hnotrab, if_neg hnotrac]
      omega
    · rw [if_pos hrab]
      split_ifs <;> omega
  · exfalso
    by_cases hyc : y = c
    · rw [hyc] at hlift; exact (liftPair R b c v).lt_irrefl c hlift
    · have hkey_lt : baseKey c + Fintype.card A * liftBump R b c v c
                    < baseKey y + Fintype.card A * liftBump R b c v y := by
        unfold liftPair at hlift
        exact (prefFromKey_lt _ _ y c).mp hlift
      have hlift_y : liftBump R b c v y = 0 := by
        unfold liftBump
        rw [if_neg hyb, if_neg hyc]
      rw [hlift_y] at hkey_lt
      have hlift_c_pos : 1 ≤ liftBump R b c v c := by
        unfold liftBump
        have hcb_ne : ¬ c = b := fun h => hbc h.symm
        rw [if_neg hcb_ne, if_pos rfl]
        split_ifs <;> omega
      nlinarith [baseKey_lt y, baseKey_lt c]

theorem liftTriple_above_a_supset [Fintype A] [DecidableEq A]
    (R : Profile V A) {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : V) (y : A)
    (hlift : ((liftPair R a c) v).lt y a) :
    ((liftTriple R a b c) v).lt y a := by
  by_cases hyc : y = c
  · rw [hyc] at hlift ⊢

    have hnotrac : ¬ (R v).rel a c := by
      unfold liftPair at hlift
      have hkey : baseKey a + Fintype.card A * liftBump R a c v a
                  < baseKey c + Fintype.card A * liftBump R a c v c :=
        (prefFromKey_lt _ _ c a).mp hlift
      have hca_ne : ¬ c = a := fun h => hac h.symm
      by_cases hrac' : (R v).rel a c
      · exfalso

        have h_a : liftBump R a c v a = 2 := by
          unfold liftBump; rw [if_pos rfl, if_pos hrac']
        have h_c : liftBump R a c v c = 1 := by
          unfold liftBump
          rw [if_neg hca_ne, if_pos rfl, if_pos hrac']
        rw [h_a, h_c] at hkey
        nlinarith [baseKey_lt a, baseKey_lt c]
      · exact hrac'

    unfold liftTriple
    apply bumped_lt (liftBumpTriple R a b c v)
    show liftBumpTriple R a b c v a < liftBumpTriple R a b c v c
    unfold liftBumpTriple
    have hca_ne : ¬ c = a := fun h => hac h.symm
    have hcb_ne : ¬ c = b := fun h => hbc h.symm
    rw [if_pos rfl]
    rw [if_neg hca_ne, if_neg hcb_ne, if_pos rfl]
    rw [if_neg hnotrac]
    have hnotnotrac : ¬ ¬ ¬ (R v).rel a c := fun h => h hnotrac

    have hrac_neg : ¬ (R v).rel a c := hnotrac
    rw [if_pos hrac_neg]

    by_cases hrab : (R v).rel a b
    ·
      have hrca : (R v).rel c a := by
        rcases (R v).total a c with h | h
        · exact absurd h hnotrac
        · exact h
      have hrcb : (R v).rel c b := (R v).trans c a b hrca hrab
      have hnotrbc : ¬ (R v).rel b c := by
        intro hbcr
        exact hbc ((R v).antisymm b c hbcr hrcb)
      rw [if_pos hrab, if_pos hnotrbc]
      omega
    · rw [if_neg hrab]
      split_ifs <;> omega
  ·
    exfalso
    by_cases hya : y = a
    · rw [hya] at hlift; exact (liftPair R a c v).lt_irrefl a hlift
    ·
      have hkey_lt : baseKey a + Fintype.card A * liftBump R a c v a
                    < baseKey y + Fintype.card A * liftBump R a c v y := by
        unfold liftPair at hlift
        exact (prefFromKey_lt _ _ y a).mp hlift
      have hlift_y : liftBump R a c v y = 0 := by
        unfold liftBump
        rw [if_neg hya, if_neg hyc]
      rw [hlift_y] at hkey_lt
      have hlift_a_pos : 1 ≤ liftBump R a c v a := by
        unfold liftBump
        rw [if_pos rfl]
        split_ifs <;> omega
      nlinarith [baseKey_lt y, baseKey_lt a]

theorem Frel_trans [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    {R : Profile V A} {a b c : A}
    (hab : Frel f R a b) (hbc : Frel f R b c) : Frel f R a c := by
  rcases hab with rfl | ⟨hab_ne, hab_eq⟩
  · exact hbc
  rcases hbc with rfl | ⟨hbc_ne, hbc_eq⟩
  · exact Or.inr ⟨hab_ne, hab_eq⟩
  by_cases hac : a = c
  · rw [hac]; exact Or.inl rfl
  refine Or.inr ⟨hac, ?_⟩

  have hT_winner :=
    liftTriple_winner_in_triple hSP hSurj R hab_ne hac hbc_ne

  have hT_ne_b : f (liftTriple R a b c) ≠ b := by
    intro hfTb
    have hMaskin : f (liftPair R a b) = b :=
      maskin_monotone hSP hfTb
        (fun v y hy => liftTriple_above_b_supset R hab_ne hbc_ne v y hy)
    exact hab_ne (hab_eq.symm.trans hMaskin)

  have hT_ne_c : f (liftTriple R a b c) ≠ c := by
    intro hfTc
    have hMaskin : f (liftPair R b c) = c :=
      maskin_monotone hSP hfTc
        (fun v y hy => liftTriple_above_c_supset R hab_ne hac hbc_ne v y hy)
    exact hbc_ne (hbc_eq.symm.trans hMaskin)

  have hT_eq_a : f (liftTriple R a b c) = a := by
    rcases hT_winner with h | h | h
    · exact h
    · exact absurd h hT_ne_b
    · exact absurd h hT_ne_c

  exact maskin_monotone hSP hT_eq_a
    (fun v y hy => liftTriple_above_a_supset R hab_ne hac hbc_ne v y hy)

end PhaseCFoundation

def prefFromArrow {A : Type u} (p : Arrow.Pref A) : Pref A :=
  { rel := p.rel, refl := p.refl, trans := p.trans,
    total := p.total, antisymm := p.antisymm, decRel := p.decRel }

def profileFromArrow {V A : Type u} (R : Arrow.Profile V A) : Profile V A :=
  fun v => prefFromArrow (R v)

def prefToArrow {A : Type u} (p : Pref A) : Arrow.Pref A :=
  { rel := p.rel, refl := p.refl, trans := p.trans,
    total := p.total, antisymm := p.antisymm, decRel := p.decRel }

theorem prefFromArrow_prefToArrow {A : Type u} (p : Pref A) :
    prefFromArrow (prefToArrow p) = p := by
  cases p
  rfl

theorem profileFromArrow_toArrow {V A : Type u} (R : Profile V A) :
    profileFromArrow (fun v => prefToArrow (R v)) = R := by
  funext v
  exact prefFromArrow_prefToArrow (R v)

noncomputable def F [Fintype V] [Fintype A] [DecidableEq A]
    (f : SCF V A) (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Arrow.SWF V A := fun ArrowR =>
  let R : Profile V A := profileFromArrow ArrowR
  prefToArrow
    { rel := Frel f R
      refl := Frel_refl f R
      trans := fun a b c hab hbc => Frel_trans hSP hSurj hab hbc
      total := Frel_total hSP hSurj R
      antisymm := fun a b hab hba => Frel_antisymm R a b hab hba
      decRel := fun a b => Frel_decidable f R a b }

theorem F_pareto [Fintype V] [Fintype A] [DecidableEq A] [Nonempty V]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Arrow.Pareto (F f hSP hSurj) := by
  intro ArrowR a b hlt
  let R : Profile V A := profileFromArrow ArrowR
  have hpareto : ∀ v, (R v).lt a b := fun v => hlt v
  have hFrel : Frel f R a b := Frel_pareto hSP hSurj R a b hpareto
  refine ⟨hFrel, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  exact (hlt v).2

theorem F_iia [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Arrow.IIA (F f hSP hSurj) := by
  intro ArrowR ArrowR' a b hagree
  let R : Profile V A := profileFromArrow ArrowR
  let R' : Profile V A := profileFromArrow ArrowR'
  exact Frel_IIA R R' a b (fun v => hagree v)

theorem dictator_transfer [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    {d : V}
    (hd : Arrow.Dictator (F f hSP hSurj) d) :
    Dictator f d := by
  intro R a
  by_contra hne

  have hltAd : (R d).lt a (f R) := by
    refine ⟨?_, ?_⟩
    · rcases (R d).total (f R) a with h | h
      · exact absurd h hne
      · exact h
    · intro heq
      apply hne
      rw [heq]
      exact (R d).refl (f R)

  let ArrowR : Arrow.Profile V A := fun v => prefToArrow (R v)

  have hArrowLt : (ArrowR d).lt a (f R) :=
    ⟨hltAd.1, hltAd.2⟩

  have hFlt : (F f hSP hSurj ArrowR).lt a (f R) :=
    hd ArrowR a (f R) hArrowLt

  have hRrec : profileFromArrow ArrowR = R :=
    profileFromArrow_toArrow R
  have hFrel : Frel f R a (f R) := by

    have step : Frel f (profileFromArrow ArrowR) a (f R) := hFlt.1
    rw [hRrec] at step
    exact step
  have hane : a ≠ f R := hFlt.2
  rcases hFrel with hae | ⟨_, hflift⟩
  · exact hane hae

  have hMaskin : f (liftPair R a (f R)) = f R := by
    refine maskin_monotone hSP rfl ?_
    intro v y hy

    by_cases hya : y = a
    · rw [hya] at hy ⊢

      have hrel : (R v).rel a (f R) :=
        (liftPair_pair_matches R hane v).mp hy.1
      exact ⟨hrel, hane⟩
    · exfalso
      by_cases hyf : y = f R
      · rw [hyf] at hy; exact (liftPair R a (f R) v).lt_irrefl (f R) hy
      ·
        have hkey : baseKey (f R) + Fintype.card A * liftBump R a (f R) v (f R)
                    < baseKey y + Fintype.card A * liftBump R a (f R) v y := by
          unfold liftPair at hy
          exact (prefFromKey_lt _ _ y (f R)).mp hy
        have hlift_y : liftBump R a (f R) v y = 0 := by
          unfold liftBump
          rw [if_neg hya, if_neg hyf]
        rw [hlift_y] at hkey
        have hlift_fR_pos : 1 ≤ liftBump R a (f R) v (f R) := by
          unfold liftBump
          have hfR_a : ¬ (f R) = a := fun h => hane h.symm
          rw [if_neg hfR_a, if_pos rfl]
          split_ifs <;> omega
        nlinarith [baseKey_lt y, baseKey_lt (f R)]

  rw [hflift] at hMaskin
  exact hane hMaskin

theorem gibbard_satterthwaite
    {V A : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A]
    (hcard : 3 ≤ Fintype.card A)
    (f : SCF V A) (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Dictatorial f := by
  classical
  have hF_dict : Arrow.Dictatorial (F f hSP hSurj) :=
    Arrow.arrow_impossibility V A hcard (F f hSP hSurj)
      (F_pareto hSP hSurj) (F_iia hSP hSurj)
  obtain ⟨d, hd⟩ := hF_dict
  exact ⟨d, dictator_transfer hSP hSurj hd⟩

section ConstantSCF

variable (a₀ : A)

def constSCF : SCF V A := fun _ => a₀

theorem constSCF_strategyProof :
    StrategyProof (V := V) (constSCF a₀) := by
  intro R v p'

  show ¬ (R v).lt (constSCF a₀ (Function.update R v p'))
        (constSCF a₀ R)
  simp only [constSCF]
  exact (R v).lt_irrefl a₀

theorem constSCF_not_surjective
    [Nonempty V]
    {a₁ : A} (hne : a₁ ≠ a₀) :
    ¬ Surjective' (V := V) (constSCF a₀) := by
  intro hsurj
  obtain ⟨R, hR⟩ := hsurj a₁

  simp only [constSCF] at hR
  exact hne hR.symm

end ConstantSCF

section BoolInstance

example :
    StrategyProof (V := Fin 3) (constSCF (true : Bool))
    ∧ ¬ Surjective' (V := Fin 3) (constSCF (true : Bool)) :=
  ⟨constSCF_strategyProof (V := Fin 3) true,
    constSCF_not_surjective (V := Fin 3) true
      (a₁ := false) (by decide)⟩

end BoolInstance

end GibbardSatterthwaite
