import Support.SensParadox
import Mathlib.Logic.Relation

namespace SensGeneral
open Arrow

universe u
variable {V A : Type u}

def strictPart (r : A → A → Prop) (a b : A) : Prop := r a b ∧ ¬ r b a

def Acyclic (p : A → A → Prop) : Prop := ∀ a : A, ¬ Relation.TransGen p a a

abbrev SDF (V A : Type u) := Profile V A → (A → A → Prop)

def WeakPareto (F : SDF V A) : Prop :=
  ∀ (R : Profile V A) (a b : A), (∀ v, (R v).lt a b) → strictPart (F R) a b

def Decisive (F : SDF V A) (i : V) (a b : A) : Prop :=
  ∀ R : Profile V A, (R i).lt a b → strictPart (F R) a b

def MinimalLiberalism (F : SDF V A) : Prop :=
  ∃ i j : V, i ≠ j ∧ ∃ x y z w : A,
    (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) ∧
    Decisive F i x y ∧ Decisive F j z w

def bump4 [DecidableEq A] (p q s t a : A) : ℕ :=
  if a = p then 4 else if a = q then 3 else if a = s then 2 else if a = t then 1 else 0

noncomputable def prefOfBump [Fintype A] (bump : A → ℕ) : Pref A :=
  prefFromKey (fun t => baseKey t + Fintype.card A * bump t) (baseKey_bump_injective bump)

lemma prefOfBump_lt [Fintype A] (bump : A → ℕ) {a b : A} (h : bump b < bump a) :
    (prefOfBump bump).lt a b := bumped_lt bump h

theorem sens_paretian_liberal_general [Fintype A] (F : SDF V A)
    (hAc : ∀ R : Profile V A, Acyclic (strictPart (F R)))
    (hP : WeakPareto F)
    (x y z w : A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (i j : V) (hij : i ≠ j)
    (hi : Decisive F i x y) (hj : Decisive F j z w) : False := by
  classical

  have bIw : bump4 w x y z w = 4 := by simp [bump4]
  have bIx : bump4 w x y z x = 3 := by simp [bump4, hxw]
  have bIy : bump4 w x y z y = 2 := by simp [bump4, hyw, hxy.symm]
  have bIz : bump4 w x y z z = 1 := by simp [bump4, hzw, hxz.symm, hyz.symm]
  have bJy : bump4 y z w x y = 4 := by simp [bump4]
  have bJz : bump4 y z w x z = 3 := by simp [bump4, hyz.symm]
  have bJw : bump4 y z w x w = 2 := by simp [bump4, hyw.symm, hzw.symm]
  have bJx : bump4 y z w x x = 1 := by simp [bump4, hxy, hxz, hxw]

  let R : Profile V A := fun v =>
    if v = j then prefOfBump (bump4 y z w x) else prefOfBump (bump4 w x y z)
  have hRi : R i = prefOfBump (bump4 w x y z) := if_neg hij
  have hRj : R j = prefOfBump (bump4 y z w x) := if_pos rfl

  have hyz' : ∀ v, (R v).lt y z := by
    intro v
    show (if v = j then prefOfBump (bump4 y z w x) else prefOfBump (bump4 w x y z)).lt y z
    split
    · exact prefOfBump_lt _ (by rw [bJz, bJy]; omega)
    · exact prefOfBump_lt _ (by rw [bIz, bIy]; omega)
  have hwx' : ∀ v, (R v).lt w x := by
    intro v
    show (if v = j then prefOfBump (bump4 y z w x) else prefOfBump (bump4 w x y z)).lt w x
    split
    · exact prefOfBump_lt _ (by rw [bJx, bJw]; omega)
    · exact prefOfBump_lt _ (by rw [bIx, bIw]; omega)

  have sxy : strictPart (F R) x y :=
    hi R (by rw [hRi]; exact prefOfBump_lt _ (by rw [bIy, bIx]; omega))
  have szw : strictPart (F R) z w :=
    hj R (by rw [hRj]; exact prefOfBump_lt _ (by rw [bJw, bJz]; omega))
  have syz : strictPart (F R) y z := hP R y z hyz'
  have swx : strictPart (F R) w x := hP R w x hwx'

  exact hAc R x ((((Relation.TransGen.single sxy).tail syz).tail szw).tail swx)

theorem no_paretian_liberal_general [Fintype A] (F : SDF V A)
    (hAc : ∀ R : Profile V A, Acyclic (strictPart (F R)))
    (hP : WeakPareto F) (hL : MinimalLiberalism F) : False := by
  obtain ⟨i, j, hij, x, y, z, w, ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩, hi, hj⟩ := hL
  exact sens_paretian_liberal_general F hAc hP x y z w hxy hxz hxw hyz hyw hzw i j hij hi hj

lemma strictPart_rel_eq_lt (p : Pref A) : strictPart p.rel = p.lt := by
  funext a b
  apply propext
  constructor
  · rintro ⟨hab, hnba⟩
    refine ⟨hab, fun he => hnba ?_⟩
    rw [he]
    exact p.refl b
  · rintro ⟨hab, hne⟩
    exact ⟨hab, fun hba => hne (p.antisymm a b hab hba)⟩

lemma pref_lt_acyclic (p : Pref A) : Acyclic p.lt := by
  have hlt : ∀ {a b : A}, Relation.TransGen p.lt a b → p.lt a b := by
    intro a b h
    induction h with
    | single h₁ => exact h₁
    | tail _ h₁ ih =>
        exact ⟨p.trans _ _ _ ih.1 h₁.1, fun he => h₁.2 (p.antisymm _ _ h₁.1 (he ▸ ih.1))⟩
  intro a ha
  exact p.lt_irrefl a (hlt ha)

theorem sens_liberal_paradox_of_general {V : Type} (F : SWF V (Fin 4))
    (hP : Pareto F) (i j : V) (hij : i ≠ j)
    (hi : SensParadox.Decisive F i 0 1) (hj : SensParadox.Decisive F j 2 3) : False := by
  have hAc : ∀ R : Profile V (Fin 4), Acyclic (strictPart (F R).rel) := by
    intro R
    rw [strictPart_rel_eq_lt]
    exact pref_lt_acyclic (F R)
  have hP' : WeakPareto (V := V) (A := Fin 4) (fun R => (F R).rel) := by
    intro R a b hv
    show strictPart (F R).rel a b
    rw [strictPart_rel_eq_lt]
    exact hP R a b hv
  have hi' : Decisive (V := V) (A := Fin 4) (fun R => (F R).rel) i 0 1 := by
    intro R h
    show strictPart (F R).rel 0 1
    rw [strictPart_rel_eq_lt]
    exact hi R h
  have hj' : Decisive (V := V) (A := Fin 4) (fun R => (F R).rel) j 2 3 := by
    intro R h
    show strictPart (F R).rel 2 3
    rw [strictPart_rel_eq_lt]
    exact hj R h
  exact sens_paretian_liberal_general (fun R => (F R).rel) hAc hP'
    0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    i j hij hi' hj'

theorem no_paretian_liberal_of_general {V : Type} (F : SWF V (Fin 4))
    (hP : Pareto F) (hL : SensParadox.MinimalLiberalism F) : False := by
  obtain ⟨i, j, hij, hi, hj⟩ := hL
  exact sens_liberal_paradox_of_general F hP i j hij hi hj

end SensGeneral
