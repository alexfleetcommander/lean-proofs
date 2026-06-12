import Support.ArrowImpossibility

namespace SensParadox
open Arrow

def Decisive {V A : Type} (F : SWF V A) (i : V) (a b : A) : Prop :=
  ∀ R : Profile V A, (R i).lt a b → (F R).lt a b

def MinimalLiberalism {V : Type} (F : SWF V (Fin 4)) : Prop :=
  ∃ i j : V, i ≠ j ∧ Decisive F i 0 1 ∧ Decisive F j 2 3

def rank1 : Fin 4 → ℕ := fun a => if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 3 else 0

def rank2 : Fin 4 → ℕ := fun a => if a = 1 then 0 else if a = 2 then 1 else if a = 3 then 2 else 3

def order1 : Pref (Fin 4) where
  rel a b := rank1 a ≤ rank1 b
  refl a := le_refl _
  trans a b c hab hbc := le_trans hab hbc
  total a b := le_total _ _
  antisymm := by decide
  decRel := fun a b => Nat.decLe _ _

def order2 : Pref (Fin 4) where
  rel a b := rank2 a ≤ rank2 b
  refl a := le_refl _
  trans a b c hab hbc := le_trans hab hbc
  total a b := le_total _ _
  antisymm := by decide
  decRel := fun a b => Nat.decLe _ _

theorem sens_liberal_paradox {V : Type} (F : SWF V (Fin 4))
    (hP : Pareto F) (i j : V) (hij : i ≠ j)
    (hi : Decisive F i 0 1) (hj : Decisive F j 2 3) : False := by
  classical

  let R : Profile V (Fin 4) := fun v => if v = j then order2 else order1
  have hRi : R i = order1 := if_neg hij
  have hRj : R j = order2 := if_pos rfl

  have hyz : ∀ v, (R v).lt 1 2 := by
    intro v; show (if v = j then order2 else order1).lt 1 2
    split <;> (refine ⟨?_, ?_⟩ <;> decide)
  have hwx : ∀ v, (R v).lt 3 0 := by
    intro v; show (if v = j then order2 else order1).lt 3 0
    split <;> (refine ⟨?_, ?_⟩ <;> decide)

  have s01 : (F R).lt 0 1 := hi R (by rw [hRi]; refine ⟨?_, ?_⟩ <;> decide)
  have s23 : (F R).lt 2 3 := hj R (by rw [hRj]; refine ⟨?_, ?_⟩ <;> decide)
  have s12 : (F R).lt 1 2 := hP R 1 2 hyz
  have s30 : (F R).lt 3 0 := hP R 3 0 hwx

  have r03 : (F R).rel 0 3 :=
    (F R).trans 0 2 3 ((F R).trans 0 1 2 s01.1 s12.1) s23.1
  exact absurd ((F R).antisymm 0 3 r03 s30.1) (by decide)

theorem no_paretian_liberal {V : Type} (F : SWF V (Fin 4))
    (hP : Pareto F) (hL : MinimalLiberalism F) : False := by
  obtain ⟨i, j, hij, hi, hj⟩ := hL
  exact sens_liberal_paradox F hP i j hij hi hj

end SensParadox
