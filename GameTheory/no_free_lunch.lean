import Mathlib

open scoped BigOperators

namespace NoFreeLunch

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

abbrev Hypothesis (X Y : Type*) := X → Y

abbrev Learner (X Y : Type*) := Finset X → (X → Y) → (X → Y)

def unseen (seen : Finset X) : Finset X := Finset.univ \ seen

def otsErrorCount (A : Learner X Y) (seen : Finset X) (f : X → Y) : ℕ :=
  ((unseen seen).filter (fun x => A seen f x ≠ f x)).card

def AgreeOn (seen : Finset X) (f g : X → Y) : Prop := ∀ x ∈ seen, f x = g x

def SampleOnly (A : Learner X Y) : Prop :=
  ∀ (seen : Finset X) (f g : X → Y), AgreeOn seen f g → A seen f = A seen g

omit [Fintype Y] in

theorem otsErrorCount_le_unseen (A : Learner X Y) (seen : Finset X) (f : X → Y) :
    otsErrorCount A seen f ≤ (unseen seen).card :=
  Finset.card_filter_le _ _

omit [Fintype Y] in

theorem otsErrorCount_congr (A : Learner X Y) (seen : Finset X) {f g : X → Y}
    (h : f = g) : otsErrorCount A seen f = otsErrorCount A seen g := by
  rw [h]

def totalOtsError (A : Learner X Y) (seen : Finset X) : ℕ :=
  ∑ f : X → Y, otsErrorCount A seen f

def perXmiss (A : Learner X Y) (seen : Finset X) (x : X) : ℕ :=
  (Finset.univ.filter (fun f : X → Y => A seen f x ≠ f x)).card

theorem totalOtsError_eq_sum (A : Learner X Y) (seen : Finset X) :
    totalOtsError A seen = ∑ x ∈ unseen seen, perXmiss A seen x := by
  unfold totalOtsError otsErrorCount perXmiss
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

omit [Fintype X] [Fintype Y] [DecidableEq Y] in

theorem agreeOn_update {seen : Finset X} {x : X} (hx : x ∉ seen) (f : X → Y) (v : Y) :
    AgreeOn seen f (Function.update f x v) := by
  intro s hs
  have hsx : s ≠ x := fun h => hx (h ▸ hs)
  rw [Function.update_of_ne hsx]

def perXhit (A : Learner X Y) (seen : Finset X) (x : X) : ℕ :=
  (Finset.univ.filter (fun f : X → Y => A seen f x = f x)).card

theorem perXhit_independent {A1 A2 : Learner X Y} {seen : Finset X} {x : X}
    (h1 : SampleOnly A1) (h2 : SampleOnly A2) (hx : x ∉ seen) :
    perXhit A1 seen x = perXhit A2 seen x := by
  apply Finset.card_nbij'
    (fun f => Function.update f x (A2 seen f x))
    (fun g => Function.update g x (A1 seen g x))
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Function.update_self]
    exact (congrFun (h2 seen f _ (agreeOn_update hx f _)) x).symm
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Function.update_self]
    exact (congrFun (h1 seen g _ (agreeOn_update hx g _)) x).symm
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hA1 : A1 seen (Function.update f x (A2 seen f x)) x = A1 seen f x :=
      (congrFun (h1 seen f _ (agreeOn_update hx f _)) x).symm
    rw [hA1, Function.update_idem, hf.2, Function.update_eq_self]
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hA2 : A2 seen (Function.update g x (A1 seen g x)) x = A2 seen g x :=
      (congrFun (h2 seen g _ (agreeOn_update hx g _)) x).symm
    rw [hA2, Function.update_idem, hg.2, Function.update_eq_self]

theorem perXhit_add_perXmiss (A : Learner X Y) (seen : Finset X) (x : X) :
    perXhit A seen x + perXmiss A seen x = Fintype.card (X → Y) := by
  rw [perXhit, perXmiss, ← Finset.card_univ]
  exact Finset.filter_card_add_filter_neg_card_eq_card _

theorem perXmiss_independent {A1 A2 : Learner X Y} {seen : Finset X} {x : X}
    (h1 : SampleOnly A1) (h2 : SampleOnly A2) (hx : x ∉ seen) :
    perXmiss A1 seen x = perXmiss A2 seen x := by
  have e1 := perXhit_add_perXmiss A1 seen x
  have e2 := perXhit_add_perXmiss A2 seen x
  have key := perXhit_independent h1 h2 hx
  omega

theorem totalOtsError_independent {A1 A2 : Learner X Y} (seen : Finset X)
    (h1 : SampleOnly A1) (h2 : SampleOnly A2) :
    totalOtsError A1 seen = totalOtsError A2 seen := by
  rw [totalOtsError_eq_sum, totalOtsError_eq_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxs : x ∉ seen := by
    simp only [unseen, Finset.mem_sdiff] at hx
    exact hx.2
  exact perXmiss_independent h1 h2 hxs

def constLearner (y0 : Y) : Learner X Y := fun _ _ _ => y0

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem sampleOnly_constLearner (y0 : Y) : SampleOnly (constLearner (X := X) y0) :=
  fun _ _ _ _ => rfl

def pinEquiv (y0 : Y) (x : X) : {f : X → Y // f x = y0} ≃ ({j : X // j ≠ x} → Y) where
  toFun f j := f.1 j.1
  invFun g := ⟨fun a => if h : a = x then y0 else g ⟨a, h⟩, by simp⟩
  left_inv := by
    rintro ⟨f, hf⟩; apply Subtype.ext; funext a
    by_cases h : a = x
    · subst h; simp [hf]
    · simp [h]
  right_inv := by
    intro g; funext j; simp [j.2]

theorem card_pin (y0 : Y) (x : X) :
    Fintype.card {f : X → Y // f x = y0} = Fintype.card Y ^ (Fintype.card X - 1) := by
  have hcompl : Fintype.card {j : X // j ≠ x} = Fintype.card X - 1 := by
    have h1 := Fintype.card_subtype_compl (fun j : X => j = x)
    rw [Fintype.card_subtype_eq] at h1
    exact h1
  have he : Fintype.card {f : X → Y // f x = y0} = Fintype.card ({j : X // j ≠ x} → Y) :=
    Fintype.card_congr (pinEquiv y0 x)
  rw [he, Fintype.card_fun, hcompl]

theorem perXhit_constLearner (y0 : Y) (seen : Finset X) (x : X) :
    perXhit (constLearner y0) seen x = Fintype.card Y ^ (Fintype.card X - 1) := by
  unfold perXhit
  rw [← card_pin y0 x, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr (fun f _ => by simp [constLearner, eq_comm]))

theorem perXhit_eq_pow [Nonempty Y] {A : Learner X Y} {seen : Finset X} {x : X}
    (hA : SampleOnly A) (hx : x ∉ seen) :
    perXhit A seen x = Fintype.card Y ^ (Fintype.card X - 1) := by
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  rw [perXhit_independent hA (sampleOnly_constLearner y0) hx, perXhit_constLearner]

theorem card_mul_perXhit [Nonempty Y] {A : Learner X Y} {seen : Finset X} {x : X}
    (hA : SampleOnly A) (hx : x ∉ seen) :
    Fintype.card Y * perXhit A seen x = Fintype.card (X → Y) := by
  rw [perXhit_eq_pow hA hx, Fintype.card_fun]
  have hn : Fintype.card X = (Fintype.card X - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨x⟩)).symm
  rw [hn, pow_succ]; exact (Nat.mul_comm _ _)

theorem perXmiss_eq [Nonempty Y] {A : Learner X Y} {seen : Finset X} {x : X}
    (hA : SampleOnly A) (hx : x ∉ seen) :
    perXmiss A seen x = (Fintype.card Y - 1) * Fintype.card Y ^ (Fintype.card X - 1) := by
  have hsum := perXhit_add_perXmiss A seen x
  have hcard := card_mul_perXhit hA hx
  rw [perXhit_eq_pow hA hx] at hsum hcard
  set P := Fintype.card Y ^ (Fintype.card X - 1) with hPdef
  have hc : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr (inferInstance : Nonempty Y)
  have expand : (Fintype.card Y - 1) * P + P = Fintype.card Y * P := by
    rw [Nat.sub_one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left P hc)
  omega

end NoFreeLunch
