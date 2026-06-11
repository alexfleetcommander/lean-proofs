import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Function.Basic

set_option linter.unusedSectionVars false

namespace RevelationPrinciple

universe u

structure Mechanism {n : ℕ} (M : Fin n → Type u) (O : Type u) where
  g : (∀ i, M i) → O

abbrev Strategy (T M : Type u) := T → M

abbrev Utility (T : Type u) (O : Type u) := T → O → ℚ

def setMsg {n : ℕ} {M : Fin n → Type u}
    (i : Fin n) (v : M i) (m_others : ∀ j, M j) :
    ∀ j, M j :=
  fun j => if h : j = i then h ▸ v else m_others j

@[simp] lemma setMsg_self {n : ℕ} {M : Fin n → Type u}
    (i : Fin n) (v : M i) (m_others : ∀ j, M j) :
    setMsg i v m_others i = v := by
  unfold setMsg
  simp

@[simp] lemma setMsg_other {n : ℕ} {M : Fin n → Type u}
    {i j : Fin n} (h : j ≠ i)
    (v : M i) (m_others : ∀ k, M k) :
    setMsg i v m_others j = m_others j := by
  unfold setMsg
  simp [h]

def DominantStrategy
    {n : ℕ} {T M : Fin n → Type u} {O : Type u}
    (mech : Mechanism M O)
    (u : ∀ i, Utility (T i) O)
    (σ : ∀ i, Strategy (T i) (M i)) : Prop :=
  ∀ (i : Fin n) (t : T i) (m' : M i)
    (m_others : ∀ j, M j),
    u i t (mech.g (setMsg i m' m_others))
      ≤ u i t (mech.g (setMsg i (σ i t) m_others))

abbrev DirectMechanism {n : ℕ} (T : Fin n → Type u)
    (O : Type u) := Mechanism T O

def truthful {n : ℕ} (T : Fin n → Type u) :
    ∀ i, Strategy (T i) (T i) :=
  fun _ t => t

def directRevelation
    {n : ℕ} {T M : Fin n → Type u} {O : Type u}
    (mech : Mechanism M O)
    (σ : ∀ i, Strategy (T i) (M i)) :
    DirectMechanism T O where
  g := fun ts => mech.g (fun i => σ i (ts i))

lemma map_setMsg
    {n : ℕ} {T M : Fin n → Type u}
    (σ : ∀ i, Strategy (T i) (M i))
    (i : Fin n) (t' : T i) (t_others : ∀ j, T j) :
    (fun j => σ j (setMsg i t' t_others j))
      = setMsg i (σ i t') (fun j => σ j (t_others j)) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [setMsg, h]

theorem revelation_principle_DS
    {n : ℕ} {T M : Fin n → Type u} {O : Type u}
    (mech : Mechanism M O)
    (u : ∀ i, Utility (T i) O)
    (σ : ∀ i, Strategy (T i) (M i))
    (hσ : DominantStrategy mech u σ) :
    DominantStrategy (directRevelation mech σ) u (truthful T)
    ∧ ∀ ts : ∀ i, T i,
        (directRevelation mech σ).g ts
          = mech.g (fun i => σ i (ts i)) := by
  refine ⟨?_, ?_⟩
  ·
    intro i t t' t_others

    unfold directRevelation truthful
    show u i t (mech.g (fun j => σ j (setMsg i t' t_others j)))
        ≤ u i t (mech.g (fun j => σ j (setMsg i t t_others j)))
    rw [map_setMsg σ i t' t_others,
        map_setMsg σ i t  t_others]
    exact hσ i t (σ i t') (fun j => σ j (t_others j))
  ·
    intro ts
    rfl

section ToyExample

private abbrev T_ex : Fin 2 → Type := fun _ => Bool
private abbrev M_ex : Fin 2 → Type := fun _ => Unit
private abbrev O_ex : Type := Bool

private def mech_ex : Mechanism M_ex O_ex where
  g := fun _ => true

private def u_ex : ∀ i, Utility (T_ex i) O_ex :=
  fun _ _ _ => 0

private def σ_ex : ∀ i, Strategy (T_ex i) (M_ex i) :=
  fun _ _ => ()

example : DominantStrategy mech_ex u_ex σ_ex := by
  intro i t m' m_others

  rfl

example :
    DominantStrategy
        (directRevelation mech_ex σ_ex) u_ex (truthful T_ex)
    ∧ ∀ ts, (directRevelation mech_ex σ_ex).g ts
            = mech_ex.g (fun i => σ_ex i (ts i)) :=
  revelation_principle_DS mech_ex u_ex σ_ex (by
    intro i t m' m_others; rfl)

end ToyExample

end RevelationPrinciple
