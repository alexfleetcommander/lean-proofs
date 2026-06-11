import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.PushNeg
import Mathlib.Tactic.ByContra

set_option linter.unusedSectionVars false

namespace MedianVoter

universe u

structure VoterPref (X : Type u) [LinearOrder X] where

  pref      : X → X → Prop
  refl      : ∀ x, pref x x
  trans     : ∀ x y z, pref x y → pref y z → pref x z
  total     : ∀ x y, pref x y ∨ pref y x

  antisymm  : ∀ x y, pref x y → pref y x → x = y

  decPref   : DecidableRel pref

  ideal     : X

  ideal_max : ∀ x, pref ideal x

namespace VoterPref

variable {X : Type u} [LinearOrder X]

def strict (p : VoterPref X) (x y : X) : Prop :=
  p.pref x y ∧ ¬ p.pref y x

instance instDecidablePref (p : VoterPref X) (x y : X) :
    Decidable (p.pref x y) := p.decPref x y

instance instDecidableStrict (p : VoterPref X) (x y : X) :
    Decidable (p.strict x y) := by
  unfold strict; infer_instance

@[simp] lemma strict_iff {p : VoterPref X} {x y : X} :
    p.strict x y ↔ p.pref x y ∧ ¬ p.pref y x := Iff.rfl

lemma strict_imp_pref {p : VoterPref X} {x y : X}
    (h : p.strict x y) : p.pref x y := h.1

lemma strict_irrefl (p : VoterPref X) (x : X) :
    ¬ p.strict x x := fun h => h.2 (p.refl x)

lemma pref_of_not_strict {p : VoterPref X} {x y : X}
    (hxy : p.pref x y) (h : ¬ p.strict x y) : p.pref y x := by
  by_contra hc
  exact h ⟨hxy, hc⟩

lemma strict_of_not_pref {p : VoterPref X} {x y : X}
    (h : ¬ p.pref x y) : p.strict y x := by
  refine ⟨?_, h⟩
  exact (p.total x y).resolve_left h

end VoterPref

def SinglePeaked {X : Type u} [LinearOrder X]
    (p : VoterPref X) : Prop :=
  (∀ x y : X, p.ideal ≤ x → x < y → p.pref x y) ∧
  (∀ x y : X, y < x → x ≤ p.ideal → p.pref x y)

namespace SinglePeaked

variable {X : Type u} [LinearOrder X]

lemma right_strict {p : VoterPref X} (hp : SinglePeaked p)
    {x y : X} (h1 : p.ideal ≤ x) (h2 : x < y) :
    p.strict x y :=
  ⟨hp.1 x y h1 h2,
   fun hyx => absurd (p.antisymm x y (hp.1 x y h1 h2) hyx) (ne_of_lt h2)⟩

lemma left_strict {p : VoterPref X} (hp : SinglePeaked p)
    {x y : X} (h1 : y < x) (h2 : x ≤ p.ideal) :
    p.strict x y :=
  ⟨hp.2 x y h1 h2,
   fun hyx => absurd (p.antisymm x y (hp.2 x y h1 h2) hyx) (ne_of_gt h1)⟩

lemma left_voter_prefers_left_of_y
    {p : VoterPref X} (hp : SinglePeaked p)
    {m y : X} (h_id : p.ideal ≤ m) (h_my : m < y) :
    p.strict m y :=
  hp.right_strict h_id h_my

lemma right_voter_prefers_right_of_y
    {p : VoterPref X} (hp : SinglePeaked p)
    {m y : X} (h_id : m ≤ p.ideal) (h_ym : y < m) :
    p.strict m y :=
  hp.left_strict h_ym h_id

end SinglePeaked

abbrev Profile (V X : Type u) [LinearOrder X] := V → VoterPref X

variable {V X : Type u} [LinearOrder X] [Fintype V] [DecidableEq V]

def strictSupporters (Pi : Profile V X) (x y : X) : Finset V :=
  Finset.univ.filter (fun v => (Pi v).strict x y)

def MajorityBeats (Pi : Profile V X) (x y : X) : Prop :=
  2 * (strictSupporters Pi x y).card > Fintype.card V

instance instDecidableMajorityBeats (Pi : Profile V X) (x y : X) :
    Decidable (MajorityBeats Pi x y) := by
  unfold MajorityBeats; infer_instance

def CondorcetWinner (Pi : Profile V X) (x : X) : Prop :=
  ∀ y, y ≠ x → MajorityBeats Pi x y

lemma majority_of_subset_strict
    (Pi : Profile V X) (x y : X)
    (S : Finset V) (hS_sub : ∀ v ∈ S, (Pi v).strict x y)
    (hS_card : 2 * S.card > Fintype.card V) :
    MajorityBeats Pi x y := by
  have h : S ⊆ strictSupporters Pi x y := by
    intro v hv
    simp only [strictSupporters, Finset.mem_filter,
                  Finset.mem_univ, true_and]
    exact hS_sub v hv
  have : S.card ≤ (strictSupporters Pi x y).card :=
    Finset.card_le_card h
  unfold MajorityBeats
  omega

theorem median_voter_characterization
    (Pi : Profile V X)
    (hSP : ∀ v : V, SinglePeaked (Pi v))
    (m : X)
    (hL : 2 * (Finset.univ.filter
              (fun v : V => (Pi v).ideal ≤ m)).card
              > Fintype.card V)
    (hR : 2 * (Finset.univ.filter
              (fun v : V => m ≤ (Pi v).ideal)).card
              > Fintype.card V) :
    CondorcetWinner Pi m := by
  intro y hy

  rcases lt_or_gt_of_ne hy with hlt | hgt
  ·
    apply majority_of_subset_strict Pi m y
      (Finset.univ.filter (fun v : V => m ≤ (Pi v).ideal))
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ,
                    true_and] at hv
      exact (hSP v).right_voter_prefers_right_of_y hv hlt
    · exact hR
  ·
    apply majority_of_subset_strict Pi m y
      (Finset.univ.filter (fun v : V => (Pi v).ideal ≤ m))
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ,
                    true_and] at hv
      exact (hSP v).left_voter_prefers_left_of_y hv hgt
    · exact hL

theorem condorcet_winner_unique
    (Pi : Profile V X) {x y : X}
    (hx : CondorcetWinner Pi x) (hy : CondorcetWinner Pi y) : x = y := by
  by_contra hne
  have hxy : MajorityBeats Pi x y := hx y (fun h => hne h.symm)
  have hyx : MajorityBeats Pi y x := hy x hne

  have hdisj : Disjoint (strictSupporters Pi x y) (strictSupporters Pi y x) := by
    rw [Finset.disjoint_left]
    intro v hvxy hvyx
    simp only [strictSupporters, Finset.mem_filter] at hvxy hvyx
    exact hvxy.2.2 hvyx.2.1

  have hcard : (strictSupporters Pi x y).card + (strictSupporters Pi y x).card
             ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  unfold MajorityBeats at hxy hyx
  omega

section Existence

variable {V X : Type u} [LinearOrder X] [Fintype V] [DecidableEq V]

def idealMultiset (Pi : Profile V X) : Multiset X :=
  (Finset.univ : Finset V).val.map (fun v => (Pi v).ideal)

@[simp] lemma card_idealMultiset (Pi : Profile V X) :
    (idealMultiset Pi).card = Fintype.card V := by
  unfold idealMultiset
  rw [Multiset.card_map]
  rfl

def sortedIdeals (Pi : Profile V X) : List X :=
  (idealMultiset Pi).sort (· ≤ ·)

@[simp] lemma length_sortedIdeals (Pi : Profile V X) :
    (sortedIdeals Pi).length = Fintype.card V := by
  unfold sortedIdeals
  rw [Multiset.length_sort, card_idealMultiset]

lemma sortedIdeals_sorted (Pi : Profile V X) :
    (sortedIdeals Pi).Sorted (· ≤ ·) :=
  Multiset.sort_sorted _ _

def medianIdeal (Pi : Profile V X) [Nonempty V] : X :=
  (sortedIdeals Pi).get
    ⟨(Fintype.card V - 1) / 2, by
      simp only [length_sortedIdeals]
      have h : 0 < Fintype.card V := Fintype.card_pos
      omega⟩

lemma medianIdeal_mem_image (Pi : Profile V X) [Nonempty V] :
    medianIdeal Pi ∈ (idealMultiset Pi) := by
  have h_mem : medianIdeal Pi ∈ sortedIdeals Pi := by
    unfold medianIdeal
    apply List.get_mem

  have h_eq : (↑(sortedIdeals Pi) : Multiset X)
                = idealMultiset Pi :=
    Multiset.sort_eq _ _
  rw [← h_eq]
  exact Multiset.mem_coe.mpr h_mem

lemma sorted_count_le_get {l : List X} (hl : l.Sorted (· ≤ ·))
    {k : ℕ} (hk : k < l.length) :
    k + 1 ≤ (l.countP (fun x => decide (x ≤ l.get ⟨k, hk⟩))) := by

  have h_indices_le :
      ∀ i : Fin l.length, i.val ≤ k →
        l.get i ≤ l.get ⟨k, hk⟩ := by
    intro i hi

    rcases eq_or_lt_of_le hi with heq | hlt
    ·
      have : i = (⟨k, hk⟩ : Fin l.length) := Fin.ext heq
      rw [this]
    · exact hl.rel_get_of_lt (Fin.mk_lt_mk.mpr hlt)

  have h_take : (l.take (k + 1)).length = k + 1 := by
    rw [List.length_take, Nat.min_eq_left]; omega
  have h_all_le : ∀ x ∈ l.take (k + 1),
      x ≤ l.get ⟨k, hk⟩ := by
    intro x hx
    rcases List.mem_take_iff_getElem.mp hx with ⟨i, hi_lt, hi_eq⟩

    have hi_len : i < l.length :=
      lt_of_lt_of_le hi_lt (Nat.min_le_right _ _)
    have hi_le_k : i ≤ k :=
      Nat.lt_succ_iff.mp
        (lt_of_lt_of_le hi_lt (Nat.min_le_left _ _))
    have hpair : l.get ⟨i, hi_len⟩ ≤ l.get ⟨k, hk⟩ :=
      h_indices_le ⟨i, hi_len⟩ hi_le_k
    rwa [← hi_eq, List.get_eq_getElem]

  have h_all_decide :
      ∀ x ∈ l.take (k + 1),
        decide (x ≤ l.get ⟨k, hk⟩) = true := by
    intro x hx; exact decide_eq_true (h_all_le x hx)
  have h_prefix_countP :
      (l.take (k + 1)).countP
        (fun x => decide (x ≤ l.get ⟨k, hk⟩)) = k + 1 := by
    rw [List.countP_eq_length.mpr h_all_decide]; exact h_take

  have h_mono :
      (l.take (k + 1)).countP
          (fun x => decide (x ≤ l.get ⟨k, hk⟩))
        ≤ l.countP (fun x => decide (x ≤ l.get ⟨k, hk⟩)) :=
    List.Sublist.countP_le _ (List.take_sublist _ _)
  rw [← h_prefix_countP]; exact h_mono

lemma sorted_count_ge_get {l : List X} (hl : l.Sorted (· ≤ ·))
    {k : ℕ} (hk : k < l.length) :
    l.length - k ≤
      l.countP (fun x => decide (l.get ⟨k, hk⟩ ≤ x)) := by
  have h_indices_ge :
      ∀ i : Fin l.length, k ≤ i.val →
        l.get ⟨k, hk⟩ ≤ l.get i := by
    intro i hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · have : (⟨k, hk⟩ : Fin l.length) = i := Fin.ext heq
      rw [this]
    · exact hl.rel_get_of_lt (Fin.mk_lt_mk.mpr hlt)

  have h_drop : (l.drop k).length = l.length - k :=
    List.length_drop _ _
  have h_all_ge : ∀ x ∈ l.drop k,
      l.get ⟨k, hk⟩ ≤ x := by
    intro x hx
    rcases List.mem_drop_iff_getElem.mp hx with ⟨i, hi_lt, hi_eq⟩

    have hi_len : k + i < l.length := by omega
    have hk_le : k ≤ k + i := Nat.le_add_right _ _
    have hpair :
        l.get ⟨k, hk⟩ ≤ l.get ⟨k + i, hi_len⟩ :=
      h_indices_ge ⟨k + i, hi_len⟩ hk_le

    have hx_eq : l.get ⟨k + i, hi_len⟩ = x := by
      rw [List.get_eq_getElem]; exact hi_eq
    rw [← hx_eq]; exact hpair
  have h_all_decide :
      ∀ x ∈ l.drop k,
        decide (l.get ⟨k, hk⟩ ≤ x) = true := by
    intro x hx; exact decide_eq_true (h_all_ge x hx)
  have h_suffix_countP :
      (l.drop k).countP
        (fun x => decide (l.get ⟨k, hk⟩ ≤ x))
        = l.length - k := by
    rw [List.countP_eq_length.mpr h_all_decide]; exact h_drop
  have h_mono :
      (l.drop k).countP
          (fun x => decide (l.get ⟨k, hk⟩ ≤ x))
        ≤ l.countP (fun x => decide (l.get ⟨k, hk⟩ ≤ x)) :=
    List.Sublist.countP_le _ (List.drop_sublist _ _)
  rw [← h_suffix_countP]; exact h_mono

lemma countP_idealMultiset_eq_filter_card
    (Pi : Profile V X) (P : X → Prop) [DecidablePred P] :
    (idealMultiset Pi).countP P
      = (Finset.univ.filter
            (fun v : V => P ((Pi v).ideal))).card := by

  unfold idealMultiset

  rw [Multiset.countP_map]

  rw [show (Finset.univ.filter (fun v : V => P ((Pi v).ideal))).card
        = ((Finset.univ : Finset V).val.filter
              (fun a : V => P ((Pi a).ideal))).card from by
      rw [← Finset.filter_val]; rfl]

lemma countP_sortedIdeals_eq (Pi : Profile V X)
    (P : X → Prop) [DecidablePred P] :
    (sortedIdeals Pi).countP (fun x => decide (P x))
      = (idealMultiset Pi).countP P := by
  unfold sortedIdeals
  rw [← Multiset.coe_countP]
  rw [Multiset.sort_eq]

theorem exists_condorcet_winner
    [Nonempty V]
    (Pi : Profile V X)
    (hSP : ∀ v : V, SinglePeaked (Pi v))
    (hOdd : Odd (Fintype.card V)) :
    ∃ m : X, CondorcetWinner Pi m := by
  refine ⟨medianIdeal Pi, ?_⟩

  set n := Fintype.card V with hn_def
  set k := (n - 1) / 2 with hk_def
  have hn_pos : 1 ≤ n := Fintype.card_pos
  obtain ⟨j, hj⟩ := hOdd

  have hn_eq : n = 2 * j + 1 := hj
  have hk_eq : k = j := by
    show (n - 1) / 2 = j
    rw [hn_eq]; omega
  have h_half : 2 * (j + 1) > n := by omega

  set l := sortedIdeals Pi with hl_def
  have hl_sorted : l.Sorted (· ≤ ·) := sortedIdeals_sorted Pi
  have hl_len : l.length = n := length_sortedIdeals Pi
  have hk_lt : k < l.length := by rw [hl_len]; omega
  have h_le_count :
      k + 1 ≤ l.countP (fun x => decide (x ≤ medianIdeal Pi)) := by
    unfold medianIdeal
    exact sorted_count_le_get hl_sorted hk_lt
  have h_ge_count :
      l.length - k ≤
        l.countP (fun x => decide (medianIdeal Pi ≤ x)) := by
    unfold medianIdeal
    exact sorted_count_ge_get hl_sorted hk_lt

  have h_LE_count :
      j + 1 ≤
        (Finset.univ.filter
            (fun v : V => (Pi v).ideal ≤ medianIdeal Pi)).card := by
    have h_eq :
        l.countP (fun x => decide (x ≤ medianIdeal Pi))
          = (Finset.univ.filter
              (fun v : V =>
                (Pi v).ideal ≤ medianIdeal Pi)).card := by
      rw [countP_sortedIdeals_eq]
      exact countP_idealMultiset_eq_filter_card Pi _
    rw [← h_eq]; rw [hk_eq] at h_le_count; exact h_le_count
  have h_GE_count :
      n - k ≤
        (Finset.univ.filter
            (fun v : V => medianIdeal Pi ≤ (Pi v).ideal)).card := by
    have h_eq :
        l.countP (fun x => decide (medianIdeal Pi ≤ x))
          = (Finset.univ.filter
              (fun v : V =>
                medianIdeal Pi ≤ (Pi v).ideal)).card := by
      rw [countP_sortedIdeals_eq]
      exact countP_idealMultiset_eq_filter_card Pi _
    rw [← h_eq]
    rw [hl_len] at h_ge_count
    exact h_ge_count

  apply median_voter_characterization Pi hSP (medianIdeal Pi)
  ·
    have : j + 1 ≤
        (Finset.univ.filter
            (fun v : V => (Pi v).ideal ≤ medianIdeal Pi)).card :=
      h_LE_count
    omega
  ·
    have : n - k ≤
        (Finset.univ.filter
            (fun v : V => medianIdeal Pi ≤ (Pi v).ideal)).card :=
      h_GE_count
    rw [hk_eq] at this

    have : j + 1 ≤
        (Finset.univ.filter
            (fun v : V => medianIdeal Pi ≤ (Pi v).ideal)).card := by
      have hh : n - j = j + 1 := by omega
      rw [hh] at this; exact this
    omega

theorem exists_unique_condorcet_winner
    [Nonempty V]
    (Pi : Profile V X)
    (hSP : ∀ v : V, SinglePeaked (Pi v))
    (hOdd : Odd (Fintype.card V)) :
    ∃! m : X, CondorcetWinner Pi m := by
  obtain ⟨m, hm⟩ := exists_condorcet_winner Pi hSP hOdd
  exact ⟨m, hm, fun y hy => condorcet_winner_unique Pi hy hm⟩

end Existence

end MedianVoter
