import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

namespace Mays

open Finset BigOperators

variable {n : ℕ}

abbrev Ballot : Type := { v : ℤ // v = -1 ∨ v = 1 }

abbrev Decision : Type := { v : ℤ // v = -1 ∨ v = 0 ∨ v = 1 }

abbrev ProfileR (n : ℕ) := Fin n → Ballot

abbrev SCFR (n : ℕ) := ProfileR n → Decision

def majorityR (v : ProfileR n) : Decision :=
  let s : ℤ := ∑ i, (v i).val
  if hpos : s > 0 then
    ⟨1, Or.inr (Or.inr rfl)⟩
  else if hzero : s = 0 then
    ⟨0, Or.inr (Or.inl rfl)⟩
  else
    ⟨-1, Or.inl rfl⟩

def AnonymousR (f : SCFR n) : Prop :=
  ∀ (v : ProfileR n) (σ : Equiv.Perm (Fin n)),
    f (fun i => v (σ i)) = f v

def Ballot.neg (b : Ballot) : Ballot :=
  ⟨-b.val, by
    rcases b.property with h | h
    · right; omega
    · left; omega⟩

def Decision.neg (d : Decision) : Decision :=
  ⟨-d.val, by
    rcases d.property with h | h | h
    · right; right; omega
    · right; left; omega
    · left; omega⟩

def NeutralR (f : SCFR n) : Prop :=
  ∀ v : ProfileR n, f (fun i => Ballot.neg (v i)) = Decision.neg (f v)

def PositivelyResponsive (f : SCFR n) : Prop :=
  ∀ v v' : ProfileR n,
    (∀ i, (v i).val ≤ (v' i).val) →
    v ≠ v' →
    (0 : ℤ) ≤ (f v).val →
    (f v').val = 1

def count_plus (v : ProfileR n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => (v i).val = 1)).card

lemma count_plus_le_n (v : ProfileR n) : count_plus v ≤ n := by
  unfold count_plus
  calc _ ≤ Finset.univ.card := Finset.card_le_univ _
    _  = n                  := by rw [Finset.card_univ, Fintype.card_fin]

lemma Ballot.val_eq_one_or_neg_one (b : Ballot) : b.val = 1 ∨ b.val = -1 := by
  rcases b.property with h | h
  · exact Or.inr h
  · exact Or.inl h

def witnessProfile (n : ℕ) (k : ℕ) : ProfileR n :=
  fun i => if i.val < k then ⟨1, Or.inr rfl⟩ else ⟨-1, Or.inl rfl⟩

lemma count_plus_witnessProfile (k : ℕ) (hk : k ≤ n) :
    count_plus (witnessProfile n k) = k := by
  unfold count_plus witnessProfile
  have hfilter_eq :
      (Finset.univ.filter (fun i : Fin n =>
          ((if i.val < k then (⟨1, Or.inr rfl⟩ : Ballot) else ⟨-1, Or.inl rfl⟩) :
            Ballot).val = 1))
      = Finset.univ.filter (fun i : Fin n => i.val < k) := by
    apply Finset.filter_congr
    intro i _
    by_cases h : i.val < k
    · simp [h]
    · simp [h]
  rw [hfilter_eq]

  have hcard : (Finset.univ.filter (fun i : Fin n => i.val < k)).card
              = (Finset.range k).card := by
    apply Finset.card_bij (fun (i : Fin n) _ => i.val)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i _ j _ heq
      exact Fin.ext heq
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨⟨m, Nat.lt_of_lt_of_le hm hk⟩, ?_, rfl⟩
      simp [Finset.mem_filter, hm]
  rw [hcard, Finset.card_range]

theorem anon_implies_count_dep
    {f : SCFR n} (hf : AnonymousR f)
    (v v' : ProfileR n) (h : count_plus v = count_plus v') :
    f v = f v' := by
  classical

  let p  : Fin n → Prop := fun i => (v i).val = 1
  let p' : Fin n → Prop := fun i => (v' i).val = 1

  have hcard1 : Fintype.card {i // p' i} = Fintype.card {i // p i} := by
    show Fintype.card {i : Fin n // (v' i).val = 1}
       = Fintype.card {i : Fin n // (v i).val = 1}
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm

  let e1 : {i // p' i} ≃ {i // p i} := Fintype.equivOfCardEq hcard1

  have hcard0 : Fintype.card {i // ¬p' i} = Fintype.card {i // ¬p i} := by
    have ht1 : Fintype.card {i : Fin n // ¬p i}
             = Fintype.card (Fin n) - Fintype.card {i // p i} :=
      Fintype.card_subtype_compl p
    have ht2 : Fintype.card {i : Fin n // ¬p' i}
             = Fintype.card (Fin n) - Fintype.card {i // p' i} :=
      Fintype.card_subtype_compl p'
    rw [ht1, ht2, hcard1]

  let e2 : {i // ¬p' i} ≃ {i // ¬p i} := Fintype.equivOfCardEq hcard0

  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl p').symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl p))

  have hpoint : ∀ i, v (σ i) = v' i := by
    intro i
    apply Subtype.ext
    by_cases hi : p' i
    ·
      have hσval : σ i = ((e1 ⟨i, hi⟩ : {j // p j}) : Fin n) := by
        show Equiv.sumCompl p ((e1.sumCongr e2) ((Equiv.sumCompl p').symm i)) = _
        rw [Equiv.sumCompl_apply_symm_of_pos p' i hi]
        rfl
      rw [hσval]
      have hpσ : (v ((e1 ⟨i, hi⟩ : {j // p j}) : Fin n)).val = 1 :=
        (e1 ⟨i, hi⟩).property
      rw [hpσ]
      exact hi.symm
    ·
      have hσval : σ i = ((e2 ⟨i, hi⟩ : {j // ¬p j}) : Fin n) := by
        show Equiv.sumCompl p ((e1.sumCongr e2) ((Equiv.sumCompl p').symm i)) = _
        rw [Equiv.sumCompl_apply_symm_of_neg p' i hi]
        rfl
      rw [hσval]
      have hpσ : ¬(v ((e2 ⟨i, hi⟩ : {j // ¬p j}) : Fin n)).val = 1 :=
        (e2 ⟨i, hi⟩).property
      have hv_neg : (v ((e2 ⟨i, hi⟩ : {j // ¬p j}) : Fin n)).val = -1 := by
        rcases Ballot.val_eq_one_or_neg_one
            (v ((e2 ⟨i, hi⟩ : {j // ¬p j}) : Fin n)) with h1 | h1
        · exact absurd h1 hpσ
        · exact h1
      have hv'_neg : (v' i).val = -1 := by
        rcases Ballot.val_eq_one_or_neg_one (v' i) with h1 | h1
        · exact absurd h1 hi
        · exact h1
      rw [hv_neg, hv'_neg]

  have hcomp : v' = (fun i => v (σ i)) := funext (fun i => (hpoint i).symm)
  rw [hcomp]
  exact (hf v σ).symm

def g (f : SCFR n) (k : ℕ) : Decision := f (witnessProfile n k)

@[simp] lemma Ballot.neg_neg (b : Ballot) : Ballot.neg (Ballot.neg b) = b := by
  apply Subtype.ext
  show -(-b.val) = b.val
  omega

@[simp] lemma Decision.neg_neg (d : Decision) : Decision.neg (Decision.neg d) = d := by
  apply Subtype.ext
  show -(-d.val) = d.val
  omega

lemma Decision.val_neg (d : Decision) : (Decision.neg d).val = -d.val := rfl

lemma count_plus_neg_add (v : ProfileR n) :
    count_plus (fun i => Ballot.neg (v i)) + count_plus v = n := by
  classical
  unfold count_plus
  rw [← Finset.card_union_of_disjoint]
  · have h_eq_univ :
        (Finset.univ.filter (fun i : Fin n => (Ballot.neg (v i)).val = 1))
        ∪ (Finset.univ.filter (fun i : Fin n => (v i).val = 1))
        = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      show (Ballot.neg (v i)).val = 1 ∨ (v i).val = 1
      have hneg_val : (Ballot.neg (v i)).val = -(v i).val := rfl
      rw [hneg_val]
      rcases Ballot.val_eq_one_or_neg_one (v i) with h | h
      · right; exact h
      · left; omega
    rw [h_eq_univ, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]
    intro i _ hneg hpos

    have h_neg_val : -(v i).val = 1 := hneg
    omega

lemma count_plus_neg (v : ProfileR n) :
    count_plus (fun i => Ballot.neg (v i)) = n - count_plus v := by
  have h := count_plus_neg_add v
  have h2 := count_plus_le_n v
  omega

theorem f_eq_g {f : SCFR n} (hf : AnonymousR f) (v : ProfileR n) :
    f v = g f (count_plus v) := by
  unfold g
  apply anon_implies_count_dep hf
  rw [count_plus_witnessProfile (count_plus v) (count_plus_le_n v)]

theorem g_neutral {f : SCFR n} (hf_anon : AnonymousR f) (hf_neut : NeutralR f)
    (k : ℕ) (hk : k ≤ n) :
    g f k = Decision.neg (g f (n - k)) := by

  unfold g
  have hneut : f (fun i => Ballot.neg (witnessProfile n k i))
             = Decision.neg (f (witnessProfile n k)) := hf_neut _
  have hanon : f (fun i => Ballot.neg (witnessProfile n k i))
             = g f (n - k) := by
    rw [f_eq_g hf_anon, count_plus_neg, count_plus_witnessProfile k hk]

  unfold g at hanon
  rw [hanon] at hneut

  have := congrArg Decision.neg hneut
  simp [Decision.neg_neg] at this
  exact this.symm

lemma witnessProfile_le_succ (N k : ℕ) :
    ∀ i : Fin N, (witnessProfile N k i).val ≤ (witnessProfile N (k+1) i).val := by
  intro i
  unfold witnessProfile
  by_cases h1 : i.val < k
  · have h2 : i.val < k + 1 := by omega
    simp [h1, h2]
  · by_cases h2 : i.val < k + 1
    · simp [h1, h2]
    · simp [h1, h2]

lemma witnessProfile_ne_succ {N k : ℕ} (hk : k < N) :
    witnessProfile N k ≠ witnessProfile N (k+1) := by
  intro h
  have hpoint := congrFun h ⟨k, hk⟩
  unfold witnessProfile at hpoint
  have hlt1 : ¬(⟨k, hk⟩ : Fin N).val < k := by simp
  have hlt2 : (⟨k, hk⟩ : Fin N).val < k + 1 := by simp
  rw [if_neg hlt1, if_pos hlt2] at hpoint
  have := congrArg Subtype.val hpoint
  norm_num at this

theorem g_pr_step {f : SCFR n} (hf_pr : PositivelyResponsive f)
    (k : ℕ) (hk : k < n) (hge : (0 : ℤ) ≤ (g f k).val) :
    (g f (k+1)).val = 1 := by
  unfold g
  unfold g at hge
  exact hf_pr (witnessProfile n k) (witnessProfile n (k+1))
    (witnessProfile_le_succ (N := n) k) (witnessProfile_ne_succ (N := n) hk) hge

theorem g_step_out_of_zero {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f)
    (m : ℕ) (hn : n = 2 * m + 1) :
    (g f (m + 1)).val = 1 := by

  have hm_lt_n : m < n := by omega
  have hmplus_le_n : m + 1 ≤ n := by omega
  have hbm : g f m = Decision.neg (g f (n - m)) :=
    g_neutral hf_anon hf_neut m (by omega)

  have hnm : n - m = m + 1 := by omega
  rw [hnm] at hbm

  have hbm_val : (g f m).val = -(g f (m+1)).val := by
    rw [hbm]; rfl

  rcases (g f m).property with hm1 | hm0 | hm1
  ·
    omega
  ·
    have hge : (0 : ℤ) ≤ (g f m).val := by rw [hm0]
    exact g_pr_step hf_pr m hm_lt_n hge
  ·
    have hge : (0 : ℤ) ≤ (g f m).val := by rw [hm1]; norm_num
    have hpr := g_pr_step hf_pr m hm_lt_n hge

    rw [hpr] at hbm_val
    rw [hm1] at hbm_val
    norm_num at hbm_val

theorem g_one_propagate {f : SCFR n}
    (hf_pr : PositivelyResponsive f)
    (k0 : ℕ) (hk0 : (g f k0).val = 1) :
    ∀ k : ℕ, k0 ≤ k → k ≤ n → (g f k).val = 1 := by
  intro k hk0_le hk_le
  induction k with
  | zero =>
    have hk0_eq : k0 = 0 := Nat.le_zero.mp hk0_le
    rw [← hk0_eq]; exact hk0
  | succ k ih =>
    by_cases h : k0 ≤ k
    ·
      have hk_lt : k < n := by omega
      have hgk : (g f k).val = 1 := ih h (by omega)
      have hge : (0 : ℤ) ≤ (g f k).val := by rw [hgk]; norm_num
      exact g_pr_step hf_pr k hk_lt hge
    ·
      have : k0 = k + 1 := by omega
      rw [← this]; exact hk0

theorem g_neg_one_propagate {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f)
    (m : ℕ) (hn : n = 2 * m + 1)
    (k : ℕ) (hk_le_m : k ≤ m) :
    (g f k).val = -1 := by

  have hk_le_n : k ≤ n := by omega
  have hbk : g f k = Decision.neg (g f (n - k)) :=
    g_neutral hf_anon hf_neut k hk_le_n
  have hnk_ge : m + 1 ≤ n - k := by omega
  have hnk_le : n - k ≤ n := by omega
  have hgm1 : (g f (m+1)).val = 1 := g_step_out_of_zero hf_anon hf_neut hf_pr m hn
  have hgnk : (g f (n - k)).val = 1 :=
    g_one_propagate hf_pr (m+1) hgm1 (n - k) hnk_ge hnk_le
  rw [hbk]
  show -(g f (n - k)).val = -1
  rw [hgnk]

theorem g_eq_sign {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f)
    (m : ℕ) (hn : n = 2 * m + 1)
    (k : ℕ) (hk : k ≤ n) :
    (g f k).val = Int.sign (2 * (k : ℤ) - n) := by
  by_cases h : k ≤ m
  ·
    rw [g_neg_one_propagate hf_anon hf_neut hf_pr m hn k h]
    have : 2 * (k : ℤ) - n < 0 := by
      have : (n : ℤ) = 2 * m + 1 := by exact_mod_cast hn
      rw [this]; linarith
    rw [Int.sign_eq_neg_one_of_neg this]
  ·
    push_neg at h
    have hk_ge : m + 1 ≤ k := h
    have hgm1 : (g f (m+1)).val = 1 := g_step_out_of_zero hf_anon hf_neut hf_pr m hn
    rw [g_one_propagate hf_pr (m+1) hgm1 k hk_ge hk]
    have : 0 < 2 * (k : ℤ) - n := by
      have : (n : ℤ) = 2 * m + 1 := by exact_mod_cast hn
      rw [this]; linarith
    rw [Int.sign_eq_one_of_pos this]

theorem g_midpoint_zero_even {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f)
    (m : ℕ) (hn : n = 2 * m) :
    (g f m).val = 0 := by
  have hbm : g f m = Decision.neg (g f (n - m)) :=
    g_neutral hf_anon hf_neut m (by omega)
  have hnm : n - m = m := by omega
  rw [hnm] at hbm
  have hval := congrArg Subtype.val hbm
  rw [Decision.val_neg] at hval
  omega

theorem g_step_out_of_zero_even {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f)
    (m : ℕ) (hn : n = 2 * m) (hm_pos : 0 < m) :
    (g f (m + 1)).val = 1 := by
  have hmid : (g f m).val = 0 := g_midpoint_zero_even hf_anon hf_neut m hn
  have hge : (0 : ℤ) ≤ (g f m).val := by rw [hmid]
  exact g_pr_step hf_pr m (by omega) hge

theorem g_eq_sign_even {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f)
    (m : ℕ) (hn : n = 2 * m)
    (k : ℕ) (hk : k ≤ n) :
    (g f k).val = Int.sign (2 * (k : ℤ) - n) := by
  have hc : (n : ℤ) = 2 * m := by exact_mod_cast hn
  rcases lt_trichotomy k m with hlt | heq | hgt
  ·
    have hm_pos : 0 < m := by omega
    have hnk_ge : m + 1 ≤ n - k := by omega
    have hnk_le : n - k ≤ n := by omega
    have hgm1 : (g f (m + 1)).val = 1 :=
      g_step_out_of_zero_even hf_anon hf_neut hf_pr m hn hm_pos
    have hgnk : (g f (n - k)).val = 1 :=
      g_one_propagate hf_pr (m + 1) hgm1 (n - k) hnk_ge hnk_le
    have hbk : g f k = Decision.neg (g f (n - k)) :=
      g_neutral hf_anon hf_neut k (by omega)
    have hval := congrArg Subtype.val hbk
    rw [Decision.val_neg, hgnk] at hval
    rw [hval]
    have hneg : 2 * (k : ℤ) - n < 0 := by
      have hkm : (k : ℤ) < m := by exact_mod_cast hlt
      rw [hc]; linarith
    rw [Int.sign_eq_neg_one_of_neg hneg]
  ·
    rw [heq, g_midpoint_zero_even hf_anon hf_neut m hn]
    have hz : 2 * (m : ℤ) - (n : ℤ) = 0 := by rw [hc]; ring
    rw [hz, Int.sign_zero]
  ·
    have hm_pos : 0 < m := by omega
    have hgm1 : (g f (m + 1)).val = 1 :=
      g_step_out_of_zero_even hf_anon hf_neut hf_pr m hn hm_pos
    have hgk : (g f k).val = 1 :=
      g_one_propagate hf_pr (m + 1) hgm1 k (by omega) hk
    rw [hgk]
    have hpos : 0 < 2 * (k : ℤ) - n := by
      have hmk : (m : ℤ) < k := by exact_mod_cast hgt
      rw [hc]; linarith
    rw [Int.sign_eq_one_of_pos hpos]

lemma sum_eq_two_count_minus_n (v : ProfileR n) :
    (∑ i, (v i).val) = 2 * (count_plus v : ℤ) - n := by
  classical

  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (v i).val = 1)
  have hA_card : A.card = count_plus v := rfl
  have h_sum_split :
      (∑ i, (v i).val) = (∑ i ∈ A, (v i).val) + (∑ i ∈ Aᶜ, (v i).val) := by
    rw [← Finset.sum_add_sum_compl A]

  have h_sumA : (∑ i ∈ A, (v i).val) = (A.card : ℤ) := by
    rw [show (A.card : ℤ) = ∑ _i ∈ A, (1 : ℤ) by simp]
    apply Finset.sum_congr rfl
    intro i hi
    have : (v i).val = 1 := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    rw [this]

  have h_sumAc : (∑ i ∈ Aᶜ, (v i).val) = -((Aᶜ).card : ℤ) := by
    rw [show -((Aᶜ).card : ℤ) = ∑ _i ∈ Aᶜ, (-1 : ℤ) by simp]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases Ballot.val_eq_one_or_neg_one (v i) with h | h
    · exact absurd h hi
    · exact h

  have h_compl_card : (Aᶜ).card = n - A.card := by
    rw [Finset.card_compl]
    show Fintype.card (Fin n) - _ = n - _
    rw [Fintype.card_fin]
  have hA_le : A.card ≤ n := by
    rw [hA_card]; exact count_plus_le_n v
  rw [h_sum_split, h_sumA, h_sumAc, h_compl_card]
  rw [hA_card]
  have hsub_cast : ((n - count_plus v : ℕ) : ℤ) = (n : ℤ) - count_plus v := by
    have h := count_plus_le_n v
    omega
  rw [hsub_cast]
  ring

theorem mays_converse_odd {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f)
    (hn_odd : Odd n) :
    ∀ v : ProfileR n, (f v).val = Int.sign (∑ i, (v i).val) := by
  intro v
  obtain ⟨m, hm⟩ := hn_odd
  rw [f_eq_g hf_anon v]
  rw [g_eq_sign hf_anon hf_neut hf_pr m hm (count_plus v) (count_plus_le_n v)]
  rw [sum_eq_two_count_minus_n v]

theorem mays_converse_even {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f)
    (hn_even : Even n) :
    ∀ v : ProfileR n, (f v).val = Int.sign (∑ i, (v i).val) := by
  intro v
  obtain ⟨m, hm⟩ := hn_even
  have hm2 : n = 2 * m := by omega
  rw [f_eq_g hf_anon v]
  rw [g_eq_sign_even hf_anon hf_neut hf_pr m hm2 (count_plus v) (count_plus_le_n v)]
  rw [sum_eq_two_count_minus_n v]

theorem mays_converse {f : SCFR n}
    (hf_anon : AnonymousR f) (hf_neut : NeutralR f) (hf_pr : PositivelyResponsive f) :
    ∀ v : ProfileR n, (f v).val = Int.sign (∑ i, (v i).val) := by
  rcases Nat.even_or_odd n with he | ho
  · exact mays_converse_even hf_anon hf_neut hf_pr he
  · exact mays_converse_odd hf_anon hf_neut hf_pr ho

lemma majorityR_val (v : ProfileR n) :
    (majorityR v).val = Int.sign (∑ i, (v i).val) := by
  unfold majorityR
  set s : ℤ := ∑ i, (v i).val with hs_def
  by_cases hpos : s > 0
  · rw [dif_pos hpos]
    show (1 : ℤ) = Int.sign s
    rw [Int.sign_eq_one_of_pos hpos]
  · by_cases hzero : s = 0
    · rw [dif_neg hpos, dif_pos hzero]
      show (0 : ℤ) = Int.sign s
      rw [hzero, Int.sign_zero]
    · rw [dif_neg hpos, dif_neg hzero]
      show (-1 : ℤ) = Int.sign s
      have hneg : s < 0 := by
        push_neg at hpos
        exact lt_of_le_of_ne hpos hzero
      rw [Int.sign_eq_neg_one_of_neg hneg]

theorem majorityR_anonymous : AnonymousR (n := n) majorityR := by
  intro v σ
  apply Subtype.ext
  rw [majorityR_val, majorityR_val]
  congr 1
  exact Equiv.sum_comp σ (fun i => (v i).val)

theorem majorityR_neutral : NeutralR (n := n) majorityR := by
  intro v
  apply Subtype.ext
  rw [majorityR_val, Decision.val_neg, majorityR_val]
  have h_sum : (∑ i, (Ballot.neg (v i)).val) = -(∑ i, (v i).val) := by
    show (∑ i, -(v i).val) = -(∑ i, (v i).val)
    rw [← Finset.sum_neg_distrib]
  rw [h_sum, Int.sign_neg]

theorem majorityR_positively_responsive : PositivelyResponsive (n := n) majorityR := by
  intro v v' hle hne hge
  rw [majorityR_val] at hge
  rw [majorityR_val]

  have hsum_le : (∑ i, (v i).val) ≤ ∑ i, (v' i).val :=
    Finset.sum_le_sum (fun i _ => hle i)

  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ v' i := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  have hi₀_lt : (v i₀).val < (v' i₀).val := by
    have hle_i₀ := hle i₀
    have hne_val : (v i₀).val ≠ (v' i₀).val := fun heq =>
      hi₀ (Subtype.ext heq)
    omega
  have hsum_lt : (∑ i, (v i).val) < ∑ i, (v' i).val := by
    have := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun i => (v i).val) (g := fun i => (v' i).val)
      (fun i _ => hle i) ⟨i₀, Finset.mem_univ _, hi₀_lt⟩
    exact this

  have hsv_ge : 0 ≤ ∑ i, (v i).val := by
    rcases lt_trichotomy (∑ i, (v i).val) 0 with h | h | h
    · exfalso
      rw [Int.sign_eq_neg_one_of_neg h] at hge
      omega
    · rw [h]
    · exact le_of_lt h
  have hsv'_pos : 0 < ∑ i, (v' i).val := lt_of_le_of_lt hsv_ge hsum_lt
  rw [Int.sign_eq_one_of_pos hsv'_pos]

theorem mays_theorem_odd (hn_odd : Odd n) (f : SCFR n) :
    (AnonymousR f ∧ NeutralR f ∧ PositivelyResponsive f)
    ↔ (∀ v : ProfileR n, (f v).val = Int.sign (∑ i, (v i).val)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h_anon, h_neut, h_pr⟩
    exact mays_converse_odd h_anon h_neut h_pr hn_odd
  · intro h_eq

    have h_eq_maj : ∀ v, f v = majorityR v := by
      intro v
      apply Subtype.ext
      rw [h_eq v, majorityR_val]
    refine ⟨?_, ?_, ?_⟩
    · intro v σ; rw [h_eq_maj, h_eq_maj]; exact majorityR_anonymous v σ
    · intro v; rw [h_eq_maj, h_eq_maj]; exact majorityR_neutral v
    · intro v v' hle hne hge
      rw [h_eq_maj] at hge ⊢
      exact majorityR_positively_responsive v v' hle
        (fun heq => hne (by rw [heq])) hge

theorem mays_theorem (f : SCFR n) :
    (AnonymousR f ∧ NeutralR f ∧ PositivelyResponsive f)
    ↔ (∀ v : ProfileR n, (f v).val = Int.sign (∑ i, (v i).val)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h_anon, h_neut, h_pr⟩
    exact mays_converse h_anon h_neut h_pr
  · intro h_eq
    have h_eq_maj : ∀ v, f v = majorityR v := by
      intro v
      apply Subtype.ext
      rw [h_eq v, majorityR_val]
    refine ⟨?_, ?_, ?_⟩
    · intro v σ; rw [h_eq_maj, h_eq_maj]; exact majorityR_anonymous v σ
    · intro v; rw [h_eq_maj, h_eq_maj]; exact majorityR_neutral v
    · intro v v' hle hne hge
      rw [h_eq_maj] at hge ⊢
      exact majorityR_positively_responsive v v' hle
        (fun heq => hne (by rw [heq])) hge

end Mays
