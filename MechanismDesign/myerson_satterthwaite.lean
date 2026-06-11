import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace MyersonSatterthwaite

abbrev Bty : Type := Fin 2
abbrev Sty : Type := Fin 2

def buyerVal (b : Bty) : ℚ := (b.val : ℚ)

def sellerCost (s : Sty) : ℚ := (s.val : ℚ)

structure Mechanism where

  q  : Bty → Sty → Bool

  tB : Bty → Sty → ℚ

  tS : Bty → Sty → ℚ

def Mechanism.qℚ (M : Mechanism) (b : Bty) (s : Sty) : ℚ :=
  if M.q b s then 1 else 0

@[simp] lemma Mechanism.qℚ_eq_zero_of_false
    (M : Mechanism) {b : Bty} {s : Sty}
    (h : M.q b s = false) :
    M.qℚ b s = 0 := by simp [Mechanism.qℚ, h]

@[simp] lemma Mechanism.qℚ_eq_one_of_true
    (M : Mechanism) {b : Bty} {s : Sty}
    (h : M.q b s = true) :
    M.qℚ b s = 1 := by simp [Mechanism.qℚ, h]

def buyerExpUtil (M : Mechanism) (b b' : Bty) : ℚ :=
  (1 / 2) * ((M.qℚ b' 0) * buyerVal b - M.tB b' 0)
  + (1 / 2) * ((M.qℚ b' 1) * buyerVal b - M.tB b' 1)

def sellerExpUtil (M : Mechanism) (s s' : Sty) : ℚ :=
  (1 / 2) * (M.tS 0 s' - (M.qℚ 0 s') * sellerCost s)
  + (1 / 2) * (M.tS 1 s' - (M.qℚ 1 s') * sellerCost s)

def IndividuallyRationalBuyer (M : Mechanism) : Prop :=
  ∀ b : Bty, 0 ≤ buyerExpUtil M b b

def IndividuallyRationalSeller (M : Mechanism) : Prop :=
  ∀ s : Sty, 0 ≤ sellerExpUtil M s s

def BayesianICBuyer (M : Mechanism) : Prop :=
  ∀ b b' : Bty, buyerExpUtil M b b' ≤ buyerExpUtil M b b

def BayesianICSeller (M : Mechanism) : Prop :=
  ∀ s s' : Sty, sellerExpUtil M s s' ≤ sellerExpUtil M s s

def ExPostEfficient (M : Mechanism) : Prop :=
  ∀ b s, M.q b s = decide (sellerCost s < buyerVal b)

def ExPostWeakBudgetBalanced (M : Mechanism) : Prop :=
  ∀ b s, M.tS b s ≤ M.tB b s

def ExPostStrictBudgetBalanced (M : Mechanism) : Prop :=
  ∀ b s, M.tB b s = M.tS b s

def postedPrice (p : ℚ) : Mechanism where
  q  := fun b s =>
    decide (p ≤ buyerVal b) && decide (sellerCost s ≤ p)
  tB := fun b s =>
    if decide (p ≤ buyerVal b) && decide (sellerCost s ≤ p)
    then p else 0
  tS := fun b s =>
    if decide (p ≤ buyerVal b) && decide (sellerCost s ≤ p)
    then p else 0

@[simp] lemma postedPrice_q_half (b : Bty) (s : Sty) :
    (postedPrice (1/2 : ℚ)).q b s
      = decide (b.val = 1 ∧ s.val = 0) := by
  fin_cases b <;> fin_cases s <;>
    simp [postedPrice, buyerVal, sellerCost] <;> norm_num

@[simp] lemma postedPrice_tB_half (b : Bty) (s : Sty) :
    (postedPrice (1/2 : ℚ)).tB b s
      = if b.val = 1 ∧ s.val = 0 then (1/2 : ℚ) else 0 := by
  fin_cases b <;> fin_cases s <;>
    simp [postedPrice, buyerVal, sellerCost] <;> norm_num

@[simp] lemma postedPrice_tS_half (b : Bty) (s : Sty) :
    (postedPrice (1/2 : ℚ)).tS b s
      = if b.val = 1 ∧ s.val = 0 then (1/2 : ℚ) else 0 := by
  fin_cases b <;> fin_cases s <;>
    simp [postedPrice, buyerVal, sellerCost] <;> norm_num

@[simp] lemma postedPrice_qℚ_half (b : Bty) (s : Sty) :
    (postedPrice (1/2 : ℚ)).qℚ b s
      = if b.val = 1 ∧ s.val = 0 then (1 : ℚ) else 0 := by
  unfold Mechanism.qℚ
  rw [postedPrice_q_half]
  fin_cases b <;> fin_cases s <;> simp

section PostedPriceHalf

private abbrev M : Mechanism := postedPrice (1/2 : ℚ)

theorem postedPrice_efficient :
    ExPostEfficient M := by
  intro b s
  simp only [postedPrice_q_half]
  fin_cases b <;> fin_cases s <;>
    simp [buyerVal, sellerCost]

theorem postedPrice_strict_budget_balanced :
    ExPostStrictBudgetBalanced M := by
  intro b s
  simp [postedPrice_tB_half, postedPrice_tS_half]

theorem postedPrice_weak_budget_balanced :
    ExPostWeakBudgetBalanced M := by
  intro b s
  have h := postedPrice_strict_budget_balanced b s
  linarith

theorem postedPrice_IR_buyer :
    IndividuallyRationalBuyer M := by
  intro b

  unfold buyerExpUtil
  fin_cases b <;>
    simp [postedPrice_qℚ_half, postedPrice_tB_half, buyerVal,
            show (0:Fin 2).val = 0 from rfl,
            show (1:Fin 2).val = 1 from rfl] <;>
    norm_num

theorem postedPrice_IR_seller :
    IndividuallyRationalSeller M := by
  intro s
  unfold sellerExpUtil
  fin_cases s <;>
    simp [postedPrice_qℚ_half, postedPrice_tS_half, sellerCost,
            show (0:Fin 2).val = 0 from rfl,
            show (1:Fin 2).val = 1 from rfl] <;>
    norm_num

theorem postedPrice_BIC_buyer :
    BayesianICBuyer M := by
  intro b b'
  unfold buyerExpUtil
  fin_cases b <;> fin_cases b' <;>
    simp [postedPrice_qℚ_half, postedPrice_tB_half, buyerVal,
            show (0:Fin 2).val = 0 from rfl,
            show (1:Fin 2).val = 1 from rfl] <;>
    norm_num

theorem postedPrice_BIC_seller :
    BayesianICSeller M := by
  intro s s'
  unfold sellerExpUtil
  fin_cases s <;> fin_cases s' <;>
    simp [postedPrice_qℚ_half, postedPrice_tS_half, sellerCost,
            show (0:Fin 2).val = 0 from rfl,
            show (1:Fin 2).val = 1 from rfl] <;>
    norm_num

theorem postedPrice_satisfies_all :
    ExPostEfficient M
    ∧ ExPostStrictBudgetBalanced M
    ∧ IndividuallyRationalBuyer M
    ∧ IndividuallyRationalSeller M
    ∧ BayesianICBuyer M
    ∧ BayesianICSeller M :=
  ⟨postedPrice_efficient,
    postedPrice_strict_budget_balanced,
    postedPrice_IR_buyer,
    postedPrice_IR_seller,
    postedPrice_BIC_buyer,
    postedPrice_BIC_seller⟩

end PostedPriceHalf

namespace Overlapping

def bval : Fin 2 → ℚ
  | 0 => 1
  | 1 => 4

def scost : Fin 2 → ℚ
  | 0 => 0
  | 1 => 3

def bp : Fin 2 → ℚ
  | 0 => 1/3
  | 1 => 2/3

def sp : Fin 2 → ℚ
  | 0 => 2/3
  | 1 => 1/3

def qr (M : Mechanism) (b s : Fin 2) : ℚ := if M.q b s then 1 else 0

def bU (M : Mechanism) (b b' : Fin 2) : ℚ :=
  sp 0 * (qr M b' 0 * bval b - M.tB b' 0)
  + sp 1 * (qr M b' 1 * bval b - M.tB b' 1)

def sU (M : Mechanism) (c c' : Fin 2) : ℚ :=
  bp 0 * (M.tS 0 c' - qr M 0 c' * scost c)
  + bp 1 * (M.tS 1 c' - qr M 1 c' * scost c)

def Efficient (M : Mechanism) : Prop :=
  ∀ b s, M.q b s = decide (scost s < bval b)

def BICBuyer  (M : Mechanism) : Prop := ∀ b b', bU M b b' ≤ bU M b b
def BICSeller (M : Mechanism) : Prop := ∀ c c', sU M c c' ≤ sU M c c
def IRBuyer   (M : Mechanism) : Prop := ∀ b, 0 ≤ bU M b b
def IRSeller  (M : Mechanism) : Prop := ∀ c, 0 ≤ sU M c c

def WeakBudgetBalanced (M : Mechanism) : Prop :=
  0 ≤ bp 0 * sp 0 * (M.tB 0 0 - M.tS 0 0)
    + bp 0 * sp 1 * (M.tB 0 1 - M.tS 0 1)
    + bp 1 * sp 0 * (M.tB 1 0 - M.tS 1 0)
    + bp 1 * sp 1 * (M.tB 1 1 - M.tS 1 1)

theorem no_efficient_BIC_IR_BB :
    ¬ ∃ M : Mechanism,
        Efficient M ∧ BICBuyer M ∧ BICSeller M
          ∧ IRBuyer M ∧ IRSeller M ∧ WeakBudgetBalanced M := by
  rintro ⟨M, hEff, hBb, hBs, hRb, hRs, hBB⟩

  have q00 : qr M 0 0 = 1 := by
    show (if M.q 0 0 then (1 : ℚ) else 0) = 1
    rw [hEff 0 0]; norm_num [scost, bval]
  have q01 : qr M 0 1 = 0 := by
    show (if M.q 0 1 then (1 : ℚ) else 0) = 0
    rw [hEff 0 1]; norm_num [scost, bval]
  have q10 : qr M 1 0 = 1 := by
    show (if M.q 1 0 then (1 : ℚ) else 0) = 1
    rw [hEff 1 0]; norm_num [scost, bval]
  have q11 : qr M 1 1 = 1 := by
    show (if M.q 1 1 then (1 : ℚ) else 0) = 1
    rw [hEff 1 1]; norm_num [scost, bval]

  have hb  := hBb 1 0
  have hrb := hRb 0
  have hs  := hBs 0 1
  have hrs := hRs 1

  simp only [bU, sU, WeakBudgetBalanced,
             q00, q01, q10, q11, bval, scost, bp, sp] at hb hrb hs hrs hBB
  ring_nf at hb hrb hs hrs hBB
  linarith

end Overlapping

namespace General

structure GMechanism where

  q : ℕ → ℕ → ℚ

  tB : ℕ → ℕ → ℚ

  tS : ℕ → ℕ → ℚ

structure Setting where

  m : ℕ

  n : ℕ

  v : ℕ → ℚ

  c : ℕ → ℚ

  f : ℕ → ℚ

  g : ℕ → ℚ

structure Setting.Std (E : Setting) : Prop where
  sortedV : ∀ k, k + 1 < E.m → E.v k ≤ E.v (k + 1)
  sortedC : ∀ k, k + 1 < E.n → E.c k ≤ E.c (k + 1)
  posF : ∀ i < E.m, 0 < E.f i
  posG : ∀ j < E.n, 0 < E.g j
  sumF : ∑ i ∈ Finset.range E.m, E.f i = 1
  sumG : ∑ j ∈ Finset.range E.n, E.g j = 1

variable (E : Setting) (M : GMechanism)

def bU (b b' : ℕ) : ℚ :=
  ∑ j ∈ Finset.range E.n, E.g j * (M.q b' j * E.v b - M.tB b' j)

def sU (s s' : ℕ) : ℚ :=
  ∑ i ∈ Finset.range E.m, E.f i * (M.tS i s' - M.q i s' * E.c s)

def QB (b : ℕ) : ℚ := ∑ j ∈ Finset.range E.n, E.g j * M.q b j

def QS (s : ℕ) : ℚ := ∑ i ∈ Finset.range E.m, E.f i * M.q i s

def BICBuyer : Prop := ∀ b < E.m, ∀ b' < E.m, bU E M b b' ≤ bU E M b b

def BICSeller : Prop := ∀ s < E.n, ∀ s' < E.n, sU E M s s' ≤ sU E M s s

def IRBuyer : Prop := ∀ b < E.m, 0 ≤ bU E M b b

def IRSeller : Prop := ∀ s < E.n, 0 ≤ sU E M s s

def Efficient : Prop :=
  ∀ b < E.m, ∀ s < E.n,
    (E.c s < E.v b → M.q b s = 1) ∧ (E.v b < E.c s → M.q b s = 0)

def Feasible : Prop := ∀ b < E.m, ∀ s < E.n, 0 ≤ M.q b s ∧ M.q b s ≤ 1

def budgetSurplus : ℚ :=
  ∑ i ∈ Finset.range E.m, ∑ j ∈ Finset.range E.n,
    E.f i * E.g j * (M.tB i j - M.tS i j)

def Fbar (k : ℕ) : ℚ := ∑ i ∈ Finset.range E.m, if k < i then E.f i else 0

def Gle (k : ℕ) : ℚ := ∑ j ∈ Finset.range E.n, if j ≤ k then E.g j else 0

def QBeff (b : ℕ) : ℚ :=
  ∑ j ∈ Finset.range E.n, if E.c j < E.v b then E.g j else 0

def QSeff (s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range E.m, if E.c s < E.v i then E.f i else 0

def effSurplus : ℚ :=
  ∑ i ∈ Finset.range E.m, ∑ j ∈ Finset.range E.n,
    if E.c j < E.v i then E.f i * E.g j * (E.v i - E.c j) else 0

def buyerRent : ℚ :=
  ∑ k ∈ Finset.range (E.m - 1),
    (E.v (k + 1) - E.v k) * Fbar E k * QBeff E k

def sellerRent : ℚ :=
  ∑ k ∈ Finset.range (E.n - 1),
    (E.c (k + 1) - E.c k) * Gle E k * QSeff E (k + 1)

def SupportsOverlap : Prop :=
  (∃ i < E.m, ∃ j < E.n, E.v i < E.c j)
    ∧ (∃ i < E.m, ∃ j < E.n, E.c j < E.v i)

lemma Fbar_nonneg (hf : ∀ i < E.m, 0 ≤ E.f i) (k : ℕ) : 0 ≤ Fbar E k :=
  Finset.sum_nonneg fun i hi => by
    split_ifs
    · exact hf i (Finset.mem_range.mp hi)
    · exact le_refl 0

lemma Gle_nonneg (hg : ∀ j < E.n, 0 ≤ E.g j) (k : ℕ) : 0 ≤ Gle E k :=
  Finset.sum_nonneg fun j hj => by
    split_ifs
    · exact hg j (Finset.mem_range.mp hj)
    · exact le_refl 0

lemma bU_mimic (b b' : ℕ) :
    bU E M b b' = bU E M b' b' + (E.v b - E.v b') * QB E M b' := by
  simp only [bU, QB]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sU_mimic (s s' : ℕ) :
    sU E M s s' = sU E M s' s' + (E.c s' - E.c s) * QS E M s' := by
  simp only [sU, QS]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma QBeff_le_QB (heff : Efficient E M) (hfeas : Feasible E M)
    (hg : ∀ j < E.n, 0 ≤ E.g j) {b : ℕ} (hb : b < E.m) :
    QBeff E b ≤ QB E M b := by
  unfold QBeff QB
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  by_cases h : E.c j < E.v b
  · rw [if_pos h, (heff b hb j hj').1 h, mul_one]
  · rw [if_neg h]
    exact mul_nonneg (hg j hj') ((hfeas b hb j hj').1)

lemma QSeff_le_QS (heff : Efficient E M) (hfeas : Feasible E M)
    (hf : ∀ i < E.m, 0 ≤ E.f i) {s : ℕ} (hs : s < E.n) :
    QSeff E s ≤ QS E M s := by
  unfold QSeff QS
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  by_cases h : E.c s < E.v i
  · rw [if_pos h, (heff i hi' s hs).1 h, mul_one]
  · rw [if_neg h]
    exact mul_nonneg (hf i hi') ((hfeas i hi' s hs).1)

lemma buyer_chain (hbic : BICBuyer E M) (hir : IRBuyer E M) :
    ∀ b < E.m,
      (∑ k ∈ Finset.range (E.m - 1),
        if k < b then (E.v (k + 1) - E.v k) * QB E M k else 0)
      ≤ bU E M b b := by
  intro b
  induction b with
  | zero =>
    intro hb
    have h0 : (∑ k ∈ Finset.range (E.m - 1),
        if k < 0 then (E.v (k + 1) - E.v k) * QB E M k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [if_neg (Nat.not_lt_zero k)]
    rw [h0]
    exact hir 0 hb
  | succ b ih =>
    intro hb
    have hbm : b < E.m := Nat.lt_of_succ_lt hb
    have hbr : b ∈ Finset.range (E.m - 1) := Finset.mem_range.mpr (by omega)
    have hstep : ∀ k ∈ Finset.range (E.m - 1),
        (if k < b + 1 then (E.v (k + 1) - E.v k) * QB E M k else 0)
          = (if k < b then (E.v (k + 1) - E.v k) * QB E M k else 0)
            + (if k = b then (E.v (k + 1) - E.v k) * QB E M k else 0) := by
      intro k _
      rcases lt_trichotomy k b with h | h | h
      · rw [if_pos (by omega), if_pos h, if_neg (by omega), add_zero]
      · subst h
        rw [if_pos (by omega), if_neg (by omega), if_pos rfl, zero_add]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
    calc (∑ k ∈ Finset.range (E.m - 1),
            if k < b + 1 then (E.v (k + 1) - E.v k) * QB E M k else 0)
        = (∑ k ∈ Finset.range (E.m - 1),
            if k < b then (E.v (k + 1) - E.v k) * QB E M k else 0)
          + (E.v (b + 1) - E.v b) * QB E M b := by
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
              Finset.sum_ite_eq' (Finset.range (E.m - 1)) b
                (fun k => (E.v (k + 1) - E.v k) * QB E M k), if_pos hbr]
      _ ≤ bU E M b b + (E.v (b + 1) - E.v b) * QB E M b := by
          have := ih hbm
          linarith
      _ = bU E M (b + 1) b := (bU_mimic E M (b + 1) b).symm
      _ ≤ bU E M (b + 1) (b + 1) := hbic (b + 1) hb b hbm

lemma seller_chain (hbic : BICSeller E M) (hir : IRSeller E M) :
    ∀ s < E.n,
      (∑ k ∈ Finset.range (E.n - 1),
        if s ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0)
      ≤ sU E M s s := by
  suffices H : ∀ d s, s < E.n → E.n - 1 - s = d →
      (∑ k ∈ Finset.range (E.n - 1),
        if s ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0)
      ≤ sU E M s s by
    intro s hs
    exact H (E.n - 1 - s) s hs rfl
  intro d
  induction d with
  | zero =>
    intro s hs hd
    have h0 : (∑ k ∈ Finset.range (E.n - 1),
        if s ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk' := Finset.mem_range.mp hk
        rw [if_neg (by omega)]
    rw [h0]
    exact hir s hs
  | succ d ih =>
    intro s hs hd
    have hs1 : s + 1 < E.n := by omega
    have hsr : s ∈ Finset.range (E.n - 1) := Finset.mem_range.mpr (by omega)
    have hstep : ∀ k ∈ Finset.range (E.n - 1),
        (if s ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0)
          = (if k = s then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0)
            + (if s + 1 ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0) := by
      intro k _
      rcases lt_trichotomy k s with h | h | h
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
      · subst h
        rw [if_pos (le_refl k), if_pos rfl, if_neg (by omega), add_zero]
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), zero_add]
    calc (∑ k ∈ Finset.range (E.n - 1),
            if s ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0)
        = (E.c (s + 1) - E.c s) * QS E M (s + 1)
          + (∑ k ∈ Finset.range (E.n - 1),
              if s + 1 ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0) := by
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
              Finset.sum_ite_eq' (Finset.range (E.n - 1)) s
                (fun k => (E.c (k + 1) - E.c k) * QS E M (k + 1)), if_pos hsr]
      _ ≤ (E.c (s + 1) - E.c s) * QS E M (s + 1) + sU E M (s + 1) (s + 1) := by
          have := ih (s + 1) hs1 (by omega)
          linarith
      _ = sU E M s (s + 1) := by rw [sU_mimic E M s (s + 1)]; ring
      _ ≤ sU E M s s := hbic s hs (s + 1) hs1

lemma buyer_rent_swap :
    (∑ i ∈ Finset.range E.m, E.f i *
        ∑ k ∈ Finset.range (E.m - 1),
          (if k < i then (E.v (k + 1) - E.v k) * QB E M k else 0))
      = ∑ k ∈ Finset.range (E.m - 1),
          (E.v (k + 1) - E.v k) * Fbar E k * QB E M k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ i ∈ Finset.range E.m,
      E.f i * (if k < i then (E.v (k + 1) - E.v k) * QB E M k else 0)
        = (if k < i then E.f i else 0)
            * ((E.v (k + 1) - E.v k) * QB E M k) := by
    intro i _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul]
  simp only [Fbar]
  ring

lemma seller_rent_swap :
    (∑ j ∈ Finset.range E.n, E.g j *
        ∑ k ∈ Finset.range (E.n - 1),
          (if j ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0))
      = ∑ k ∈ Finset.range (E.n - 1),
          (E.c (k + 1) - E.c k) * Gle E k * QS E M (k + 1) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ j ∈ Finset.range E.n,
      E.g j * (if j ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0)
        = (if j ≤ k then E.g j else 0)
            * ((E.c (k + 1) - E.c k) * QS E M (k + 1)) := by
    intro j _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul]
  simp only [Gle]
  ring

lemma budget_decomp :
    budgetSurplus E M
      = (∑ i ∈ Finset.range E.m, ∑ j ∈ Finset.range E.n,
            E.f i * E.g j * ((E.v i - E.c j) * M.q i j))
        - (∑ i ∈ Finset.range E.m, E.f i * bU E M i i)
        - (∑ j ∈ Finset.range E.n, E.g j * sU E M j j) := by
  have hB : (∑ i ∈ Finset.range E.m, E.f i * bU E M i i)
      = ∑ i ∈ Finset.range E.m, ∑ j ∈ Finset.range E.n,
          E.f i * (E.g j * (M.q i j * E.v i - M.tB i j)) := by
    simp only [bU, Finset.mul_sum]
  have hS : (∑ j ∈ Finset.range E.n, E.g j * sU E M j j)
      = ∑ i ∈ Finset.range E.m, ∑ j ∈ Finset.range E.n,
          E.g j * (E.f i * (M.tS i j - M.q i j * E.c j)) := by
    simp only [sU, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hB, hS]
  unfold budgetSurplus
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma effSurplus_eq (heff : Efficient E M) :
    (∑ i ∈ Finset.range E.m, ∑ j ∈ Finset.range E.n,
        E.f i * E.g j * ((E.v i - E.c j) * M.q i j))
      = effSurplus E := by
  unfold effSurplus
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_trichotomy (E.c j) (E.v i) with h | h | h
  · rw [(heff i hi' j hj').1 h, if_pos h]
    ring
  · rw [if_neg (by rw [h]; exact lt_irrefl _),
        show E.v i - E.c j = 0 by rw [h]; ring, zero_mul, mul_zero]
  · rw [(heff i hi' j hj').2 h, if_neg (lt_asymm h), mul_zero, mul_zero]

theorem budgetSurplus_le_deficit
    (hv : ∀ k, k + 1 < E.m → E.v k ≤ E.v (k + 1))
    (hc : ∀ k, k + 1 < E.n → E.c k ≤ E.c (k + 1))
    (hf : ∀ i < E.m, 0 ≤ E.f i) (hg : ∀ j < E.n, 0 ≤ E.g j)
    (hfeas : Feasible E M) (heff : Efficient E M)
    (hbicb : BICBuyer E M) (hbics : BICSeller E M)
    (hirb : IRBuyer E M) (hirs : IRSeller E M) :
    budgetSurplus E M ≤ effSurplus E - buyerRent E - sellerRent E := by
  have hrentB : buyerRent E ≤ ∑ i ∈ Finset.range E.m, E.f i * bU E M i i := by
    have h1 : buyerRent E
        ≤ ∑ k ∈ Finset.range (E.m - 1),
            (E.v (k + 1) - E.v k) * Fbar E k * QB E M k := by
      unfold buyerRent
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hΔ : 0 ≤ E.v (k + 1) - E.v k := sub_nonneg.mpr (hv k (by omega))
      exact mul_le_mul_of_nonneg_left
        (QBeff_le_QB E M heff hfeas hg (by omega))
        (mul_nonneg hΔ (Fbar_nonneg E hf k))
    have h2 : (∑ i ∈ Finset.range E.m, E.f i *
          ∑ k ∈ Finset.range (E.m - 1),
            (if k < i then (E.v (k + 1) - E.v k) * QB E M k else 0))
        ≤ ∑ i ∈ Finset.range E.m, E.f i * bU E M i i :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left
          (buyer_chain E M hbicb hirb i (Finset.mem_range.mp hi))
          (hf i (Finset.mem_range.mp hi))
    exact h1.trans ((le_of_eq (buyer_rent_swap E M).symm).trans h2)
  have hrentS : sellerRent E ≤ ∑ j ∈ Finset.range E.n, E.g j * sU E M j j := by
    have h1 : sellerRent E
        ≤ ∑ k ∈ Finset.range (E.n - 1),
            (E.c (k + 1) - E.c k) * Gle E k * QS E M (k + 1) := by
      unfold sellerRent
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hΔ : 0 ≤ E.c (k + 1) - E.c k := sub_nonneg.mpr (hc k (by omega))
      exact mul_le_mul_of_nonneg_left
        (QSeff_le_QS E M heff hfeas hf (by omega))
        (mul_nonneg hΔ (Gle_nonneg E hg k))
    have h2 : (∑ j ∈ Finset.range E.n, E.g j *
          ∑ k ∈ Finset.range (E.n - 1),
            (if j ≤ k then (E.c (k + 1) - E.c k) * QS E M (k + 1) else 0))
        ≤ ∑ j ∈ Finset.range E.n, E.g j * sU E M j j :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left
          (seller_chain E M hbics hirs j (Finset.mem_range.mp hj))
          (hg j (Finset.mem_range.mp hj))
    exact h1.trans ((le_of_eq (seller_rent_swap E M).symm).trans h2)
  rw [budget_decomp E M, effSurplus_eq E M heff]
  linarith

theorem no_efficient_BIC_IR_BB (hE : E.Std)
    (hdeficit : effSurplus E < buyerRent E + sellerRent E) :
    ¬ ∃ M : GMechanism,
        Feasible E M ∧ Efficient E M ∧ BICBuyer E M ∧ BICSeller E M
          ∧ IRBuyer E M ∧ IRSeller E M ∧ 0 ≤ budgetSurplus E M := by
  rintro ⟨M, hfeas, heff, hbicb, hbics, hirb, hirs, hbb⟩
  have hmain := budgetSurplus_le_deficit E M hE.sortedV hE.sortedC
    (fun i hi => (hE.posF i hi).le) (fun j hj => (hE.posG j hj).le)
    hfeas heff hbicb hbics hirb hirs
  linarith

def overlappingSetting : Setting where
  m := 2
  n := 2
  v := fun i => if i = 0 then 1 else 4
  c := fun j => if j = 0 then 0 else 3
  f := fun i => if i = 0 then 1/3 else 2/3
  g := fun j => if j = 0 then 2/3 else 1/3

lemma overlappingSetting_std : overlappingSetting.Std := by
  have hm : overlappingSetting.m = 2 := rfl
  have hn : overlappingSetting.n = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have : k = 0 := by omega
    subst this
    norm_num [overlappingSetting]
  · intro k hk
    have : k = 0 := by omega
    subst this
    norm_num [overlappingSetting]
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      norm_num [overlappingSetting]
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      norm_num [overlappingSetting]
  · norm_num [overlappingSetting, Finset.sum_range_succ]
  · norm_num [overlappingSetting, Finset.sum_range_succ]

lemma overlappingSetting_overlap : SupportsOverlap overlappingSetting := by
  refine ⟨⟨0, ?_, 1, ?_, ?_⟩, ⟨0, ?_, 0, ?_, ?_⟩⟩ <;>
    norm_num [overlappingSetting]

lemma overlapping_deficit :
    effSurplus overlappingSetting
      < buyerRent overlappingSetting + sellerRent overlappingSetting := by
  norm_num [effSurplus, buyerRent, sellerRent, QBeff, QSeff, Fbar, Gle,
            overlappingSetting, Finset.sum_range_succ]

theorem overlapping_impossible :
    ¬ ∃ M : GMechanism,
        Feasible overlappingSetting M ∧ Efficient overlappingSetting M
          ∧ BICBuyer overlappingSetting M ∧ BICSeller overlappingSetting M
          ∧ IRBuyer overlappingSetting M ∧ IRSeller overlappingSetting M
          ∧ 0 ≤ budgetSurplus overlappingSetting M :=
  no_efficient_BIC_IR_BB overlappingSetting overlappingSetting_std
    overlapping_deficit

def symmetricSetting : Setting where
  m := 2
  n := 2
  v := fun i => if i = 0 then 0 else 1
  c := fun j => if j = 0 then 0 else 1
  f := fun _ => 1/2
  g := fun _ => 1/2

lemma symmetricSetting_overlap : SupportsOverlap symmetricSetting := by
  refine ⟨⟨0, ?_, 1, ?_, ?_⟩, ⟨1, ?_, 0, ?_, ?_⟩⟩ <;>
    norm_num [symmetricSetting]

lemma symmetric_no_deficit :
    buyerRent symmetricSetting + sellerRent symmetricSetting
      ≤ effSurplus symmetricSetting := by
  norm_num [effSurplus, buyerRent, sellerRent, QBeff, QSeff, Fbar, Gle,
            symmetricSetting, Finset.sum_range_succ]

end General

namespace Overlapping

def lift (M : Mechanism) : General.GMechanism where
  q := fun i j => qr M (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)
  tB := fun i j => M.tB (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)
  tS := fun i j => M.tS (if i = 0 then 0 else 1) (if j = 0 then 0 else 1)

lemma lift_bU (M : Mechanism) (b b' : ℕ) (hb : b < 2) (hb' : b' < 2) :
    General.bU General.overlappingSetting (lift M) b b'
      = bU M (if b = 0 then 0 else 1) (if b' = 0 then 0 else 1) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : b' = 0 ∨ b' = 1) with rfl | rfl <;>
      simp [General.bU, General.overlappingSetting, lift, bU, sp, bval,
            Finset.sum_range_succ]

lemma lift_sU (M : Mechanism) (s s' : ℕ) (hs : s < 2) (hs' : s' < 2) :
    General.sU General.overlappingSetting (lift M) s s'
      = sU M (if s = 0 then 0 else 1) (if s' = 0 then 0 else 1) := by
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    rcases (by omega : s' = 0 ∨ s' = 1) with rfl | rfl <;>
      simp [General.sU, General.overlappingSetting, lift, sU, bp, scost,
            Finset.sum_range_succ]

theorem no_efficient_BIC_IR_BB_of_general :
    ¬ ∃ M : Mechanism,
        Efficient M ∧ BICBuyer M ∧ BICSeller M
          ∧ IRBuyer M ∧ IRSeller M ∧ WeakBudgetBalanced M := by
  rintro ⟨M, hEff, hBb, hBs, hRb, hRs, hBB⟩
  refine General.no_efficient_BIC_IR_BB General.overlappingSetting
    General.overlappingSetting_std General.overlapping_deficit
    ⟨lift M, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩

  · intro b hb s hs
    refine ⟨?_, ?_⟩ <;> (simp only [lift, qr]; split_ifs <;> norm_num)

  · intro b hb s hs
    have hm2 : General.overlappingSetting.m = 2 := rfl
    have hn2 : General.overlappingSetting.n = 2 := rfl
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    ·
      refine ⟨fun _ => ?_,
              fun h => absurd h (by norm_num [General.overlappingSetting])⟩
      simp only [lift]
      norm_num [qr, hEff 0 0, scost, bval]
    ·
      refine ⟨fun h => absurd h (by norm_num [General.overlappingSetting]),
              fun _ => ?_⟩
      simp only [lift]
      norm_num [qr, hEff 0 1, scost, bval]
    ·
      refine ⟨fun _ => ?_,
              fun h => absurd h (by norm_num [General.overlappingSetting])⟩
      simp only [lift]
      norm_num [qr, hEff 1 0, scost, bval]
    ·
      refine ⟨fun _ => ?_,
              fun h => absurd h (by norm_num [General.overlappingSetting])⟩
      simp only [lift]
      norm_num [qr, hEff 1 1, scost, bval]

  · intro b hb b' hb'
    rw [lift_bU M b b' hb hb', lift_bU M b b hb hb]
    exact hBb _ _

  · intro s hs s' hs'
    rw [lift_sU M s s' hs hs', lift_sU M s s hs hs]
    exact hBs _ _

  · intro b hb
    rw [lift_bU M b b hb hb]
    exact hRb _

  · intro s hs
    rw [lift_sU M s s hs hs]
    exact hRs _

  · have h := hBB
    simp only [WeakBudgetBalanced, bp, sp] at h
    simp [General.budgetSurplus, General.overlappingSetting, lift,
          Finset.sum_range_succ]
    linarith

end Overlapping

end MyersonSatterthwaite
