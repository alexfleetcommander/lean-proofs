import Mathlib

open MeasureTheory ProbabilityTheory

section AumannAgreement

open Finset

variable {Ω : Type*} [DecidableEq Ω]

theorem post_average (μ : Ω → ℝ) (A : Finset Ω)
    {parts : Finset (Finset Ω)} (hdisj : (parts : Set (Finset Ω)).PairwiseDisjoint id) (c : ℝ)
    (hc : ∀ B ∈ parts, (∑ ω ∈ B ∩ A, μ ω) = c * ∑ ω ∈ B, μ ω) :
    (∑ ω ∈ (parts.biUnion id) ∩ A, μ ω) = c * ∑ ω ∈ parts.biUnion id, μ ω := by
  have hbA : (parts.biUnion id) ∩ A = parts.biUnion (fun B => B ∩ A) := by
    ext x; simp [Finset.mem_biUnion, Finset.mem_inter]; tauto
  rw [hbA]
  rw [Finset.sum_biUnion (by
        intro a ha b hb hab
        exact (hdisj ha hb hab).mono Finset.inter_subset_left Finset.inter_subset_left)]
  rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
  exact Finset.sum_congr rfl hc

theorem aumann_agreement_of_ck_partition (μ : Ω → ℝ) (A : Finset Ω) (C : Finset Ω)
    {parts₁ parts₂ : Finset (Finset Ω)}
    (hd₁ : (parts₁ : Set (Finset Ω)).PairwiseDisjoint id)
    (hd₂ : (parts₂ : Set (Finset Ω)).PairwiseDisjoint id)
    (hu₁ : parts₁.biUnion id = C) (hu₂ : parts₂.biUnion id = C)
    (c₁ c₂ : ℝ)
    (hc₁ : ∀ B ∈ parts₁, (∑ ω ∈ B ∩ A, μ ω) = c₁ * ∑ ω ∈ B, μ ω)
    (hc₂ : ∀ B ∈ parts₂, (∑ ω ∈ B ∩ A, μ ω) = c₂ * ∑ ω ∈ B, μ ω)
    (hpos : 0 < ∑ ω ∈ C, μ ω) :
    c₁ = c₂ := by
  have h₁ := post_average μ A hd₁ c₁ hc₁
  have h₂ := post_average μ A hd₂ c₂ hc₂
  rw [hu₁] at h₁
  rw [hu₂] at h₂

  have heq : c₁ * (∑ ω ∈ C, μ ω) = c₂ * (∑ ω ∈ C, μ ω) := by rw [← h₁, ← h₂]
  exact mul_right_cancel₀ (ne_of_gt hpos) heq

end AumannAgreement

section AumannEpistemic

open Finset
open Classical

variable {Ω : Type*} [DecidableEq Ω] [Fintype Ω]

set_option linter.unusedSectionVars false

structure IsPartitionMap (π : Ω → Finset Ω) : Prop where
  self_mem : ∀ ω, ω ∈ π ω
  cell_eq : ∀ ω ω', ω' ∈ π ω → π ω' = π ω

def Knows (π : Ω → Finset Ω) (F : Finset Ω) (ω : Ω) : Prop := π ω ⊆ F

def IsPublic (π₁ π₂ : Ω → Finset Ω) (F : Finset Ω) : Prop :=
  ∀ ω ∈ F, Knows π₁ F ω ∧ Knows π₂ F ω

def CommonKnowledge (π₁ π₂ : Ω → Finset Ω) (G : Finset Ω) (ω : Ω) : Prop :=
  ∃ F : Finset Ω, ω ∈ F ∧ IsPublic π₁ π₂ F ∧ F ⊆ G

theorem knows_of_commonKnowledge {π₁ π₂ : Ω → Finset Ω} {G : Finset Ω} {ω : Ω}
    (h : CommonKnowledge π₁ π₂ G ω) : Knows π₁ G ω ∧ Knows π₂ G ω := by
  obtain ⟨F, hωF, hpub, hFG⟩ := h
  exact ⟨Finset.Subset.trans (hpub ω hωF).1 hFG, Finset.Subset.trans (hpub ω hωF).2 hFG⟩

noncomputable def post (μ : Ω → ℝ) (A B : Finset Ω) : ℝ :=
  (∑ y ∈ B ∩ A, μ y) / (∑ y ∈ B, μ y)

theorem aumann_agreement (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (A : Finset Ω)
    (π₁ π₂ : Ω → Finset Ω) (hπ₁ : IsPartitionMap π₁) (hπ₂ : IsPartitionMap π₂)
    (hpos₁ : ∀ x, 0 < ∑ y ∈ π₁ x, μ y) (hpos₂ : ∀ x, 0 < ∑ y ∈ π₂ x, μ y)
    (ω : Ω) (a₁ a₂ : ℝ)
    (hck : CommonKnowledge π₁ π₂
            (univ.filter (fun x => post μ A (π₁ x) = a₁ ∧ post μ A (π₂ x) = a₂)) ω) :
    a₁ = a₂ := by
  obtain ⟨F, hωF, hpub, hFG⟩ := hck

  have hF₁ : ∀ x ∈ F, post μ A (π₁ x) = a₁ := fun x hx => (mem_filter.mp (hFG hx)).2.1
  have hF₂ : ∀ x ∈ F, post μ A (π₂ x) = a₂ := fun x hx => (mem_filter.mp (hFG hx)).2.2

  have hu₁ : (F.image π₁).biUnion id = F := by
    apply Subset.antisymm
    · intro x hx
      rw [mem_biUnion] at hx
      obtain ⟨B, hB, hxB⟩ := hx
      rw [mem_image] at hB; obtain ⟨x', hx'F, rfl⟩ := hB
      simp only [id_eq] at hxB
      exact (hpub x' hx'F).1 hxB
    · intro x hx
      rw [mem_biUnion]
      exact ⟨π₁ x, mem_image_of_mem _ hx, hπ₁.self_mem x⟩
  have hu₂ : (F.image π₂).biUnion id = F := by
    apply Subset.antisymm
    · intro x hx
      rw [mem_biUnion] at hx
      obtain ⟨B, hB, hxB⟩ := hx
      rw [mem_image] at hB; obtain ⟨x', hx'F, rfl⟩ := hB
      simp only [id_eq] at hxB
      exact (hpub x' hx'F).2 hxB
    · intro x hx
      rw [mem_biUnion]
      exact ⟨π₂ x, mem_image_of_mem _ hx, hπ₂.self_mem x⟩

  have hd₁ : (↑(F.image π₁) : Set (Finset Ω)).PairwiseDisjoint id := by
    intro B hB B' hB' hne
    simp only [coe_image, Set.mem_image, mem_coe] at hB hB'
    obtain ⟨x, _, rfl⟩ := hB
    obtain ⟨x', _, rfl⟩ := hB'
    simp only [Function.onFun, id_eq]
    rw [disjoint_left]
    intro z hz hz'
    exact hne ((hπ₁.cell_eq x z hz).symm.trans (hπ₁.cell_eq x' z hz'))
  have hd₂ : (↑(F.image π₂) : Set (Finset Ω)).PairwiseDisjoint id := by
    intro B hB B' hB' hne
    simp only [coe_image, Set.mem_image, mem_coe] at hB hB'
    obtain ⟨x, _, rfl⟩ := hB
    obtain ⟨x', _, rfl⟩ := hB'
    simp only [Function.onFun, id_eq]
    rw [disjoint_left]
    intro z hz hz'
    exact hne ((hπ₂.cell_eq x z hz).symm.trans (hπ₂.cell_eq x' z hz'))

  have hc₁ : ∀ B ∈ F.image π₁, (∑ y ∈ B ∩ A, μ y) = a₁ * ∑ y ∈ B, μ y := by
    intro B hB
    rw [mem_image] at hB; obtain ⟨x, hxF, rfl⟩ := hB
    have h := hF₁ x hxF
    unfold post at h
    rw [div_eq_iff (ne_of_gt (hpos₁ x))] at h
    exact h
  have hc₂ : ∀ B ∈ F.image π₂, (∑ y ∈ B ∩ A, μ y) = a₂ * ∑ y ∈ B, μ y := by
    intro B hB
    rw [mem_image] at hB; obtain ⟨x, hxF, rfl⟩ := hB
    have h := hF₂ x hxF
    unfold post at h
    rw [div_eq_iff (ne_of_gt (hpos₂ x))] at h
    exact h

  have hposF : 0 < ∑ y ∈ F, μ y :=
    lt_of_lt_of_le (hpos₁ ω)
      (sum_le_sum_of_subset_of_nonneg (hpub ω hωF).1 (fun y _ _ => hμ y))

  exact aumann_agreement_of_ck_partition μ A F hd₁ hd₂ hu₁ hu₂ a₁ a₂ hc₁ hc₂ hposF

end AumannEpistemic
