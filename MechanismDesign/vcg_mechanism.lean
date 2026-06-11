import Mathlib

open Finset

namespace VCG

variable {N O G : Type*} [Fintype N] [DecidableEq N]
  [Fintype O] [Nonempty O] [LinearOrderedAddCommGroup G]

noncomputable def argmaxO (g : O → G) : O := (Finite.exists_max g).choose

lemma argmaxO_spec (g : O → G) (o : O) : g o ≤ g (argmaxO g) :=
  (Finite.exists_max g).choose_spec o

def reportedWelfare (r : N → O → G) (o : O) : G := ∑ j, r j o

def sumOthers (i : N) (r : N → O → G) (o : O) : G :=
  ∑ j ∈ univ.erase i, r j o

noncomputable def alloc (r : N → O → G) : O := argmaxO (reportedWelfare r)

noncomputable def clarke (i : N) (r : N → O → G) : G :=
  sumOthers i r (argmaxO (sumOthers i r))

noncomputable def payment (i : N) (r : N → O → G) : G :=
  clarke i r - sumOthers i r (alloc r)

noncomputable def utility (v : N → O → G) (i : N) (r : N → O → G) : G :=
  v i (alloc r) - payment i r

lemma sumOthers_le_clarke (i : N) (r : N → O → G) (o : O) :
    sumOthers i r o ≤ clarke i r :=
  argmaxO_spec (sumOthers i r) o

omit [Fintype O] [Nonempty O] in

lemma reportedWelfare_split (i : N) (r : N → O → G) (o : O) :
    reportedWelfare r o = r i o + sumOthers i r o := by
  unfold reportedWelfare sumOthers
  exact (Finset.add_sum_erase univ (fun j => r j o) (mem_univ i)).symm

omit [DecidableEq N] in

theorem efficiency (r : N → O → G) (o : O) :
    reportedWelfare r o ≤ reportedWelfare r (alloc r) :=
  argmaxO_spec (reportedWelfare r) o

omit [Fintype O] [Nonempty O] in

lemma sumOthers_indep (i : N) (r r' : N → O → G)
    (h : ∀ j, j ≠ i → r j = r' j) : sumOthers i r = sumOthers i r' := by
  funext o
  unfold sumOthers
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [h j (Finset.mem_erase.mp hj).1]

lemma clarke_indep (i : N) (r r' : N → O → G)
    (h : ∀ j, j ≠ i → r j = r' j) : clarke i r = clarke i r' := by
  unfold clarke
  rw [sumOthers_indep i r r' h]

theorem dsic (v : N → O → G) (i : N) (rt rb : N → O → G)
    (htruth : rt i = v i) (hagree : ∀ j, j ≠ i → rt j = rb j) :
    utility v i rb ≤ utility v i rt := by

  have hSO : sumOthers i rt = sumOthers i rb := sumOthers_indep i rt rb hagree
  have hCl : clarke i rb = clarke i rt := (clarke_indep i rt rb hagree).symm

  have hut : utility v i rt = reportedWelfare rt (alloc rt) - clarke i rt := by
    have hs : reportedWelfare rt (alloc rt)
        = v i (alloc rt) + sumOthers i rt (alloc rt) := by
      rw [reportedWelfare_split i rt (alloc rt), htruth]
    unfold utility payment
    rw [hs]; abel

  have hub : utility v i rb = reportedWelfare rt (alloc rb) - clarke i rt := by
    have hs : reportedWelfare rt (alloc rb)
        = v i (alloc rb) + sumOthers i rt (alloc rb) := by
      rw [reportedWelfare_split i rt (alloc rb), htruth]
    unfold utility payment
    rw [hCl, ← hSO, hs]; abel

  rw [hut, hub]
  exact sub_le_sub_right (efficiency rt (alloc rb)) _

theorem individual_rationality (v : N → O → G) (i : N) (r : N → O → G)
    (htruth : r i = v i) (hnonneg : ∀ o, 0 ≤ v i o) :
    0 ≤ utility v i r := by
  have hu : utility v i r = reportedWelfare r (alloc r) - clarke i r := by
    have hs : reportedWelfare r (alloc r)
        = v i (alloc r) + sumOthers i r (alloc r) := by
      rw [reportedWelfare_split i r (alloc r), htruth]
    unfold utility payment
    rw [hs]; abel

  have hcl : clarke i r = sumOthers i r (argmaxO (sumOthers i r)) := rfl
  rw [hu, hcl]

  have h1 : reportedWelfare r (argmaxO (sumOthers i r))
      ≤ reportedWelfare r (alloc r) := efficiency r _
  have step1 :
      reportedWelfare r (argmaxO (sumOthers i r))
        - sumOthers i r (argmaxO (sumOthers i r))
      ≤ reportedWelfare r (alloc r) - sumOthers i r (argmaxO (sumOthers i r)) :=
    sub_le_sub_right h1 _

  have step2 :
      reportedWelfare r (argmaxO (sumOthers i r))
        - sumOthers i r (argmaxO (sumOthers i r))
      = v i (argmaxO (sumOthers i r)) := by
    rw [reportedWelfare_split i r (argmaxO (sumOthers i r)), htruth]; abel
  rw [step2] at step1
  exact le_trans (hnonneg _) step1

theorem no_positive_transfer (i : N) (r : N → O → G) : 0 ≤ payment i r := by
  unfold payment
  rw [sub_nonneg]
  exact sumOthers_le_clarke i r (alloc r)

end VCG
