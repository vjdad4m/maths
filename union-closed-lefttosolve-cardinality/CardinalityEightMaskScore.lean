import CardinalityEightTwoSevenLargeScoreCore

namespace UnionClosedBoundary
open Finset EightOneSeven EightTwoSeven
variable {V : Type*} [DecidableEq V]

private theorem list_sum_distinct (l : List ℕ) (h : l.Nodup) (f : ℕ → ℤ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons,ih hl]
    rw [sum_insert (fun hm => ha (List.mem_toFinset.mp hm))]

private theorem width_zero : ∀ a ∈ List.range 256, width a = 0 → a = 0 := by decide +kernel

/-- A finite eligible-set list yields a conservative score certificate:
count every known high member, charge all possible negative lower members,
and allow one empty set. This works for any six-, seven-, or eight-point
averaging support and does not assume the eligible sets are in the family. -/
theorem cardinalityWeighted_eight_mask_score
    (F : Finset (Finset V)) (U Q : Finset V) (f : Finset V → ℕ)
    (hU : U.card = 8) (hQ : Q ∈ F) (qmin : 6 ≤ Q.card)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hf : ∀ A ∈ F, f A < 256) (rank : ∀ A ∈ F, width (f A) = A.card)
    (join : ∀ A B, f (A ∪ B) = f A ||| f B)
    (inj : ∀ A ⊆ U, ∀ B ⊆ U, f A = f B → A = B)
    (support eligible : List ℕ) (hsN : support.Nodup) (heN : eligible.Nodup)
    (hknown : support.toFinset ⊆ F.image f)
    (hcovered : ∀ A ∈ F, 3 ≤ A.card → A.card ≤ 5 → f A ∈ eligible)
    (pot : 0 < (support.map (scoreMask (f Q))).sum +
      (eligible.map (fun a => min 0 (scoreMask (f Q) a))).sum) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let q := f Q
  let M := F.image f
  let H0 := support.toFinset
  let B := eligible.toFinset
  let tail := M \ H0
  have hH0 : H0 ⊆ M := hknown
  have qsize : 6 ≤ Q.card ∧ Q.card ≤ 8 := ⟨qmin,(card_le_card (hsub _ hQ)).trans_eq hU⟩
  have wz : width 0 = 0 := by decide +kernel
  have relate (A : Finset V) (ha : A ∈ F) :
      scoreMask q (f A) = ∑ k ∈ Q, contribution k A := by
    have i : (A.card : ℤ)+(Q.card : ℤ)-((A ∪ Q).card : ℤ) = ((A ∩ Q).card : ℤ) := by
      have hh := card_union_add_card_inter A Q
      omega
    rw [restricted_contribution]
    unfold scoreMask
    dsimp only [q]
    rw [rank _ ha,rank _ hQ,← join,rank _ (hu _ ha _ hQ)]
    rw [i]
  have wpos (A : Finset V) (ha : A ∈ F) (h6 : 6 ≤ A.card) : 0 ≤ scoreMask q (f A) := by
    rw [relate A ha,restricted_contribution]
    have hj := card_union_add_card_inter A Q
    have hw := card_le_card (union_subset (hsub _ ha) (hsub _ hQ))
    rw [hU] at hw
    have hA := card_le_card (hsub _ ha)
    rw [hU] at hA
    rcases (show A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega) with j|j|j <;>
      rcases (show Q.card = 6 ∨ Q.card = 7 ∨ Q.card = 8 by omega) with k|k|k <;> rw [j,k] <;> norm_num <;> omega
  have kind (x : ℕ) (hx : x ∈ tail) :
      (if x ∈ B then min 0 (scoreMask q x) else 0) -
      (if x = 0 then (width q : ℤ) else 0) ≤ scoreMask q x := by
    obtain ⟨hxM,_⟩ := mem_sdiff.mp hx
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hxM
    have mr := rank _ hA
    have ha0 : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hn : A.Nonempty
      · exact Or.inr (hmin _ hA hn)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    by_cases hh : 6 ≤ A.card
    · have h0 : f A ≠ 0 := by intro z; rw [z,wz] at mr; omega
      have wp := wpos A hA hh
      by_cases hv : f A ∈ B <;> simp [hv,h0,wp]
    by_cases hz : A.card = 0
    · have eq : f A = 0 := width_zero _ (List.mem_range.mpr (hf _ hA)) (mr.trans hz)
      have bend : scoreMask q 0 = -(width q : ℤ) := by simp [scoreMask,wz]
      rw [eq,bend]
      by_cases hv : (0 : ℕ) ∈ B <;> simp [hv]
    have hv : f A ∈ B := List.mem_toFinset.mpr (hcovered A hA (by omega) (by omega))
    have h0 : f A ≠ 0 := by intro z; rw [z,wz] at mr; omega
    simp [hv,h0]
  have habs :
      (∑ x ∈ B, min 0 (scoreMask q x)) - (width q : ℤ) ≤ ∑ x ∈ tail, scoreMask q x := by
    have k := sum_le_sum kind
    rw [sum_sub_distrib] at k
    simp only [← sum_filter,sum_const,nsmul_eq_mul] at k
    have hpart : tail.filter (fun x => x ∈ B) ⊆ B := fun x hx => (mem_filter.mp hx).2
    have part := sum_sdiff (f := fun x => min (0 : ℤ) (scoreMask q x)) hpart
    have n : (∑ x ∈ B \ (tail.filter (fun x => x ∈ B)), min (0 : ℤ) (scoreMask q x)) ≤ 0 :=
      sum_nonpos (fun _ _ => min_le_left ..)
    have c0 : (tail.filter (fun x => x = 0)).card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
      ((mem_filter.mp hx).2).trans ((mem_filter.mp hy).2).symm)
    have w0 : ((tail.filter (fun x => x = 0)).card : ℤ) * width q ≤ width q := by
      rcases (show (tail.filter (fun x => x = 0)).card = 0 ∨
        (tail.filter (fun x => x = 0)).card = 1 by omega) with h|h <;> rw [h] <;> norm_num
    omega
  have potF : -(width q : ℤ) < ∑ a ∈ M, scoreMask q a := by
    change 0 < (support.map (scoreMask q)).sum + (eligible.map (fun a => min 0 (scoreMask q a))).sum at pot
    rw [list_sum_distinct _ hsN,list_sum_distinct _ heN] at pot
    change 0 < (∑ x ∈ H0, scoreMask q x) + (∑ x ∈ B, min 0 (scoreMask q x)) at pot
    have split := sum_sdiff (f := scoreMask q) hH0
    change (∑ x ∈ tail, scoreMask q x) + (∑ x ∈ H0, scoreMask q x) = ∑ x ∈ M, scoreMask q x at split
    omega
  have total : (∑ a ∈ M, scoreMask q a) = ∑ k ∈ Q, score F k := by
    unfold M
    rw [sum_image (fun A ha B hb h => inj A (hsub _ ha) B (hsub _ hb) h)]
    rw [sum_congr rfl relate]
    simp only [score,sum_comm (s := F)]
  by_contra! hn
  have hneg (k : V) (_ : k ∈ Q) : score F k ≤ -1 := by
    have bad : ¬ 0 ≤ score F k := fun h => (not_le_of_gt (hn k)) ((score_nonneg_iff F k).mp h)
    omega
  have hsum := sum_le_sum hneg
  rw [sum_const,nsmul_eq_mul] at hsum
  rw [total] at potF
  have wq : width q = Q.card := rank _ hQ
  omega

#print axioms cardinalityWeighted_eight_mask_score
end UnionClosedBoundary
