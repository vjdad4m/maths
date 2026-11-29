import CardinalityEightOneSevenScoreBoard

namespace UnionClosedBoundary.EightOneSeven
open Finset

private theorem width8_eq {a : ℕ} (ha : a < 256) (h : width a = 8) : a = 255 := by
  have hc : ∀ a ∈ List.range 256, width a = 8 → a = 255 := by decide +kernel
  exact hc a (List.mem_range.mpr ha) h

private theorem widthBound {a : ℕ} (ha : a < 256) : width a ≤ 8 := by
  rw [show width a = (bitset a).card from width_agrees ⟨_,ha⟩]
  simpa using card_le_univ (bitset a)

private theorem emptyLoss (x : Fin 8) : bitContribution x 0 = -1 := by
  have h : ∀ x : Fin 8, bitContribution x 0 = -1 := by decide +kernel
  exact h x

private theorem force_subset (M T : Finset ℕ) (c : ℕ) (ht : T ⊆ M) (hh : highSets c ⊆ M)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M) : forcedMembers c T ⊆ M := by
  unfold forcedMembers
  apply union_subset (union_subset hh ht)
  intro u hu'
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu'
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact hu a (ht ha) b (ht hb)

/-- The direct score audit for the only residual unique-seven rank profiles. -/
theorem numeric_score_two_sixes (M : Finset ℕ) (c : ℕ)
    (hc : c ∈ highBoard) (hhigh : highSets c ⊆ M)
    (hlim : ∀ a ∈ M, a < 256)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (h6 : ∀ a ∈ M, width a = 6 → a = 159 ∨ a = c)
    (h7 : ∀ a ∈ M, width a = 7 → a = 127)
    (hmin : ∀ a ∈ M, a = 0 ∨ 3 ≤ width a)
    (ht : 13 ≤ (M.filter (fun a => width a = 3)).card)
    (ht' : (M.filter (fun a => width a = 3)).card ≤ 14) :
    ∃ x : Fin 8, 0 ≤ ∑ a ∈ M, bitContribution x a := by
  classical
  let T := M.filter (fun a => width a = 3)
  let P := forcedMembers c T
  let O := optionalMembers c P
  let R := M \ P
  have hT : T ⊆ M := filter_subset _ _
  have hP : P ⊆ M := force_subset M T c hT hhigh hu
  have hm159 : (159 : ℕ) ∈ M := hhigh (by simp [highSets])
  have hmc : c ∈ M := hhigh (by simp [highSets])
  have good (a : ℕ) (ha : a ∈ M) (b : ℕ) (hb : b ∈ M) :
      canMeet {c} a b = true := by
    have hm := hu a ha b hb
    have hl := widthBound (hlim _ hm)
    apply decide_eq_true_eq.mpr
    by_cases h : width (a ||| b) ≤ 5
    · exact Or.inl h
    by_cases hs : width (a ||| b) = 6
    · exact Or.inr (Or.inl (by simpa using h6 _ hm hs))
    by_cases hh : width (a ||| b) = 7
    · exact Or.inr (Or.inr (Or.inl (h7 _ hm hh)))
    · exact Or.inr (Or.inr (Or.inr (width8_eq (hlim _ hm) (by omega))))
  have low (r a : ℕ) (ha : a ∈ M) (hr : width a = r) : a ∈ lowBoard {c} r := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (hlim a ha),?_⟩
    simp only [hr,beq_self_eq_true,good a ha 159 hm159,Bool.true_and]
    apply List.all_eq_true.mpr
    intro b hb
    have he : b = c := by simpa using (decide_eq_true_eq.mp (List.mem_filter.mp hb).2)
    exact he ▸ good a ha c hmc
  have allow (a : ℕ) (ha : a ∈ M) : admitted c a := by
    rcases hmin a ha with h|h
    · exact Or.inl h
    have w := widthBound (hlim a ha)
    by_cases h5 : width a ≤ 5
    · exact Or.inr (Or.inr ⟨hlim a ha,h,h5,good a ha 159 hm159,good a ha c hmc⟩)
    rcases (show width a = 6 ∨
      width a = 7 ∨ width a = 8 by omega) with h|h|h
    · exact Or.inr (Or.inl (by rcases h6 a ha h with rfl|rfl <;> simp [highSets]))
    · exact Or.inr (Or.inl (by rw [h7 a ha h]; simp [highSets]))
    · exact Or.inr (Or.inl (by rw [width8_eq (hlim a ha) h]; simp [highSets]))
  have hb : (lowBoard {c} 3).length ≤ 256 := by
    unfold lowBoard
    exact (List.length_filter_le ..).trans_eq List.length_range
  have audit : auditCliques (canMeet {c}) (tripleAudit c) 256 T.card (lowBoard {c} 3) ∅ = true := by
    change 13 ≤ T.card at ht
    change T.card ≤ 14 at ht'
    rcases (show T.card = 13 ∨ T.card = 14 by omega) with h|h
    · rw [h]
      exact auditThirteen c hc
    · rw [h]
      exact auditFourteen c hc
  have res := auditCliques_sound (canMeet {c}) (tripleAudit c) 256 T.card (lowBoard {c} 3) ∅ T
    hb (fun a ha => low 3 a (mem_filter.mp ha).1 (mem_filter.mp ha).2) rfl
    (fun a ha b hb _ => good a (hT ha) b (hT hb)) audit
  rw [empty_union] at res
  obtain ⟨x,hx⟩ := decide_eq_true_eq.mp res (fun a ha => allow a (hP ha))
  have hO (a : ℕ) (ha : a ∈ R.erase 0) : a ∈ O := by
    obtain ⟨hn,hr⟩ := mem_erase.mp ha
    obtain ⟨hm,hp⟩ := mem_sdiff.mp hr
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (hlim a hm),?_,hp,fun b hb' => allow _ (hu a hm b (hP hb'))⟩
    rcases allow a hm with hz|hh|⟨_,h3,h5,_,_⟩
    · exact False.elim (hn hz)
    · exact False.elim (hp (mem_union_left _ (mem_union_left _ hh)))
    · have hw : width a ≠ 3 := fun h =>
        hp (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)))
      omega
  have hb₀ : (∑ a ∈ O, min 0 (bitContribution x a)) ≤ ∑ a ∈ R.erase 0, bitContribution x a := by
    have hs : R.erase 0 ⊆ O := fun _ => hO _
    calc
      _ ≤ ∑ a ∈ R.erase 0, min 0 (bitContribution x a) := by
        have h := sum_le_sum_of_subset_of_nonneg
          (f := fun a => -(min 0 (bitContribution x a))) hs
          (fun a _ _ => neg_nonneg.mpr (min_le_left ..))
        simpa only [sum_neg_distrib,neg_neg] using neg_le_neg h
      _ ≤ _ := sum_le_sum (fun _ _ => min_le_right ..)
  have hb₁ : (∑ a ∈ R.erase 0, bitContribution x a) - 1 ≤ ∑ a ∈ R, bitContribution x a := by
    by_cases hz : (0 : ℕ) ∈ R
    · rw [← sum_erase_add _ _ hz,emptyLoss]
      omega
    · rw [erase_eq_of_notMem hz]
      omega
  have splitS : (∑ a ∈ P, bitContribution x a) + ∑ a ∈ R, bitContribution x a =
      ∑ a ∈ M, bitContribution x a := by
    rw [add_comm,sum_sdiff hP]
  refine ⟨x,?_⟩
  change 0 ≤ (∑ a ∈ P, bitContribution x a) +
    (∑ a ∈ O, min 0 (bitContribution x a)) - 1 at hx
  omega

#print axioms numeric_score_two_sixes
end UnionClosedBoundary.EightOneSeven
