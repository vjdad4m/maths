import CardinalityEightNineTriples
import CardinalityEightTenTriplesManySevens
import CardinalityEightCoveringSixRankCredit
import CardinalityEightTwoSixesFewFives

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- At ten triples, the only remaining size profiles have a unique seven-set,
a six-set outside it, and either two six-sets with three or four quintics,
or three six-sets with between two and four quintics. -/
theorem cardinalityWeighted_eight_ten_triples_residual
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 10)
    (hres : ¬ (((F.filter (fun A => A.card = 6)).card = 2 ∧
         3 ≤ (F.filter (fun A => A.card = 5)).card ∧ (F.filter (fun A => A.card = 5)).card ≤ 4) ∨
        ((F.filter (fun A => A.card = 6)).card = 3 ∧
         2 ≤ (F.filter (fun A => A.card = 5)).card ∧ (F.filter (fun A => A.card = 5)).card ≤ 4))) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let P := F.filter (fun A => A.card = 5)
  let B := F.filter (fun A => A.card = 7)
  let Q := F.filter (fun A => A.card = 4)
  let T := F.filter (fun A => A.card = 3)
  change ¬ ((S.card = 2 ∧ 3 ≤ P.card ∧ P.card ≤ 4) ∨
    (S.card = 3 ∧ 2 ≤ P.card ∧ P.card ≤ 4)) at hres
  by_cases h9 : T.card ≤ 9
  · exact cardinalityWeighted_eight_at_most_nine_triples F U htop hU hsub hu hmin h9
  by_cases hb2 : 2 ≤ B.card
  · exact cardinalityWeighted_eight_ten_triples_many_sevens F U htop hU hsub hu hmin ht hb2
  by_cases hb0 : B.card = 0
  · exact cardinalityWeighted_eight_no_seven F U htop hU hsub hu hmin (fun A hA h =>
      notMem_empty A (card_eq_zero.mp hb0 ▸ mem_filter.mpr ⟨hA,h⟩))
  obtain ⟨C,hBC⟩ := card_eq_one.mp (show B.card = 1 by omega)
  have hCF : C ∈ B := by rw [hBC]; exact mem_singleton_self _
  obtain ⟨hcF,hc⟩ := mem_filter.mp hCF
  have h7 (A : Finset V) (ha : A ∈ F) (h7A : A.card = 7) : A = C := by
    have hm : A ∈ B := mem_filter.mpr ⟨ha,h7A⟩
    rwa [hBC,mem_singleton] at hm
  by_cases hl : ∀ A ∈ F, A.card = 6 → A ⊆ C
  · exact cardinalityWeighted_eight_unique_seven_no_outside_six F U C htop hU hcF hc hsub hu hmin h7 hl
  push Not at hl
  obtain ⟨D,hdF,hd,hDC⟩ := hl
  obtain ⟨x,hxD,hxC⟩ := not_subset.mp hDC
  have hD : D ∈ S := mem_filter.mpr ⟨hdF,hd⟩
  by_cases hs1 : S.card ≤ 1
  · exact cardinalityWeighted_eight_unique_outside_six_unique_seven F U C D x htop hU
      hcF hc hdF hd hxC hxD hsub hu hmin h7
      (fun A hA hA6 => card_le_one.mp hs1 A (mem_filter.mpr ⟨hA,hA6⟩) D hD)
  by_cases hF : ∀ A ∈ F, A.card ≠ 5
  · exact cardinalityWeighted_eight_outside_six_unique_seven_no_fives F U C D x htop hU
      hcF hc hdF hd hxC hxD hsub hu hmin h7 hF
  push Not at hF
  obtain ⟨A,hA,hA5⟩ := hF
  have hFs : 1 ≤ P.card := card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,hA5⟩⟩
  have hrest : 0 < (S.erase D).card := by rw [card_erase_of_mem hD]; omega
  obtain ⟨E,hE⟩ := card_pos.mp hrest
  obtain ⟨hED,hES⟩ := mem_erase.mp hE
  obtain ⟨heF,he6⟩ := mem_filter.mp hES
  have hDEU : D ∪ E = U := by
    have hsubDE : D ∪ E ⊆ U := union_subset (hsub D hdF) (hsub E heF)
    have hN : (D ∪ E).card ≠ 7 := fun h => hxC (h7 _ (hu D hdF E heF) h ▸ mem_union_left _ hxD)
    have hdE : ¬ E ⊆ D := fun h => hED (eq_of_subset_of_card_le h (by omega))
    have hlt := card_lt_card (show D ⊂ D ∪ E from ssubset_of_subset_of_ne subset_union_left
      (fun he => hdE (he ▸ subset_union_right)))
    exact eq_of_subset_of_card_le hsubDE (by omega)
  by_cases hP5 : 5 ≤ P.card
  · apply cardinalityWeighted_eight_covering_six_rank_budget F U D E C htop hU
      hdF hd heF he6 hED.symm hDEU hcF hc hsub hu hmin
    change 99 * (T.card : ℤ) ≤ 842 + 23 * (P.card : ℤ) + 18 * (S.card : ℤ)
    have zt : (T.card : ℤ) ≤ 10 := by exact_mod_cast ht
    have zp : (5 : ℤ) ≤ P.card := by exact_mod_cast hP5
    have zs : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    omega
  by_cases hS2 : S.card = 2
  · apply cardinalityWeighted_eight_two_sixes_unique_seven_few_fives F U C D E x
      htop hU hcF hc hdF hd hxC hxD hsub hu hmin heF he6 hED h7
    · have hS : S = {D,E} := by
        symm
        apply eq_of_subset_of_card_le
        · simp [insert_subset_iff,hD,hES]
        · simp [hS2,hED.symm]
      intro X hX hX6
      have hm : X ∈ S := mem_filter.mpr ⟨hX,hX6⟩
      simpa [hS] using hm
    · change P.card ≤ 2
      omega
  have hQ := eight_quartics_bounded_by_quintics F U hU hsub hu
  change 4*Q.card ≤ 56 + 10*P.card at hQ
  apply cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin
  change 11*T.card + 4*Q.card ≤ 63 + 7*P.card + 22*S.card + 41*B.card
  change T.card ≤ 10 at ht
  by_cases hS3 : S.card = 3
  · have hP1 : P.card = 1 := by omega
    omega
  · omega

#print axioms cardinalityWeighted_eight_ten_triples_residual
end UnionClosedBoundary
