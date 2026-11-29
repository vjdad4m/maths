import CardinalityEightEightTriples
import CardinalityEightUniqueOutsideSixUniqueSeven
import CardinalityEightNineTriplesCoveringSixes
import CardinalityEightOutsideSixNoFives

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- All eight-element supports with at most nine triples satisfy the
cardinality-weighted union-closed inequality. -/
theorem cardinalityWeighted_eight_at_most_nine_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 9) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let B := F.filter (fun A => A.card = 7)
  let S := F.filter (fun A => A.card = 6)
  by_cases hb2 : 2 ≤ B.card
  · apply cardinalityWeighted_eight_many_seven_sets F U htop hU hsub hu hmin hb2
    have hb8 : B.card ≤ 8 := by
      calc
        _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
            mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
        _ = 8 := by rw [card_powersetCard,hU]; decide
    have hth : 9 ≤ sevenThreshold B.card := by
      rcases (show B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5 ∨
          B.card = 6 ∨ B.card = 7 ∨ B.card = 8 by omega) with h|h|h|h|h|h|h <;> rw [h] <;> decide
    exact ht.trans hth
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
  have hFs : 1 ≤ (F.filter (fun A => A.card = 5)).card := card_pos.mpr
    ⟨A,mem_filter.mpr ⟨hA,hA5⟩⟩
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
  exact cardinalityWeighted_eight_nine_triples_covering_sixes_and_five F U D E C htop hU
    hdF hd heF he6 hED.symm hDEU hcF hc hsub hu hmin ht hFs

#print axioms cardinalityWeighted_eight_at_most_nine_triples
end UnionClosedBoundary
