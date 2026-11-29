import CardinalityEightTenTriples
import CardinalityEightOneSevenRelabel
import CardinalityEightOneSevenScoreRelabel

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The weighted inequality on eight used points when there is at most one seven-set. -/
theorem cardinalityWeighted_eight_at_most_one_seven
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hb : (F.filter (fun A => A.card = 7)).card ≤ 1) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 6)
  let P := F.filter (fun A => A.card = 5)
  let B := F.filter (fun A => A.card = 7)
  let Q := F.filter (fun A => A.card = 4)
  let T := F.filter (fun A => A.card = 3)
  change B.card ≤ 1 at hb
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
  have caps := eight_unique_seven_rank_caps F U C D x hU hsub hu hcF hc hdF hd hxD hxC h7
    (show 2 ≤ S.card by omega)
  change
    (S.card = 2 ∧ T.card ≤ 14 ∧ Q.card ≤ 11) ∨
    (S.card = 3 ∧ T.card ≤ 11 ∧ Q.card ≤ 8) ∨
    (S.card = 4 ∧ T.card ≤ 11 ∧ Q.card ≤ 10) ∨
    (S.card = 5 ∧ T.card ≤ 11 ∧ Q.card ≤ 11) ∨
    (S.card = 6 ∧ T.card ≤ 15 ∧ Q.card ≤ 15) at caps
  have exactly2 (hs2 : S.card = 2) :
      ∀ X ∈ F, X.card = 6 → X = D ∨ X = E := by
    have hS : S = {D,E} := by
      symm
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff,hD,hES]
      · simp [hs2,hED.symm]
    intro X hX hX6
    have hm : X ∈ S := mem_filter.mpr ⟨hX,hX6⟩
    simpa [hS] using hm
  by_cases hDense : S.card = 2 ∧ 13 ≤ T.card
  · obtain ⟨hs,hl⟩ := hDense
    exact eight_unique_seven_two_sixes_high_triple_score F U C D E x hU htop hsub hu hmin
      hcF hc hdF hd heF he6 hED hxD hxC h7 (exactly2 hs) hl
      (by change T.card ≤ 14; rcases caps with h|h|h|h|h <;> omega)
  by_cases hs : S.card = 2 ∧ P.card ≤ 4
  · obtain ⟨hS2,hp⟩ := hs
    apply cardinalityWeighted_eight_two_sixes_unique_seven_four_fives F U C D E x
      htop hU hcF hc hdF hd hxC hxD hsub hu hmin heF he6 hED h7
    · exact exactly2 hS2
    · exact hp
  apply cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin
  change 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*B.card
  rcases caps with h|h|h|h|h <;> omega

#print axioms cardinalityWeighted_eight_at_most_one_seven
end UnionClosedBoundary
