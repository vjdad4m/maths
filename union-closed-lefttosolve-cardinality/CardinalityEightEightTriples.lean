import CardinalityEightSevenThreshold
import CardinalityEightUniqueSevenNoOutsideSix
import CardinalityEightOutsideSixEightTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The eight-element union-closed cardinality inequality holds for all
families with at most eight three-element members. -/
theorem cardinalityWeighted_eight_at_most_eight_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 8) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let B := F.filter (fun A => A.card = 7)
  let S := F.filter (fun A => A.card = 6)
  by_cases hr : B.card ≠ 1 ∨ 2 ≤ S.card
  · exact cardinalityWeighted_eight_eight_triples_residual F U htop hU hsub hu hmin ht hr
  push Not at hr
  obtain ⟨C,hBC⟩ := card_eq_one.mp hr.1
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
  have h6 (A : Finset V) (ha : A ∈ F) (hA6 : A.card = 6) : A = D :=
    card_le_one.mp (show S.card ≤ 1 by omega) A (mem_filter.mpr ⟨ha,hA6⟩) D hD
  exact cardinalityWeighted_eight_outside_six_at_most_eight_triples F U C D x
    htop hU hcF hc hdF hd hxC hxD hsub hu hmin h7 h6 ht

#print axioms cardinalityWeighted_eight_at_most_eight_triples
end UnionClosedBoundary
