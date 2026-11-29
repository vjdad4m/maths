import CardinalityEightOutsideQuintics
import CardinalityEightZeroOutsideQuintics
import CardinalityEightUniqueOutsideQuintic
import CardinalityEightUniqueOutsideQuinticNoTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- With a unique seven-element member C, this closes all arrangements
where every six-element member is contained in C. There is no restriction
on the number of three-element members. -/
theorem cardinalityWeighted_eight_unique_seven_no_outside_six
    (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 8) (hcF : C ∈ F) (hc : C.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h7 : ∀ A ∈ F, A.card = 7 → A = C)
    (h6 : ∀ A ∈ F, A.card = 6 → A ⊆ C) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  have c1 : (U \ C).card = 1 := by rw [card_sdiff_of_subset (hsub C hcF),hU,hc]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U \ C).card by omega)
  obtain ⟨hxU,hxC⟩ := mem_sdiff.mp hx
  have hout : ∀ A ∈ F, x ∈ A → A ≠ U → A.card ≤ 5 := by
    intro A hA hax hn
    have hlt := card_lt_card (ssubset_of_subset_of_ne (hsub A hA) hn)
    have hA7 : A.card ≠ 7 := fun h => hxC (h7 A hA h ▸ hax)
    have hA6 : A.card ≠ 6 := fun h => hxC (h6 A hA h hax)
    omega
  let P := F.filter (fun A => x ∈ A ∧ A.card = 5)
  by_cases hP0 : P.card = 0
  · apply cardinalityWeighted_eight_zero_outside_quintics F U C x htop hU hcF hc
      hxU hxC hsub hu hmin
    intro A ha hax hn
    have hB := hout A ha hax hn
    have hN : A.card ≠ 5 := by
      intro h5
      have hAP : A ∈ P := mem_filter.mpr ⟨ha,hax,h5⟩
      rw [card_eq_zero.mp hP0] at hAP
      exact notMem_empty A hAP
    omega
  by_cases hP2 : 2 ≤ P.card
  · exact cardinalityWeighted_eight_two_outside_quintics F U C x htop hU hcF hc
      hxU hxC hsub hu (fun A hA hax hn => ⟨hmin A hA ⟨x,hax⟩,hout A hA hax hn⟩) hP2
  have hP1 : P.card = 1 := by omega
  obtain ⟨D,hPD⟩ := card_eq_one.mp hP1
  have hD : D ∈ P := by rw [hPD]; exact mem_singleton_self _
  obtain ⟨hdF,hDx,hD5⟩ := mem_filter.mp hD
  have huniq : ∀ A ∈ F, x ∈ A → A.card = 5 → A = D := by
    intro A ha hax h5
    have hh : A ∈ P := mem_filter.mpr ⟨ha,hax,h5⟩
    rw [hPD] at hh
    exact mem_singleton.mp hh
  by_cases hT : ∃ A ∈ F, x ∈ A ∧ A.card = 3
  · exact cardinalityWeighted_eight_unique_outside_quintic_with_triple F U C D x
      htop hU hcF hc hdF hD5 hxU hxC hDx hsub hu hmin hout huniq hT
  · exact cardinalityWeighted_eight_unique_outside_quintic_without_triple F U C D x
      htop hU hcF hc hdF hD5 hxU hxC hDx hsub hu hmin hout huniq
      (fun A ha hax h3 => hT ⟨A,ha,hax,h3⟩)

#print axioms cardinalityWeighted_eight_unique_seven_no_outside_six
end UnionClosedBoundary
