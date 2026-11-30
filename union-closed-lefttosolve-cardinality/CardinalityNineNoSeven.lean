import CardinalityNineAtMostOneOctic
import CardinalityNineTwoOcticFive
import CardinalityNineOneSexticNoSeven
import CardinalityNineMultiSextics

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The nine-point inequality when the family has no seven-element member.
The numbers of sextics and octics are both unrestricted. -/
theorem cardinalityWeighted_nine_no_seven
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noSeven : ∀ A ∈ F, A.card ≠ 7) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  let O := F.filter (fun A => A.card = 8)
  by_cases e8 : O.card ≤ 1
  · exact cardinalityWeighted_nine_at_most_one_octic F U htop hU hsub hu e8
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A ∈ F) (hn : A.Nonempty) : 3 ≤ A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  let S := F.filter (fun A => A.card = 6)
  by_cases e6 : 2 ≤ S.card
  · obtain ⟨D,D0,E,E0,d⟩ := one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨hD,d6⟩ := mem_filter.mp D0
    obtain ⟨hE,g6⟩ := mem_filter.mp E0
    exact cardinalityWeighted_nine_multiple_octics_multiple_sixes_no_seven F U D E htop hU
      hD hE d6 g6 d hsub hu hmin noSeven (by change 2 ≤ O.card; omega)
  by_cases s0 : S.card = 0
  · obtain ⟨A,A0,B,B0,ab⟩ := one_lt_card.mp (by omega : 1 < O.card)
    obtain ⟨hA,a8⟩ := mem_filter.mp A0
    obtain ⟨hB,b8⟩ := mem_filter.mp B0
    refine cardinalityWeighted_nine_two_octics_no_six_seven F U A B htop hU
      hA a8 hB b8 ab hsub hu hmin ?_
    intro C hC
    have c6 : C.card ≠ 6 := by
      intro c
      have mm : C ∈ S := mem_filter.mpr ⟨hC,c⟩
      rw [card_eq_zero.mp s0] at mm
      exact notMem_empty _ mm
    have := noSeven _ hC
    omega
  have s1 : S.card = 1 := by omega
  obtain ⟨D,eq⟩ := card_eq_one.mp s1
  have dx : D ∈ S := by rw [eq]; exact mem_singleton_self _
  obtain ⟨hD,d6⟩ := mem_filter.mp dx
  refine cardinalityWeighted_nine_multiple_octics_one_six_no_seven F U D htop hU hD d6
    hsub hu hmin noSeven ?_ (by change 2 ≤ O.card; omega)
  intro A hA a6
  have e : A ∈ S := mem_filter.mpr ⟨hA,a6⟩
  rwa [eq,mem_singleton] at e

#print axioms cardinalityWeighted_nine_no_seven
end UnionClosedBoundary
