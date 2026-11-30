import CardinalityElevenNoFiveFiveCoatoms
import CardinalityElevenUniqueFiveEightCoatoms
import CardinalityElevenDisjointFivesTenCoatoms
import CardinalityElevenOverlapFivesTenCoatoms
import CardinalityElevenLargeOverlapFives

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On eleven used points, ten or more coatoms and at most two quintic
members suffice. The proof handles every possible intersection of the
two quintics. -/
theorem cardinalityWeighted_eleven_ten_coatoms_at_most_two_fives
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ D∈F, A∪D∈F)
    (all : 10≤(F.filter (fun A => A.card=10)).card)
    (few : (F.filter (fun A => A.card=5)).card≤2) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  let Q := F.filter (fun A => A.card=5)
  have casesQ : Q.card=0∨Q.card=1∨Q.card=2 := by
    change Q.card≤2 at few
    omega
  rcases casesQ with n|n|n
  · have no (A : Finset V) (aF : A∈F) : A.card≠5 := by
      intro e
      have aQ : A∈Q := mem_filter.mpr ⟨aF,e⟩
      rw [card_eq_zero.mp n] at aQ
      exact notMem_empty _ aQ
    exact cardinalityWeighted_eleven_no_five_five_coatoms F U htop u11 hsub hu no (by omega)
  · exact cardinalityWeighted_eleven_eight_coatoms_unique_five F U htop u11 hsub hu (by omega) n
  · obtain ⟨B,C,ne,e⟩ := card_eq_two.mp n
    have bQ : B∈Q := by rw [e]; simp
    have cQ : C∈Q := by rw [e]; simp
    have b5 := (mem_filter.mp bQ).2
    have c5 := (mem_filter.mp cQ).2
    have k : (B∩C).card < 5 := by
      by_contra! h
      have b := eq_of_subset_of_card_le (inter_subset_left : B∩C⊆B) (by omega)
      have c := eq_of_subset_of_card_le (inter_subset_right : B∩C⊆C) (by omega)
      exact ne (b.symm.trans c)
    by_cases z : (B∩C).card=0
    · exact cardinalityWeighted_eleven_ten_coatoms_disjoint_two_fives F U B C htop u11 hsub hu all e
        (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp z))
    by_cases o : (B∩C).card=1
    · obtain ⟨a,ha⟩ := card_eq_one.mp o
      exact cardinalityWeighted_eleven_ten_coatoms_overlap_two_fives F U B C a htop u11 hsub hu all e ha
    exact cardinalityWeighted_eleven_ten_coatoms_large_overlap_two_fives F U B C htop u11 hsub hu all e (by omega)

#print axioms cardinalityWeighted_eleven_ten_coatoms_at_most_two_fives
end UnionClosedBoundary
