import CardinalityElevenSixDeficitFrontier
import CardinalityElevenSixPairExtended
import CardinalityElevenSixGapDeficit

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

/-- This is the entire six-ten-set frontier on eleven points. Beyond
having just one or two negative optional scores, a remaining family
must keep each score above −71 and the negative pair above −57. -/
theorem cardinalityWeighted_eleven_six_gap_frontier
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11) (hsub : ∀ A∈F,A⊆U)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (six : (F.filter (fun A => A.card=10)).card=6)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card)
    (residual : ∀ E : OmissionShapeEncoding 11 F U, E.shape=sixLargeShape →
      (∀ A∈F,A.Nonempty → 3≤A.card) →
      ((sixNegativeOptional E).card=1 ∨ (sixNegativeOptional E).card=2) →
      (∀ i, (-70:ℤ)≤sixOptionalUpperScore E i) →
      (∀ i j, i≠j → sixOptionalUpperScore E i<0 → sixOptionalUpperScore E j<0 →
        (-56:ℤ)≤sixOptionalUpperScore E i+sixOptionalUpperScore E j) →
      ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_six_reduce_to_one_two F U htop hU hsub hu six small
  intro E sh hmin count
  by_cases extreme : ∃ i, sixOptionalUpperScore E i≤ -71
  · obtain ⟨i,hi⟩ := extreme
    exact cardinalityWeighted_eleven_six_large_gap_deficit E htop hU hsub hu hmin sh i hi small
  by_cases extreme_pair : ∃ i j, i≠j ∧ sixOptionalUpperScore E i<0 ∧ sixOptionalUpperScore E j<0 ∧
      sixOptionalUpperScore E i+sixOptionalUpperScore E j≤ -57
  · obtain ⟨i,j,ne,ni,nj,dep⟩ := extreme_pair
    exact cardinalityWeighted_eleven_six_large_pair_extended E htop hU hsub hu hmin sh i j ne ni nj dep small
  apply residual E sh hmin count
  · intro i
    have h : ¬sixOptionalUpperScore E i≤ -71 := fun q => extreme ⟨i,q⟩
    omega
  · intro i j ne ni nj
    have h : ¬sixOptionalUpperScore E i+sixOptionalUpperScore E j≤ -57 :=
      fun q => extreme_pair ⟨i,j,ne,ni,nj,q⟩
    omega

#print axioms cardinalityWeighted_eleven_six_gap_frontier
end UnionClosedBoundary.FiniteMask
