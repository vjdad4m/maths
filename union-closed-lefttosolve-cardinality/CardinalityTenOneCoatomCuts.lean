import CardinalityFiniteTwoUpper
import CardinalityNineComplete

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)
variable {V : Type*} [DecidableEq V]

def tenOneCoatomCuts : List OmissionShape := [[(1,0),(2,7)],[(1,7),(2,0)],[(1,9)]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem firstCut : twoUpperCheck 10 [(1,0),(2,7)] 6 1022 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem secondCut : twoUpperCheck 10 [(1,7),(2,0)] 1 255 := by decide +kernel

theorem cardinalityWeighted_ten_one_coatom_cuts
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (hu10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (D : OmissionShapeEncoding 10 F U) (shape : D.shape∈tenOneCoatomCuts) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  simp only [tenOneCoatomCuts,List.mem_cons,List.not_mem_nil,or_false] at shape
  rcases shape with sh|sh|sh
  · have check : twoUpperCheck 10 D.shape 6 1022 := sh.symm ▸ firstCut
    refine cardinalityWeighted_two_upper D htop hu10 hsub hu 6 1022 check ?_
    intro G gn gc h
    have dim : 10-rank 10 6≤9 := by decide +kernel
    exact cardinalityWeighted_nine G gn gc (h.trans dim)
  · have check : twoUpperCheck 10 D.shape 1 255 := sh.symm ▸ secondCut
    refine cardinalityWeighted_two_upper D htop hu10 hsub hu 1 255 check ?_
    intro G gn gc h
    have dim : 10-rank 10 1≤9 := by decide +kernel
    exact cardinalityWeighted_nine G gn gc (h.trans dim)
  · exact cardinalityWeighted_finite_single_core 10 1 9 (by decide) (by decide) F U htop hu10 hsub hu D
      sh cardinalityWeighted_nine

#print axioms cardinalityWeighted_ten_one_coatom_cuts
end UnionClosedBoundary.FiniteMask
