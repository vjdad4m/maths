import CardinalityVaughanStarMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanStarWeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanStarWeights (decodeSubset 5 a)

private def vaughanStarWeightedLeaf0Yes : Finset ℕ := {31}
private def vaughanStarWeightedLeaf0No : Finset ℕ := ∅
private def vaughanStarWeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 25,8),(.stable 0 29,4),(.stable 1 26,5),(.stable 1 28,13),
  (.stable 2 25,10),(.stable 2 26,8),(.upper 3,2),(.stable 3 25,2),
  (.stable 4 26,18),(.stable 5 25,4),(.stable 8 28,4),(.stable 8 29,9),
  (.stable 16 27,10),(.stable 18 25,3),(.stable 24 30,6),(.join 3 8,1),
  (.join 3 20,11),(.join 5 10,11),(.join 5 16,1),(.join 6 8,1),
  (.join 6 9,4),(.join 6 17,10),(.join 6 18,1),(.join 7 9,6),
  (.join 9 12,1),(.join 12 16,4),(.join 12 18,6),(.join 17 18,1),
  (.present 31,60)}

private theorem vaughanStarWeightedLeaf0Valid :
    ∀ e∈vaughanStarWeightedLeaf0Rows,validMaskRow (range 32) vaughanStarMoves vaughanStarWeightedLeaf0Yes vaughanStarWeightedLeaf0No e.1=true := by decide
private theorem vaughanStarWeightedLeaf0Offset : maskCertificateOffset vaughanStarWeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanStarWeightedLeaf0Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanStarWeightedLeaf0Rows a=(1:ℤ)*vaughanStarWeightedMaskScore a := by decide

theorem vaughanStarWeighted_mask_law (S : Finset ℕ) (sub : S⊆range 32)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanStarMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanStarWeightedMaskScore a := by
  have top : 31∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 31 vaughanStar_full_move
    rw [vaughanStar_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 32) S vaughanStarMoves vaughanStarWeightedLeaf0Yes vaughanStarWeightedLeaf0No
    vaughanStarWeightedMaskScore vaughanStarWeightedLeaf0Rows 1 sub cl stable ?_ ?_
    vaughanStarWeightedLeaf0Valid (by decide) vaughanStarWeightedLeaf0Offset vaughanStarWeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanStarWeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanStarWeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanStarWeighted_mask_law
end UnionClosedBoundary
