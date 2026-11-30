import CardinalityVaughanTriangleMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanTriangleWeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanTriangleWeights (decodeSubset 4 a)

private def vaughanTriangleWeightedLeaf0Yes : Finset ℕ := {15}
private def vaughanTriangleWeightedLeaf0No : Finset ℕ := ∅
private def vaughanTriangleWeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 11,5),(.stable 0 13,3),(.upper 1,3),(.stable 1 11,1),
  (.stable 2 14,5),(.stable 4 14,5),(.upper 8,7),(.stable 10 11,4),
  (.join 1 6,6),(.join 2 4,5),(.join 3 5,1),(.join 3 6,3),
  (.join 5 8,3),(.join 9 12,4),(.present 15,32)}

private theorem vaughanTriangleWeightedLeaf0Valid :
    ∀ e∈vaughanTriangleWeightedLeaf0Rows,validMaskRow (range 16) vaughanTriangleMoves vaughanTriangleWeightedLeaf0Yes vaughanTriangleWeightedLeaf0No e.1=true := by decide
private theorem vaughanTriangleWeightedLeaf0Offset : maskCertificateOffset vaughanTriangleWeightedLeaf0Rows<(2:ℤ) := by decide
private theorem vaughanTriangleWeightedLeaf0Coeff :
    ∀ a∈range 16,maskCertificateCoeff vaughanTriangleWeightedLeaf0Rows a=(2:ℤ)*vaughanTriangleWeightedMaskScore a := by decide

theorem vaughanTriangleWeighted_mask_law (S : Finset ℕ) (sub : S⊆range 16)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanTriangleMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanTriangleWeightedMaskScore a := by
  have top : 15∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 15 vaughanTriangle_full_move
    rw [vaughanTriangle_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 16) S vaughanTriangleMoves vaughanTriangleWeightedLeaf0Yes vaughanTriangleWeightedLeaf0No
    vaughanTriangleWeightedMaskScore vaughanTriangleWeightedLeaf0Rows 2 sub cl stable ?_ ?_
    vaughanTriangleWeightedLeaf0Valid (by decide) vaughanTriangleWeightedLeaf0Offset vaughanTriangleWeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanTriangleWeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanTriangleWeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanTriangleWeighted_mask_law
end UnionClosedBoundary
