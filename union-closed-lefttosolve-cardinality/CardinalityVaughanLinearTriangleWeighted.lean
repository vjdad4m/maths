import CardinalityVaughanLinearTriangleMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLinearTriangleWeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLinearTriangleWeights (decodeSubset 6 a)

private def vaughanLinearTriangleWeightedLeaf0Yes : Finset ℕ := {63}
private def vaughanLinearTriangleWeightedLeaf0No : Finset ℕ := ∅
private def vaughanLinearTriangleWeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 59,20),(.stable 0 62,16),(.stable 1 26,36),(.stable 1 52,8),
  (.stable 1 59,16),(.stable 2 41,30),(.stable 2 52,26),(.stable 3 52,68),
  (.stable 4 61,56),(.stable 5 26,49),(.stable 5 61,15),(.stable 6 41,68),
  (.stable 7 26,36),(.stable 7 41,24),(.stable 8 52,39),(.stable 9 52,16),
  (.stable 10 52,48),(.stable 11 41,6),(.stable 11 59,26),(.stable 12 52,33),
  (.stable 12 62,11),(.stable 13 41,32),(.stable 16 41,48),(.stable 17 61,25),
  (.stable 18 52,5),(.stable 19 41,29),(.stable 20 41,20),(.stable 22 26,27),
  (.stable 23 26,3),(.stable 33 26,13),(.stable 34 26,39),(.stable 34 62,9),
  (.stable 35 26,32),(.stable 36 26,48),(.stable 40 26,28),(.stable 44 26,4),
  (.stable 48 26,5),(.stable 48 41,21),(.stable 52 41,4),(.upper 56,1),
  (.join 2 49,4),(.join 4 25,4),(.join 5 26,4),(.join 8 38,9),
  (.join 9 20,28),(.join 9 28,4),(.join 12 42,4),(.join 14 18,9),
  (.join 14 32,23),(.join 17 38,23),(.join 18 33,32),(.join 18 48,2),
  (.join 19 21,3),(.join 21 37,28),(.join 21 50,1),(.join 22 50,5),
  (.join 24 32,25),(.join 24 33,3),(.join 37 41,4),(.present 63,216)}

private theorem vaughanLinearTriangleWeightedLeaf0Valid :
    ∀ e∈vaughanLinearTriangleWeightedLeaf0Rows,validMaskRow (range 64) vaughanLinearTriangleMoves vaughanLinearTriangleWeightedLeaf0Yes vaughanLinearTriangleWeightedLeaf0No e.1=true := by decide
private theorem vaughanLinearTriangleWeightedLeaf0Offset : maskCertificateOffset vaughanLinearTriangleWeightedLeaf0Rows<(4:ℤ) := by decide
private theorem vaughanLinearTriangleWeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLinearTriangleWeightedLeaf0Rows a=(4:ℤ)*vaughanLinearTriangleWeightedMaskScore a := by decide

theorem vaughanLinearTriangleWeighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLinearTriangleMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanLinearTriangleWeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLinearTriangle_full_move
    rw [vaughanLinearTriangle_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 64) S vaughanLinearTriangleMoves vaughanLinearTriangleWeightedLeaf0Yes vaughanLinearTriangleWeightedLeaf0No
    vaughanLinearTriangleWeightedMaskScore vaughanLinearTriangleWeightedLeaf0Rows 4 sub cl stable ?_ ?_
    vaughanLinearTriangleWeightedLeaf0Valid (by decide) vaughanLinearTriangleWeightedLeaf0Offset vaughanLinearTriangleWeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanLinearTriangleWeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanLinearTriangleWeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanLinearTriangleWeighted_mask_law
end UnionClosedBoundary
