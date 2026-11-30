import CardinalityVaughanTriangleMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanTriangleOrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanTriangleWeights (decodeSubset 4 a)

private def vaughanTriangleOrdinaryLeaf0Yes : Finset ℕ := {15}
private def vaughanTriangleOrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanTriangleOrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 11,2),(.stable 0 13,2),(.stable 8 14,2),(.join 1 6,2),
  (.join 2 4,2),(.present 15,4)}

private theorem vaughanTriangleOrdinaryLeaf0Valid :
    ∀ e∈vaughanTriangleOrdinaryLeaf0Rows,validMaskRow (range 16) vaughanTriangleMoves vaughanTriangleOrdinaryLeaf0Yes vaughanTriangleOrdinaryLeaf0No e.1=true := by decide
private theorem vaughanTriangleOrdinaryLeaf0Offset : maskCertificateOffset vaughanTriangleOrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanTriangleOrdinaryLeaf0Coeff :
    ∀ a∈range 16,maskCertificateCoeff vaughanTriangleOrdinaryLeaf0Rows a=(1:ℤ)*vaughanTriangleOrdinaryMaskScore a := by decide

theorem vaughanTriangleOrdinary_mask_law (S : Finset ℕ) (sub : S⊆range 16)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanTriangleMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanTriangleOrdinaryMaskScore a := by
  have top : 15∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 15 vaughanTriangle_full_move
    rw [vaughanTriangle_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 16) S vaughanTriangleMoves vaughanTriangleOrdinaryLeaf0Yes vaughanTriangleOrdinaryLeaf0No
    vaughanTriangleOrdinaryMaskScore vaughanTriangleOrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
    vaughanTriangleOrdinaryLeaf0Valid (by decide) vaughanTriangleOrdinaryLeaf0Offset vaughanTriangleOrdinaryLeaf0Coeff
  · intro a ha
    simp only [vaughanTriangleOrdinaryLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanTriangleOrdinaryLeaf0No,notMem_empty] at ha

#print axioms vaughanTriangleOrdinary_mask_law
end UnionClosedBoundary
