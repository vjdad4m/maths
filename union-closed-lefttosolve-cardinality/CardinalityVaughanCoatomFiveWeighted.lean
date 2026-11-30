import CardinalityVaughanCoatomFiveMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanCoatomFiveWeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanCoatomFiveWeights (decodeSubset 5 a)

private def vaughanCoatomFiveWeightedLeaf0Yes : Finset ℕ := {31}
private def vaughanCoatomFiveWeightedLeaf0No : Finset ℕ := ∅
private def vaughanCoatomFiveWeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 15,10),(.stable 1 15,11),(.stable 1 23,1),(.stable 2 27,6),
  (.stable 3 27,10),(.upper 4,1),(.stable 4 29,11),(.upper 6,7),
  (.stable 8 30,12),(.stable 10 30,10),(.upper 12,2),(.stable 16 23,12),
  (.stable 20 23,1),(.stable 24 27,6),(.join 1 6,2),(.join 2 9,2),
  (.join 2 12,2),(.join 2 17,2),(.join 2 24,2),(.join 4 18,2),
  (.join 5 8,2),(.join 5 18,8),(.join 6 9,1),(.join 9 20,7),
  (.join 12 16,2),(.join 12 17,4),(.join 17 20,2),(.join 17 24,2),
  (.present 31,50)}

private theorem vaughanCoatomFiveWeightedLeaf0Valid :
    ∀ e∈vaughanCoatomFiveWeightedLeaf0Rows,validMaskRow (range 32) vaughanCoatomFiveMoves vaughanCoatomFiveWeightedLeaf0Yes vaughanCoatomFiveWeightedLeaf0No e.1=true := by decide
private theorem vaughanCoatomFiveWeightedLeaf0Offset : maskCertificateOffset vaughanCoatomFiveWeightedLeaf0Rows<(2:ℤ) := by decide
private theorem vaughanCoatomFiveWeightedLeaf0Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanCoatomFiveWeightedLeaf0Rows a=(2:ℤ)*vaughanCoatomFiveWeightedMaskScore a := by decide

theorem vaughanCoatomFiveWeighted_mask_law (S : Finset ℕ) (sub : S⊆range 32)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanCoatomFiveMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanCoatomFiveWeightedMaskScore a := by
  have top : 31∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 31 vaughanCoatomFive_full_move
    rw [vaughanCoatomFive_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 32) S vaughanCoatomFiveMoves vaughanCoatomFiveWeightedLeaf0Yes vaughanCoatomFiveWeightedLeaf0No
    vaughanCoatomFiveWeightedMaskScore vaughanCoatomFiveWeightedLeaf0Rows 2 sub cl stable ?_ ?_
    vaughanCoatomFiveWeightedLeaf0Valid (by decide) vaughanCoatomFiveWeightedLeaf0Offset vaughanCoatomFiveWeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanCoatomFiveWeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanCoatomFiveWeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanCoatomFiveWeighted_mask_law
end UnionClosedBoundary
