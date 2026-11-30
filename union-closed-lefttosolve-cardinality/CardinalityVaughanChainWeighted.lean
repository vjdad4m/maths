import CardinalityVaughanChainMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanChainWeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanChainWeights (decodeSubset 5 a)

private def vaughanChainWeightedLeaf0Yes : Finset ℕ := {31}
private def vaughanChainWeightedLeaf0No : Finset ℕ := ∅
private def vaughanChainWeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 19,11),(.stable 0 26,9),(.stable 1 26,34),(.stable 2 26,23),
  (.stable 2 28,2),(.stable 3 26,3),(.stable 4 19,23),(.stable 4 26,11),
  (.upper 5,12),(.stable 5 19,2),(.stable 5 28,26),(.stable 6 26,14),
  (.upper 9,10),(.stable 9 19,3),(.stable 10 28,10),(.stable 12 26,25),
  (.stable 16 27,22),(.stable 20 28,6),(.stable 24 28,2),(.join 3 9,4),
  (.join 3 13,8),(.join 3 21,10),(.join 6 8,4),(.join 6 9,1),
  (.join 6 20,6),(.join 7 8,17),(.join 8 17,4),(.join 9 17,7),
  (.join 13 17,9),(.join 18 20,5),(.join 20 24,3),(.present 31,100)}

private theorem vaughanChainWeightedLeaf0Valid :
    ∀ e∈vaughanChainWeightedLeaf0Rows,validMaskRow (range 32) vaughanChainMoves vaughanChainWeightedLeaf0Yes vaughanChainWeightedLeaf0No e.1=true := by decide
private theorem vaughanChainWeightedLeaf0Offset : maskCertificateOffset vaughanChainWeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanChainWeightedLeaf0Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanChainWeightedLeaf0Rows a=(1:ℤ)*vaughanChainWeightedMaskScore a := by decide

theorem vaughanChainWeighted_mask_law (S : Finset ℕ) (sub : S⊆range 32)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanChainMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanChainWeightedMaskScore a := by
  have top : 31∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 31 vaughanChain_full_move
    rw [vaughanChain_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 32) S vaughanChainMoves vaughanChainWeightedLeaf0Yes vaughanChainWeightedLeaf0No
    vaughanChainWeightedMaskScore vaughanChainWeightedLeaf0Rows 1 sub cl stable ?_ ?_
    vaughanChainWeightedLeaf0Valid (by decide) vaughanChainWeightedLeaf0Offset vaughanChainWeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanChainWeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanChainWeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanChainWeighted_mask_law
end UnionClosedBoundary
