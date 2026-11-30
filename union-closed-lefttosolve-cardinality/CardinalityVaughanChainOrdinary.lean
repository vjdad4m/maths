import CardinalityVaughanChainMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanChainOrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanChainWeights (decodeSubset 5 a)

private def vaughanChainOrdinaryLeaf0Yes : Finset ℕ := {31,0}
private def vaughanChainOrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanChainOrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 19,6),(.stable 0 26,12),(.stable 0 27,16),(.stable 0 28,6),
  (.stable 0 30,16),(.upper 1,4),(.stable 1 28,10),(.upper 4,6),
  (.stable 4 19,10),(.upper 5,12),(.join 1 16,2),(.join 2 9,2),
  (.join 2 12,2),(.join 2 16,2),(.join 2 20,4),(.join 3 9,2),
  (.join 3 12,4),(.join 6 8,2),(.join 6 9,2),(.join 6 16,2),
  (.join 7 13,2),(.join 8 16,2),(.join 8 17,6),(.present 0,36),
  (.present 31,20)}

private theorem vaughanChainOrdinaryLeaf0Valid :
    ∀ e∈vaughanChainOrdinaryLeaf0Rows,validMaskRow (range 32) vaughanChainMoves vaughanChainOrdinaryLeaf0Yes vaughanChainOrdinaryLeaf0No e.1=true := by decide
private theorem vaughanChainOrdinaryLeaf0Offset : maskCertificateOffset vaughanChainOrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanChainOrdinaryLeaf0Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanChainOrdinaryLeaf0Rows a=(1:ℤ)*vaughanChainOrdinaryMaskScore a := by decide

private def vaughanChainOrdinaryLeaf1Yes : Finset ℕ := {31}
private def vaughanChainOrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanChainOrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 19,6),(.stable 1 26,10),(.stable 2 26,4),(.stable 2 28,6),
  (.stable 4 19,2),(.stable 4 26,10),(.stable 4 28,4),(.stable 5 19,2),
  (.stable 5 28,10),(.stable 7 19,2),(.stable 9 19,6),(.lower 11,2),
  (.stable 12 28,2),(.lower 15,2),(.stable 16 26,8),(.lower 18,2),
  (.stable 20 19,4),(.lower 22,6),(.lower 24,2),(.lower 25,2),
  (.join 3 8,2),(.join 3 12,4),(.join 6 8,4),(.join 6 13,2),
  (.join 8 17,4),(.present 31,20),(.absent 0,20)}

private theorem vaughanChainOrdinaryLeaf1Valid :
    ∀ e∈vaughanChainOrdinaryLeaf1Rows,validMaskRow (range 32) vaughanChainMoves vaughanChainOrdinaryLeaf1Yes vaughanChainOrdinaryLeaf1No e.1=true := by decide
private theorem vaughanChainOrdinaryLeaf1Offset : maskCertificateOffset vaughanChainOrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanChainOrdinaryLeaf1Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanChainOrdinaryLeaf1Rows a=(1:ℤ)*vaughanChainOrdinaryMaskScore a := by decide

theorem vaughanChainOrdinary_mask_law (S : Finset ℕ) (sub : S⊆range 32)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanChainMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanChainOrdinaryMaskScore a := by
  have top : 31∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 31 vaughanChain_full_move
    rw [vaughanChain_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 32) S vaughanChainMoves vaughanChainOrdinaryLeaf0Yes vaughanChainOrdinaryLeaf0No
      vaughanChainOrdinaryMaskScore vaughanChainOrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanChainOrdinaryLeaf0Valid (by decide) vaughanChainOrdinaryLeaf0Offset vaughanChainOrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanChainOrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanChainOrdinaryLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 32) S vaughanChainMoves vaughanChainOrdinaryLeaf1Yes vaughanChainOrdinaryLeaf1No
      vaughanChainOrdinaryMaskScore vaughanChainOrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
      vaughanChainOrdinaryLeaf1Valid (by decide) vaughanChainOrdinaryLeaf1Offset vaughanChainOrdinaryLeaf1Coeff
    · intro a ha
      simp only [vaughanChainOrdinaryLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanChainOrdinaryLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanChainOrdinary_mask_law
end UnionClosedBoundary
