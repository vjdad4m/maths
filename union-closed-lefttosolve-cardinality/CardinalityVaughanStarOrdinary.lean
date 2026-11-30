import CardinalityVaughanStarMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanStarOrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanStarWeights (decodeSubset 5 a)

private def vaughanStarOrdinaryLeaf0Yes : Finset ℕ := {31,0}
private def vaughanStarOrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanStarOrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 25,4),(.stable 0 26,4),(.stable 0 27,8),(.stable 0 28,4),
  (.stable 0 29,8),(.stable 0 30,8),(.join 1 8,4),(.join 1 10,2),
  (.join 1 18,2),(.join 2 4,4),(.join 2 12,2),(.join 2 20,2),
  (.join 3 20,4),(.join 4 16,4),(.join 5 8,2),(.join 5 16,2),
  (.join 6 9,6),(.join 6 17,2),(.present 0,24),(.present 31,12)}

private theorem vaughanStarOrdinaryLeaf0Valid :
    ∀ e∈vaughanStarOrdinaryLeaf0Rows,validMaskRow (range 32) vaughanStarMoves vaughanStarOrdinaryLeaf0Yes vaughanStarOrdinaryLeaf0No e.1=true := by decide
private theorem vaughanStarOrdinaryLeaf0Offset : maskCertificateOffset vaughanStarOrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanStarOrdinaryLeaf0Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanStarOrdinaryLeaf0Rows a=(1:ℤ)*vaughanStarOrdinaryMaskScore a := by decide

private def vaughanStarOrdinaryLeaf1Yes : Finset ℕ := {31}
private def vaughanStarOrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanStarOrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 25,4),(.stable 1 26,3),(.stable 2 26,2),(.stable 2 28,6),
  (.stable 4 25,1),(.stable 4 26,2),(.stable 4 28,4),(.stable 5 25,2),
  (.stable 8 29,5),(.stable 10 26,2),(.lower 13,1),(.lower 14,1),
  (.lower 15,5),(.stable 16 27,5),(.lower 22,1),(.lower 23,4),
  (.join 1 18,1),(.join 3 8,1),(.join 3 9,1),(.join 3 12,1),
  (.join 3 16,1),(.join 4 9,1),(.join 5 20,2),(.join 6 12,1),
  (.join 6 17,2),(.join 6 18,1),(.present 31,12),(.absent 0,12)}

private theorem vaughanStarOrdinaryLeaf1Valid :
    ∀ e∈vaughanStarOrdinaryLeaf1Rows,validMaskRow (range 32) vaughanStarMoves vaughanStarOrdinaryLeaf1Yes vaughanStarOrdinaryLeaf1No e.1=true := by decide
private theorem vaughanStarOrdinaryLeaf1Offset : maskCertificateOffset vaughanStarOrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanStarOrdinaryLeaf1Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanStarOrdinaryLeaf1Rows a=(1:ℤ)*vaughanStarOrdinaryMaskScore a := by decide

theorem vaughanStarOrdinary_mask_law (S : Finset ℕ) (sub : S⊆range 32)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanStarMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanStarOrdinaryMaskScore a := by
  have top : 31∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 31 vaughanStar_full_move
    rw [vaughanStar_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 32) S vaughanStarMoves vaughanStarOrdinaryLeaf0Yes vaughanStarOrdinaryLeaf0No
      vaughanStarOrdinaryMaskScore vaughanStarOrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanStarOrdinaryLeaf0Valid (by decide) vaughanStarOrdinaryLeaf0Offset vaughanStarOrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanStarOrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanStarOrdinaryLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 32) S vaughanStarMoves vaughanStarOrdinaryLeaf1Yes vaughanStarOrdinaryLeaf1No
      vaughanStarOrdinaryMaskScore vaughanStarOrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
      vaughanStarOrdinaryLeaf1Valid (by decide) vaughanStarOrdinaryLeaf1Offset vaughanStarOrdinaryLeaf1Coeff
    · intro a ha
      simp only [vaughanStarOrdinaryLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanStarOrdinaryLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanStarOrdinary_mask_law
end UnionClosedBoundary
