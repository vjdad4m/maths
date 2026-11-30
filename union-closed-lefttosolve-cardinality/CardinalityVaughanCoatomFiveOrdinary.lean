import CardinalityVaughanCoatomFiveMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanCoatomFiveOrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanCoatomFiveWeights (decodeSubset 5 a)

private def vaughanCoatomFiveOrdinaryLeaf0Yes : Finset ℕ := {31,0}
private def vaughanCoatomFiveOrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanCoatomFiveOrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 29,6),
  (.stable 0 30,6),(.upper 1,2),(.upper 2,1),(.upper 4,2),
  (.upper 18,1),(.upper 24,1),(.join 1 4,2),(.join 1 10,1),
  (.join 1 20,1),(.join 2 5,2),(.join 2 9,1),(.join 2 20,2),
  (.join 3 16,2),(.join 4 16,1),(.join 4 17,1),(.join 5 8,2),
  (.join 6 8,2),(.join 8 17,1),(.join 8 18,1),(.join 9 24,1),
  (.join 10 16,1),(.join 12 16,2),(.present 0,20),(.present 31,10)}

private theorem vaughanCoatomFiveOrdinaryLeaf0Valid :
    ∀ e∈vaughanCoatomFiveOrdinaryLeaf0Rows,validMaskRow (range 32) vaughanCoatomFiveMoves vaughanCoatomFiveOrdinaryLeaf0Yes vaughanCoatomFiveOrdinaryLeaf0No e.1=true := by decide
private theorem vaughanCoatomFiveOrdinaryLeaf0Offset : maskCertificateOffset vaughanCoatomFiveOrdinaryLeaf0Rows<(2:ℤ) := by decide
private theorem vaughanCoatomFiveOrdinaryLeaf0Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanCoatomFiveOrdinaryLeaf0Rows a=(2:ℤ)*vaughanCoatomFiveOrdinaryMaskScore a := by decide

private def vaughanCoatomFiveOrdinaryLeaf1Yes : Finset ℕ := {31}
private def vaughanCoatomFiveOrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanCoatomFiveOrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 15,3),(.stable 2 23,3),(.stable 4 29,2),(.lower 7,1),
  (.stable 8 27,1),(.stable 8 30,2),(.stable 10 27,1),(.lower 11,1),
  (.stable 12 29,1),(.lower 14,1),(.stable 16 27,1),(.stable 18 30,1),
  (.lower 25,1),(.lower 26,1),(.join 3 16,1),(.join 4 9,1),
  (.join 5 17,1),(.join 6 16,1),(.join 20 24,1),(.present 31,5),
  (.absent 0,5)}

private theorem vaughanCoatomFiveOrdinaryLeaf1Valid :
    ∀ e∈vaughanCoatomFiveOrdinaryLeaf1Rows,validMaskRow (range 32) vaughanCoatomFiveMoves vaughanCoatomFiveOrdinaryLeaf1Yes vaughanCoatomFiveOrdinaryLeaf1No e.1=true := by decide
private theorem vaughanCoatomFiveOrdinaryLeaf1Offset : maskCertificateOffset vaughanCoatomFiveOrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanCoatomFiveOrdinaryLeaf1Coeff :
    ∀ a∈range 32,maskCertificateCoeff vaughanCoatomFiveOrdinaryLeaf1Rows a=(1:ℤ)*vaughanCoatomFiveOrdinaryMaskScore a := by decide

theorem vaughanCoatomFiveOrdinary_mask_law (S : Finset ℕ) (sub : S⊆range 32)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanCoatomFiveMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanCoatomFiveOrdinaryMaskScore a := by
  have top : 31∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 31 vaughanCoatomFive_full_move
    rw [vaughanCoatomFive_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 32) S vaughanCoatomFiveMoves vaughanCoatomFiveOrdinaryLeaf0Yes vaughanCoatomFiveOrdinaryLeaf0No
      vaughanCoatomFiveOrdinaryMaskScore vaughanCoatomFiveOrdinaryLeaf0Rows 2 sub cl stable ?_ ?_
      vaughanCoatomFiveOrdinaryLeaf0Valid (by decide) vaughanCoatomFiveOrdinaryLeaf0Offset vaughanCoatomFiveOrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanCoatomFiveOrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanCoatomFiveOrdinaryLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 32) S vaughanCoatomFiveMoves vaughanCoatomFiveOrdinaryLeaf1Yes vaughanCoatomFiveOrdinaryLeaf1No
      vaughanCoatomFiveOrdinaryMaskScore vaughanCoatomFiveOrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
      vaughanCoatomFiveOrdinaryLeaf1Valid (by decide) vaughanCoatomFiveOrdinaryLeaf1Offset vaughanCoatomFiveOrdinaryLeaf1Coeff
    · intro a ha
      simp only [vaughanCoatomFiveOrdinaryLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanCoatomFiveOrdinaryLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanCoatomFiveOrdinary_mask_law
end UnionClosedBoundary
