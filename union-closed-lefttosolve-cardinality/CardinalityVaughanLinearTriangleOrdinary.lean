import CardinalityVaughanLinearTriangleMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLinearTriangleOrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLinearTriangleWeights (decodeSubset 6 a)

private def vaughanLinearTriangleOrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLinearTriangleOrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLinearTriangleOrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 26,1),(.stable 0 41,1),(.stable 0 52,1),(.stable 0 59,7),
  (.stable 0 61,7),(.stable 0 62,7),(.stable 1 26,3),(.stable 1 52,3),
  (.stable 2 41,3),(.stable 2 52,3),(.stable 3 52,5),(.upper 4,1),
  (.stable 4 26,3),(.stable 4 41,3),(.stable 5 26,4),(.stable 6 41,5),
  (.upper 7,2),(.stable 7 26,1),(.stable 8 52,2),(.stable 12 52,3),
  (.stable 16 41,2),(.stable 17 41,3),(.stable 32 26,2),(.stable 34 26,3),
  (.join 1 22,1),(.join 2 37,1),(.join 5 11,1),(.join 8 20,1),
  (.join 8 36,1),(.join 8 48,1),(.join 9 16,1),(.join 9 20,2),
  (.join 10 32,1),(.join 10 36,2),(.join 13 21,1),(.join 14 38,1),
  (.join 16 33,1),(.join 16 40,1),(.join 18 32,1),(.join 18 33,2),
  (.join 19 35,1),(.join 24 32,1),(.present 0,15),(.present 63,9)}

private theorem vaughanLinearTriangleOrdinaryLeaf0Valid :
    ∀ e∈vaughanLinearTriangleOrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLinearTriangleMoves vaughanLinearTriangleOrdinaryLeaf0Yes vaughanLinearTriangleOrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLinearTriangleOrdinaryLeaf0Offset : maskCertificateOffset vaughanLinearTriangleOrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLinearTriangleOrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLinearTriangleOrdinaryLeaf0Rows a=(1:ℤ)*vaughanLinearTriangleOrdinaryMaskScore a := by decide

private def vaughanLinearTriangleOrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLinearTriangleOrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLinearTriangleOrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 26,6),(.stable 1 41,2),(.stable 1 59,6),(.stable 2 26,2),
  (.stable 2 41,6),(.stable 2 59,5),(.stable 3 52,4),(.stable 4 26,9),
  (.stable 4 41,10),(.stable 4 52,2),(.stable 4 61,14),(.stable 4 62,14),
  (.stable 5 26,6),(.stable 5 52,4),(.stable 6 41,5),(.stable 6 52,5),
  (.stable 7 52,6),(.stable 8 52,4),(.stable 9 59,2),(.stable 10 59,1),
  (.stable 12 52,6),(.stable 16 41,9),(.stable 17 41,1),(.stable 21 26,1),
  (.stable 22 52,1),(.stable 32 26,8),(.stable 34 26,2),(.stable 37 52,2),
  (.stable 38 41,1),(.lower 56,3),(.join 2 45,1),(.join 3 30,3),
  (.join 3 45,3),(.join 4 11,2),(.join 4 19,1),(.join 4 24,2),
  (.join 4 35,2),(.join 4 40,1),(.join 8 17,2),(.join 8 34,1),
  (.join 8 36,1),(.join 8 48,2),(.join 9 20,4),(.join 10 34,1),
  (.join 10 36,4),(.join 13 20,2),(.join 14 36,1),(.join 14 38,1),
  (.join 16 40,1),(.join 17 33,2),(.join 17 34,1),(.join 18 32,2),
  (.join 18 33,4),(.join 19 34,1),(.join 21 22,1),(.present 4,43),
  (.present 63,18),(.absent 0,18)}

private theorem vaughanLinearTriangleOrdinaryLeaf1Valid :
    ∀ e∈vaughanLinearTriangleOrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLinearTriangleMoves vaughanLinearTriangleOrdinaryLeaf1Yes vaughanLinearTriangleOrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLinearTriangleOrdinaryLeaf1Offset : maskCertificateOffset vaughanLinearTriangleOrdinaryLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLinearTriangleOrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLinearTriangleOrdinaryLeaf1Rows a=(2:ℤ)*vaughanLinearTriangleOrdinaryMaskScore a := by decide

private def vaughanLinearTriangleOrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLinearTriangleOrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLinearTriangleOrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 26,6),(.stable 1 41,2),(.stable 1 52,2),(.stable 1 61,4),
  (.stable 2 41,2),(.stable 2 52,6),(.stable 2 59,6),(.stable 3 52,4),
  (.stable 3 59,6),(.stable 5 26,10),(.stable 6 26,6),(.stable 6 41,2),
  (.stable 7 41,4),(.stable 7 52,2),(.stable 8 52,8),(.stable 9 52,6),
  (.stable 10 52,5),(.stable 12 41,6),(.stable 14 41,2),(.stable 16 41,6),
  (.stable 17 41,4),(.stable 18 26,2),(.stable 18 62,4),(.stable 19 52,2),
  (.stable 20 41,4),(.stable 20 52,2),(.stable 24 59,1),(.lower 28,2),
  (.lower 29,6),(.stable 32 26,10),(.stable 33 52,4),(.stable 34 41,4),
  (.stable 35 52,2),(.stable 36 26,5),(.stable 38 41,2),(.stable 40 52,2),
  (.lower 42,2),(.lower 44,2),(.lower 46,5),(.stable 48 59,1),
  (.lower 51,6),(.lower 56,5),(.join 6 37,2),(.join 8 17,2),
  (.join 10 36,1),(.join 11 13,2),(.join 16 33,2),(.join 16 34,2),
  (.join 21 22,2),(.join 24 48,1),(.present 63,18),(.absent 0,18),
  (.absent 4,14)}

private theorem vaughanLinearTriangleOrdinaryLeaf2Valid :
    ∀ e∈vaughanLinearTriangleOrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLinearTriangleMoves vaughanLinearTriangleOrdinaryLeaf2Yes vaughanLinearTriangleOrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLinearTriangleOrdinaryLeaf2Offset : maskCertificateOffset vaughanLinearTriangleOrdinaryLeaf2Rows<(2:ℤ) := by decide
private theorem vaughanLinearTriangleOrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLinearTriangleOrdinaryLeaf2Rows a=(2:ℤ)*vaughanLinearTriangleOrdinaryMaskScore a := by decide

theorem vaughanLinearTriangleOrdinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLinearTriangleMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanLinearTriangleOrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLinearTriangle_full_move
    rw [vaughanLinearTriangle_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLinearTriangleMoves vaughanLinearTriangleOrdinaryLeaf0Yes vaughanLinearTriangleOrdinaryLeaf0No
      vaughanLinearTriangleOrdinaryMaskScore vaughanLinearTriangleOrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLinearTriangleOrdinaryLeaf0Valid (by decide) vaughanLinearTriangleOrdinaryLeaf0Offset vaughanLinearTriangleOrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLinearTriangleOrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLinearTriangleOrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLinearTriangleMoves vaughanLinearTriangleOrdinaryLeaf1Yes vaughanLinearTriangleOrdinaryLeaf1No
        vaughanLinearTriangleOrdinaryMaskScore vaughanLinearTriangleOrdinaryLeaf1Rows 2 sub cl stable ?_ ?_
        vaughanLinearTriangleOrdinaryLeaf1Valid (by decide) vaughanLinearTriangleOrdinaryLeaf1Offset vaughanLinearTriangleOrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLinearTriangleOrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLinearTriangleOrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLinearTriangleMoves vaughanLinearTriangleOrdinaryLeaf2Yes vaughanLinearTriangleOrdinaryLeaf2No
        vaughanLinearTriangleOrdinaryMaskScore vaughanLinearTriangleOrdinaryLeaf2Rows 2 sub cl stable ?_ ?_
        vaughanLinearTriangleOrdinaryLeaf2Valid (by decide) vaughanLinearTriangleOrdinaryLeaf2Offset vaughanLinearTriangleOrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLinearTriangleOrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLinearTriangleOrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLinearTriangleOrdinary_mask_law
end UnionClosedBoundary
