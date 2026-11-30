import CardinalityVaughanSunflowerMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanSunflowerWeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanSunflowerWeights (decodeSubset 7 a)

private def vaughanSunflowerWeightedLeaf0Yes : Finset ℕ := {127,3}
private def vaughanSunflowerWeightedLeaf0No : Finset ℕ := ∅
private def vaughanSunflowerWeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 124,16),(.stable 1 76,6),(.stable 1 112,10),(.stable 1 124,2),
  (.stable 2 112,23),(.stable 3 79,36),(.stable 3 115,36),(.stable 4 115,26),
  (.stable 5 76,4),(.stable 5 115,5),(.stable 6 76,2),(.stable 6 112,26),
  (.stable 7 67,2),(.stable 7 112,20),(.stable 8 67,10),(.stable 8 115,16),
  (.stable 9 112,18),(.stable 10 112,28),(.stable 11 112,22),(.stable 13 112,22),
  (.stable 14 112,22),(.stable 16 67,2),(.stable 16 76,10),(.stable 16 79,14),
  (.stable 17 76,14),(.stable 17 124,14),(.stable 18 76,28),(.stable 19 76,21),
  (.stable 20 67,28),(.stable 21 112,22),(.stable 22 76,5),(.stable 22 115,7),
  (.stable 23 67,8),(.stable 24 67,25),(.stable 24 79,3),(.stable 25 76,22),
  (.stable 26 79,10),(.stable 26 124,2),(.stable 27 67,3),(.stable 27 112,5),
  (.stable 28 67,22),(.stable 30 76,3),(.stable 32 79,26),(.stable 33 76,28),
  (.stable 34 76,28),(.stable 35 67,10),(.stable 35 76,12),(.stable 36 67,21),
  (.stable 36 79,5),(.stable 37 79,18),(.stable 38 67,3),(.stable 38 76,3),
  (.stable 38 112,10),(.stable 39 67,8),(.stable 40 67,18),(.stable 40 112,10),
  (.stable 41 67,18),(.stable 41 112,2),(.stable 42 76,5),(.stable 42 112,7),
  (.stable 43 76,1),(.stable 43 112,7),(.stable 46 67,8),(.stable 48 76,7),
  (.stable 49 76,14),(.stable 50 76,8),(.stable 52 112,16),(.stable 53 112,8),
  (.stable 56 67,2),(.stable 57 112,8),(.stable 58 112,1),(.stable 65 124,18),
  (.stable 66 124,18),(.upper 67,8),(.stable 68 115,6),(.stable 69 112,6),
  (.stable 70 67,8),(.stable 72 115,18),(.stable 73 112,8),(.stable 74 76,8),
  (.stable 76 112,8),(.stable 82 67,8),(.stable 88 67,8),(.stable 96 76,10),
  (.stable 97 76,8),(.stable 98 124,4),(.stable 100 67,4),(.stable 112 76,5),
  (.stable 114 76,16),(.stable 116 67,6),(.join 1 104,8),(.join 2 112,3),
  (.join 3 29,8),(.join 3 30,5),(.join 3 44,14),(.join 3 52,6),
  (.join 3 54,8),(.join 3 56,14),(.join 3 60,21),(.join 5 56,6),
  (.join 5 58,7),(.join 5 84,2),(.join 5 96,4),(.join 9 80,10),
  (.join 12 19,1),(.join 12 48,13),(.join 12 50,14),(.join 15 49,8),
  (.join 22 64,4),(.join 22 84,6),(.join 26 64,2),(.join 26 80,8),
  (.join 36 69,2),(.join 37 100,4),(.join 38 64,2),(.join 38 96,4),
  (.join 41 64,2),(.join 42 64,10),(.join 44 51,8),(.join 45 48,8),
  (.join 68 81,8),(.join 68 98,4),(.present 3,120),(.present 127,112)}

private theorem vaughanSunflowerWeightedLeaf0Valid :
    ∀ e∈vaughanSunflowerWeightedLeaf0Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerWeightedLeaf0Yes vaughanSunflowerWeightedLeaf0No e.1=true := by decide
private theorem vaughanSunflowerWeightedLeaf0Offset : maskCertificateOffset vaughanSunflowerWeightedLeaf0Rows<(2:ℤ) := by decide
private theorem vaughanSunflowerWeightedLeaf0Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerWeightedLeaf0Rows a=(2:ℤ)*vaughanSunflowerWeightedMaskScore a := by decide

private def vaughanSunflowerWeightedLeaf1Yes : Finset ℕ := {127,5}
private def vaughanSunflowerWeightedLeaf1No : Finset ℕ := {3}
private def vaughanSunflowerWeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 112,1),(.stable 0 115,7),(.stable 4 124,11),(.stable 5 67,5),
  (.stable 5 76,5),(.stable 5 79,18),(.stable 5 112,18),(.stable 5 115,35),
  (.stable 5 124,35),(.stable 6 112,10),(.stable 8 67,5),(.stable 8 112,1),
  (.stable 8 115,1),(.stable 9 112,14),(.stable 10 112,9),(.stable 11 112,8),
  (.upper 13,2),(.stable 14 112,11),(.stable 16 79,13),(.stable 17 67,1),
  (.stable 17 76,13),(.stable 18 76,14),(.stable 19 76,2),(.stable 20 67,10),
  (.stable 20 112,4),(.stable 21 76,5),(.stable 21 79,6),(.stable 22 76,4),
  (.stable 22 112,5),(.stable 23 67,4),(.stable 24 67,3),(.stable 24 76,5),
  (.stable 24 79,6),(.stable 25 67,11),(.stable 26 112,5),(.stable 26 124,4),
  (.stable 27 67,4),(.stable 29 67,4),(.stable 30 112,1),(.stable 32 79,13),
  (.stable 33 76,7),(.stable 33 79,5),(.stable 33 112,2),(.stable 34 76,14),
  (.stable 36 67,4),(.stable 36 76,5),(.stable 36 79,1),(.stable 37 76,11),
  (.stable 38 67,6),(.stable 39 67,4),(.stable 40 124,5),(.stable 41 67,11),
  (.stable 42 76,4),(.stable 43 67,3),(.stable 44 67,9),(.stable 45 67,4),
  (.stable 48 76,2),(.stable 49 67,4),(.stable 50 76,11),(.stable 54 76,4),
  (.stable 56 67,11),(.stable 57 67,4),(.stable 58 67,2),(.stable 64 115,7),
  (.stable 66 112,2),(.stable 66 124,3),(.stable 70 76,1),(.stable 70 112,3),
  (.stable 72 115,9),(.stable 73 112,4),(.stable 74 112,4),(.stable 81 67,4),
  (.stable 82 124,1),(.stable 84 67,4),(.stable 96 67,5),(.stable 97 112,3),
  (.stable 100 79,3),(.stable 104 67,4),(.join 1 2,13),(.join 4 48,1),
  (.join 4 112,1),(.join 5 46,4),(.join 5 80,5),(.join 5 100,1),
  (.join 6 76,4),(.join 7 48,4),(.join 7 53,3),(.join 7 96,4),
  (.join 8 80,1),(.join 8 97,1),(.join 8 112,4),(.join 10 52,2),
  (.join 10 80,3),(.join 11 52,3),(.join 12 19,7),(.join 12 35,1),
  (.join 12 51,4),(.join 12 58,2),(.join 13 35,2),(.join 13 52,7),
  (.join 15 48,4),(.join 19 44,2),(.join 22 68,2),(.join 26 64,2),
  (.join 28 35,7),(.join 28 67,4),(.join 30 60,3),(.join 35 60,1),
  (.join 36 69,4),(.join 38 64,1),(.join 38 68,4),(.join 40 65,4),
  (.join 40 66,1),(.join 40 98,4),(.join 42 49,7),(.join 43 53,1),
  (.join 48 66,3),(.join 65 88,5),(.join 68 82,3),(.present 5,112),
  (.present 127,56),(.absent 3,27)}

private theorem vaughanSunflowerWeightedLeaf1Valid :
    ∀ e∈vaughanSunflowerWeightedLeaf1Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerWeightedLeaf1Yes vaughanSunflowerWeightedLeaf1No e.1=true := by decide
private theorem vaughanSunflowerWeightedLeaf1Offset : maskCertificateOffset vaughanSunflowerWeightedLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerWeightedLeaf1Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerWeightedLeaf1Rows a=(1:ℤ)*vaughanSunflowerWeightedMaskScore a := by decide

private def vaughanSunflowerWeightedLeaf2Yes : Finset ℕ := {127,6}
private def vaughanSunflowerWeightedLeaf2No : Finset ℕ := {3,5}
private def vaughanSunflowerWeightedLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 115,8),(.stable 4 124,9),(.stable 6 67,5),(.stable 6 76,5),
  (.stable 6 79,18),(.stable 6 112,18),(.stable 6 115,35),(.stable 6 124,35),
  (.stable 8 112,5),(.stable 8 115,8),(.stable 9 76,5),(.stable 9 112,3),
  (.stable 10 67,5),(.stable 10 112,9),(.stable 11 112,6),(.stable 12 112,2),
  (.stable 13 112,11),(.stable 16 76,5),(.stable 16 79,8),(.stable 17 76,14),
  (.stable 18 76,13),(.stable 19 76,2),(.stable 20 67,7),(.stable 20 124,1),
  (.stable 21 112,10),(.stable 22 79,11),(.stable 23 67,4),(.stable 24 67,10),
  (.stable 25 124,8),(.stable 26 67,8),(.stable 26 112,3),(.stable 28 67,10),
  (.stable 29 76,4),(.stable 30 76,5),(.stable 33 76,14),(.stable 34 76,14),
  (.stable 35 67,5),(.stable 35 76,2),(.stable 36 79,14),(.stable 37 76,2),
  (.stable 38 67,18),(.stable 38 76,4),(.stable 40 67,1),(.stable 40 79,7),
  (.stable 41 112,10),(.stable 42 67,11),(.stable 43 67,4),(.stable 44 67,4),
  (.stable 45 112,4),(.stable 46 67,4),(.stable 48 67,4),(.stable 49 76,2),
  (.stable 50 112,8),(.stable 52 112,5),(.stable 53 76,4),(.stable 56 67,6),
  (.stable 57 112,1),(.stable 58 67,4),(.stable 64 115,4),(.stable 65 112,3),
  (.stable 65 124,6),(.stable 67 112,2),(.stable 68 124,2),(.stable 69 112,4),
  (.stable 72 115,9),(.stable 73 112,4),(.stable 74 112,2),(.stable 76 112,4),
  (.stable 80 67,5),(.stable 82 79,4),(.stable 84 67,7),(.stable 96 76,5),
  (.stable 97 76,2),(.stable 97 112,2),(.stable 100 79,4),(.stable 104 115,2),
  (.join 1 2,13),(.join 4 81,4),(.join 6 28,1),(.join 6 32,11),
  (.join 6 50,3),(.join 6 51,4),(.join 6 57,3),(.join 6 80,2),
  (.join 6 98,4),(.join 7 44,7),(.join 7 54,3),(.join 7 56,1),
  (.join 9 80,2),(.join 9 96,4),(.join 11 48,1),(.join 11 54,4),
  (.join 12 19,5),(.join 12 49,7),(.join 14 19,2),(.join 14 48,5),
  (.join 14 49,2),(.join 14 52,2),(.join 15 52,4),(.join 18 74,1),
  (.join 19 40,2),(.join 20 68,3),(.join 20 70,3),(.join 21 64,1),
  (.join 24 39,4),(.join 25 64,3),(.join 27 48,4),(.join 32 70,1),
  (.join 32 74,1),(.join 35 60,4),(.join 37 64,1),(.join 37 68,4),
  (.join 37 112,4),(.join 40 66,4),(.join 41 64,1),(.join 56 66,1),
  (.join 56 114,3),(.join 66 88,4),(.join 67 104,2),(.present 6,130),
  (.present 127,56),(.absent 3,27),(.absent 5,14)}

private theorem vaughanSunflowerWeightedLeaf2Valid :
    ∀ e∈vaughanSunflowerWeightedLeaf2Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerWeightedLeaf2Yes vaughanSunflowerWeightedLeaf2No e.1=true := by decide
private theorem vaughanSunflowerWeightedLeaf2Offset : maskCertificateOffset vaughanSunflowerWeightedLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerWeightedLeaf2Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerWeightedLeaf2Rows a=(1:ℤ)*vaughanSunflowerWeightedMaskScore a := by decide

private def vaughanSunflowerWeightedLeaf3Yes : Finset ℕ := {127,4}
private def vaughanSunflowerWeightedLeaf3No : Finset ℕ := {3,5,6}
private def vaughanSunflowerWeightedLeaf3Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 115,32),(.stable 4 67,63),(.stable 4 79,72),(.stable 4 112,57),
  (.stable 4 115,140),(.stable 4 124,72),(.stable 8 67,52),(.stable 9 76,20),
  (.stable 9 112,28),(.stable 9 124,8),(.stable 10 76,4),(.stable 10 112,37),
  (.stable 10 124,15),(.stable 13 112,38),(.stable 14 112,44),(.stable 16 67,20),
  (.stable 16 79,32),(.stable 17 76,56),(.stable 18 76,52),(.stable 19 76,25),
  (.stable 20 79,56),(.stable 21 67,2),(.stable 21 112,38),(.stable 22 67,11),
  (.stable 22 112,33),(.stable 23 67,16),(.stable 24 67,56),(.stable 25 67,16),
  (.stable 25 112,28),(.stable 26 76,4),(.stable 26 112,35),(.stable 28 67,25),
  (.stable 28 76,4),(.stable 29 76,16),(.stable 30 76,16),(.stable 32 76,20),
  (.stable 32 79,32),(.stable 33 76,56),(.stable 34 76,12),(.stable 34 124,40),
  (.stable 35 67,20),(.stable 35 76,13),(.stable 36 67,56),(.stable 37 76,16),
  (.stable 37 124,24),(.stable 38 76,44),(.stable 40 67,36),(.stable 40 112,20),
  (.stable 41 67,7),(.stable 41 124,17),(.stable 42 67,29),(.stable 44 67,44),
  (.stable 45 67,15),(.stable 45 112,1),(.stable 46 76,16),(.stable 48 67,8),
  (.stable 49 112,20),(.stable 50 76,9),(.stable 53 112,16),(.stable 54 76,16),
  (.stable 56 67,42),(.lower 59,2),(.lower 63,7),(.stable 65 124,36),
  (.stable 66 112,36),(.stable 67 112,16),(.stable 69 124,16),(.stable 70 112,16),
  (.stable 72 115,36),(.stable 73 112,16),(.stable 74 76,16),(.stable 75 112,32),
  (.upper 76,16),(.stable 84 76,16),(.stable 88 79,2),(.stable 88 115,14),
  (.lower 89,20),(.lower 90,15),(.stable 96 79,36),(.stable 100 67,16),
  (.stable 104 115,16),(.lower 106,5),(.stable 112 67,16),(.stable 114 76,16),
  (.join 1 4,52),(.join 2 4,52),(.join 4 27,16),(.join 4 43,16),
  (.join 4 51,2),(.join 4 57,16),(.join 4 58,16),(.join 4 81,16),
  (.join 4 82,16),(.join 4 98,16),(.join 7 52,26),(.join 7 56,2),
  (.join 7 60,16),(.join 11 48,26),(.join 11 52,18),(.join 12 19,12),
  (.join 12 39,12),(.join 12 49,6),(.join 12 50,12),(.join 12 51,14),
  (.join 13 48,6),(.join 15 48,16),(.join 18 68,4),(.join 19 71,7),
  (.join 21 68,4),(.join 26 64,5),(.join 28 35,11),(.join 28 39,4),
  (.join 34 68,4),(.join 37 68,4),(.join 41 64,20),(.join 42 64,15),
  (.join 49 68,4),(.join 49 116,14),(.join 50 116,23),(.join 68 97,16),
  (.join 71 80,36),(.present 4,570),(.present 127,224),(.absent 3,56),
  (.absent 5,108),(.absent 6,108)}

private theorem vaughanSunflowerWeightedLeaf3Valid :
    ∀ e∈vaughanSunflowerWeightedLeaf3Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerWeightedLeaf3Yes vaughanSunflowerWeightedLeaf3No e.1=true := by decide
private theorem vaughanSunflowerWeightedLeaf3Offset : maskCertificateOffset vaughanSunflowerWeightedLeaf3Rows<(4:ℤ) := by decide
private theorem vaughanSunflowerWeightedLeaf3Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerWeightedLeaf3Rows a=(4:ℤ)*vaughanSunflowerWeightedMaskScore a := by decide

private def vaughanSunflowerWeightedLeaf4Yes : Finset ℕ := {127}
private def vaughanSunflowerWeightedLeaf4No : Finset ℕ := {3,5,6,4}
private def vaughanSunflowerWeightedLeaf4Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 124,16),(.stable 1 76,10),(.stable 2 76,2),(.stable 2 124,24),
  (.stable 7 67,12),(.stable 8 67,10),(.stable 8 112,10),(.stable 9 112,28),
  (.stable 10 76,8),(.stable 10 112,3),(.stable 10 115,17),(.stable 12 67,10),
  (.stable 13 112,22),(.stable 14 112,22),(.stable 16 79,26),(.stable 17 76,10),
  (.stable 17 124,18),(.stable 18 76,28),(.stable 19 67,2),(.stable 19 76,16),
  (.stable 19 112,4),(.stable 20 67,23),(.stable 20 115,5),(.stable 21 76,7),
  (.stable 21 112,15),(.stable 22 67,5),(.stable 22 76,7),(.stable 22 112,10),
  (.stable 23 112,8),(.stable 24 79,28),(.stable 25 67,19),(.stable 25 76,3),
  (.stable 26 67,17),(.stable 26 112,5),(.stable 27 112,8),(.stable 29 76,8),
  (.stable 30 112,8),(.lower 31,2),(.stable 32 79,26),(.stable 33 67,2),
  (.stable 33 76,26),(.stable 34 76,20),(.stable 34 115,8),(.stable 35 76,8),
  (.stable 36 67,28),(.stable 37 112,13),(.stable 37 115,9),(.stable 38 112,22),
  (.stable 39 67,8),(.stable 40 67,22),(.stable 40 124,6),(.stable 41 67,14),
  (.stable 41 76,2),(.stable 42 79,2),(.stable 42 112,20),(.stable 43 76,8),
  (.stable 44 67,22),(.stable 45 76,8),(.stable 46 76,8),(.stable 49 76,22),
  (.stable 50 76,8),(.stable 52 67,22),(.stable 53 112,8),(.stable 54 112,4),
  (.stable 56 67,22),(.stable 57 67,8),(.stable 58 67,8),(.lower 61,14),
  (.lower 63,32),(.stable 64 124,14),(.stable 65 112,10),(.stable 65 124,8),
  (.stable 66 112,10),(.stable 66 124,8),(.stable 67 112,8),(.stable 68 67,8),
  (.stable 68 112,10),(.stable 69 115,8),(.stable 70 115,8),(.stable 71 112,10),
  (.stable 72 79,18),(.stable 73 112,8),(.stable 74 112,8),(.stable 76 67,8),
  (.stable 80 67,8),(.stable 80 76,10),(.stable 81 76,8),(.stable 82 76,1),
  (.stable 84 67,8),(.lower 85,10),(.lower 86,10),(.stable 88 115,7),
  (.lower 89,10),(.lower 90,3),(.stable 96 67,8),(.stable 96 76,10),
  (.stable 97 115,8),(.stable 98 76,8),(.lower 101,2),(.lower 102,10),
  (.stable 104 79,4),(.lower 106,10),(.stable 112 67,8),(.join 1 54,4),
  (.join 1 100,8),(.join 1 104,4),(.join 7 48,10),(.join 8 82,6),
  (.join 11 28,8),(.join 11 48,14),(.join 12 35,14),(.join 12 50,4),
  (.join 15 28,4),(.join 15 48,4),(.join 28 50,10),(.join 41 64,6),
  (.join 51 60,8),(.join 82 88,1),(.present 127,112),(.absent 3,28),
  (.absent 4,26),(.absent 5,28),(.absent 6,28)}

private theorem vaughanSunflowerWeightedLeaf4Valid :
    ∀ e∈vaughanSunflowerWeightedLeaf4Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerWeightedLeaf4Yes vaughanSunflowerWeightedLeaf4No e.1=true := by decide
private theorem vaughanSunflowerWeightedLeaf4Offset : maskCertificateOffset vaughanSunflowerWeightedLeaf4Rows<(2:ℤ) := by decide
private theorem vaughanSunflowerWeightedLeaf4Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerWeightedLeaf4Rows a=(2:ℤ)*vaughanSunflowerWeightedMaskScore a := by decide

theorem vaughanSunflowerWeighted_mask_law (S : Finset ℕ) (sub : S⊆range 128)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanSunflowerMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanSunflowerWeightedMaskScore a := by
  have top : 127∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 127 vaughanSunflower_full_move
    rw [vaughanSunflower_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 3∈S
  · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerWeightedLeaf0Yes vaughanSunflowerWeightedLeaf0No
      vaughanSunflowerWeightedMaskScore vaughanSunflowerWeightedLeaf0Rows 2 sub cl stable ?_ ?_
      vaughanSunflowerWeightedLeaf0Valid (by decide) vaughanSunflowerWeightedLeaf0Offset vaughanSunflowerWeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanSunflowerWeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanSunflowerWeightedLeaf0No,notMem_empty] at ha
  · by_cases h1 : 5∈S
    · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerWeightedLeaf1Yes vaughanSunflowerWeightedLeaf1No
        vaughanSunflowerWeightedMaskScore vaughanSunflowerWeightedLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanSunflowerWeightedLeaf1Valid (by decide) vaughanSunflowerWeightedLeaf1Offset vaughanSunflowerWeightedLeaf1Coeff
      · intro a ha
        simp only [vaughanSunflowerWeightedLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanSunflowerWeightedLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · by_cases h2 : 6∈S
      · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerWeightedLeaf2Yes vaughanSunflowerWeightedLeaf2No
          vaughanSunflowerWeightedMaskScore vaughanSunflowerWeightedLeaf2Rows 1 sub cl stable ?_ ?_
          vaughanSunflowerWeightedLeaf2Valid (by decide) vaughanSunflowerWeightedLeaf2Offset vaughanSunflowerWeightedLeaf2Coeff
        · intro a ha
          simp only [vaughanSunflowerWeightedLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h2
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanSunflowerWeightedLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h0 aS
          · exact h1 aS
      · by_cases h3 : 4∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerWeightedLeaf3Yes vaughanSunflowerWeightedLeaf3No
            vaughanSunflowerWeightedMaskScore vaughanSunflowerWeightedLeaf3Rows 4 sub cl stable ?_ ?_
            vaughanSunflowerWeightedLeaf3Valid (by decide) vaughanSunflowerWeightedLeaf3Offset vaughanSunflowerWeightedLeaf3Coeff
          · intro a ha
            simp only [vaughanSunflowerWeightedLeaf3Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact top
            · exact h3
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerWeightedLeaf3No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h0 aS
            · exact h1 aS
            · exact h2 aS
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerWeightedLeaf4Yes vaughanSunflowerWeightedLeaf4No
            vaughanSunflowerWeightedMaskScore vaughanSunflowerWeightedLeaf4Rows 2 sub cl stable ?_ ?_
            vaughanSunflowerWeightedLeaf4Valid (by decide) vaughanSunflowerWeightedLeaf4Offset vaughanSunflowerWeightedLeaf4Coeff
          · intro a ha
            simp only [vaughanSunflowerWeightedLeaf4Yes,mem_singleton] at ha
            subst a
            exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerWeightedLeaf4No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact h0 aS
            · exact h1 aS
            · exact h2 aS
            · exact h3 aS

#print axioms vaughanSunflowerWeighted_mask_law
end UnionClosedBoundary
