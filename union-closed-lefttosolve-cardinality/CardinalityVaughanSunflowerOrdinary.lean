import CardinalityVaughanSunflowerMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanSunflowerOrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanSunflowerWeights (decodeSubset 7 a)

private def vaughanSunflowerOrdinaryLeaf0Yes : Finset ℕ := {127,4,5,11,16}
private def vaughanSunflowerOrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanSunflowerOrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 67,8),(.upper 1,2),(.stable 1 112,2),(.stable 2 76,2),
  (.stable 2 112,4),(.upper 3,2),(.stable 4 67,6),(.stable 4 79,4),
  (.stable 4 112,2),(.stable 4 115,6),(.stable 4 124,4),(.stable 5 76,6),
  (.stable 5 112,4),(.stable 5 124,6),(.stable 6 112,4),(.upper 8,2),
  (.stable 8 112,2),(.stable 9 112,4),(.stable 10 112,2),(.stable 11 67,6),
  (.stable 11 115,6),(.upper 12,2),(.stable 16 67,2),(.stable 16 76,6),
  (.stable 16 79,6),(.stable 16 115,4),(.upper 17,2),(.stable 18 124,2),
  (.upper 19,2),(.upper 20,2),(.upper 21,2),(.stable 22 124,2),
  (.upper 24,4),(.stable 26 112,2),(.stable 32 76,2),(.stable 32 79,4),
  (.stable 33 76,4),(.stable 34 76,2),(.stable 36 67,2),(.stable 37 67,2),
  (.stable 40 67,2),(.stable 41 67,2),(.stable 42 76,2),(.upper 67,4),
  (.join 1 96,2),(.join 3 52,2),(.join 4 97,2),(.join 5 11,4),
  (.join 7 56,2),(.join 8 80,2),(.join 10 92,2),(.join 11 36,2),
  (.join 11 48,2),(.join 12 50,2),(.join 13 48,2),(.join 14 92,2),
  (.join 15 16,2),(.join 15 49,2),(.join 16 71,4),(.join 16 75,4),
  (.join 16 77,4),(.join 17 68,2),(.join 18 88,2),(.join 20 66,2),
  (.join 25 64,2),(.join 28 114,2),(.join 34 72,2),(.join 35 67,2),
  (.join 38 64,2),(.join 40 65,2),(.join 44 67,2),(.present 4,18),
  (.present 5,16),(.present 11,18),(.present 16,26),(.present 127,8)}

private theorem vaughanSunflowerOrdinaryLeaf0Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf0Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf0Yes vaughanSunflowerOrdinaryLeaf0No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf0Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf0Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf0Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf1Yes : Finset ℕ := {127,4,5,11}
private def vaughanSunflowerOrdinaryLeaf1No : Finset ℕ := {16}
private def vaughanSunflowerOrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 115,4),(.upper 1,2),(.stable 1 112,2),
  (.stable 2 76,2),(.stable 2 124,4),(.upper 3,2),(.stable 4 67,2),
  (.stable 4 79,4),(.stable 4 112,2),(.stable 4 115,6),(.stable 4 124,4),
  (.stable 5 76,2),(.stable 5 112,4),(.stable 5 124,6),(.stable 6 112,4),
  (.upper 8,2),(.stable 8 112,2),(.stable 9 112,4),(.stable 10 112,4),
  (.stable 11 67,2),(.stable 11 115,6),(.upper 12,2),(.stable 14 112,2),
  (.stable 18 67,2),(.stable 18 76,2),(.stable 19 76,2),(.stable 20 67,4),
  (.stable 21 76,2),(.stable 22 76,2),(.stable 24 67,2),(.stable 24 79,2),
  (.stable 25 76,2),(.stable 26 67,2),(.stable 28 67,2),(.stable 32 76,2),
  (.stable 32 79,2),(.stable 33 76,2),(.stable 33 79,2),(.stable 34 76,2),
  (.stable 35 67,2),(.stable 36 67,4),(.stable 37 76,2),(.stable 40 67,4),
  (.stable 42 76,2),(.stable 44 67,2),(.upper 65,2),(.stable 66 112,2),
  (.lower 86,2),(.lower 90,2),(.lower 92,2),(.join 1 8,2),
  (.join 3 52,2),(.join 4 59,2),(.join 5 11,4),(.join 5 96,2),
  (.join 7 56,2),(.join 9 80,2),(.join 11 48,4),(.join 12 50,2),
  (.join 13 49,2),(.join 15 17,2),(.join 15 32,2),(.join 17 68,2),
  (.join 34 72,2),(.join 38 64,2),(.join 41 64,2),(.present 4,14),
  (.present 5,14),(.present 11,14),(.present 127,8),(.absent 16,6)}

private theorem vaughanSunflowerOrdinaryLeaf1Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf1Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf1Yes vaughanSunflowerOrdinaryLeaf1No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf1Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf1Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf1Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf2Yes : Finset ℕ := {127,4,5,60}
private def vaughanSunflowerOrdinaryLeaf2No : Finset ℕ := {11}
private def vaughanSunflowerOrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 115,4),(.stable 2 76,2),(.stable 4 67,6),
  (.stable 4 79,4),(.stable 4 112,6),(.stable 4 115,6),(.stable 4 124,4),
  (.stable 5 76,6),(.stable 5 112,4),(.stable 5 124,6),(.stable 6 124,4),
  (.stable 8 67,2),(.stable 8 112,2),(.stable 8 115,2),(.stable 9 112,4),
  (.stable 17 67,2),(.stable 17 79,2),(.stable 18 76,2),(.stable 20 76,2),
  (.stable 20 79,2),(.stable 21 76,2),(.stable 22 76,2),(.stable 24 67,4),
  (.stable 26 112,2),(.stable 28 67,2),(.stable 32 76,2),(.stable 33 67,2),
  (.stable 33 76,2),(.stable 34 76,4),(.stable 36 67,4),(.stable 37 79,2),
  (.stable 40 67,4),(.stable 42 112,2),(.stable 44 67,4),(.stable 49 112,2),
  (.stable 50 112,2),(.upper 52,2),(.stable 57 67,2),(.lower 59,2),
  (.stable 66 124,2),(.stable 72 115,2),(.lower 90,2),(.lower 106,2),
  (.join 1 10,4),(.join 1 56,2),(.join 2 116,4),(.join 3 60,4),
  (.join 5 60,2),(.join 5 80,2),(.join 5 96,2),(.join 7 48,2),
  (.join 12 32,2),(.join 12 35,2),(.join 13 19,2),(.join 14 48,2),
  (.join 16 71,4),(.join 16 77,2),(.join 18 68,2),(.join 25 65,2),
  (.join 32 77,2),(.join 38 64,2),(.join 41 64,2),(.present 4,20),
  (.present 5,18),(.present 60,6),(.present 127,8),(.absent 11,6)}

private theorem vaughanSunflowerOrdinaryLeaf2Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf2Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf2Yes vaughanSunflowerOrdinaryLeaf2No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf2Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf2Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf2Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf3Yes : Finset ℕ := {127,4,5,14}
private def vaughanSunflowerOrdinaryLeaf3No : Finset ℕ := {11,60}
private def vaughanSunflowerOrdinaryLeaf3Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 115,4),(.upper 1,3),(.stable 1 112,2),
  (.stable 2 112,2),(.stable 4 67,6),(.stable 4 79,4),(.stable 4 112,6),
  (.stable 4 115,6),(.stable 4 124,4),(.stable 5 76,6),(.stable 5 112,4),
  (.stable 5 124,6),(.stable 8 112,3),(.stable 9 67,1),(.stable 9 112,3),
  (.stable 10 112,4),(.upper 12,2),(.upper 13,2),(.stable 14 76,6),
  (.stable 14 124,6),(.stable 17 76,2),(.stable 18 79,4),(.stable 19 67,2),
  (.stable 20 79,2),(.stable 22 76,2),(.stable 24 67,1),(.stable 24 115,3),
  (.stable 26 67,2),(.stable 32 79,2),(.stable 33 76,2),(.stable 34 79,4),
  (.stable 35 67,2),(.stable 36 67,2),(.stable 37 67,2),(.stable 38 76,2),
  (.stable 40 67,2),(.stable 41 115,2),(.stable 42 67,2),(.stable 44 76,2),
  (.lower 59,2),(.lower 61,2),(.stable 72 115,1),(.stable 80 76,2),
  (.lower 90,2),(.lower 91,1),(.lower 105,2),(.join 1 120,1),
  (.join 2 116,4),(.join 3 8,3),(.join 3 72,1),(.join 4 56,2),
  (.join 5 14,4),(.join 6 64,2),(.join 6 96,2),(.join 7 49,2),
  (.join 12 52,2),(.join 14 21,2),(.join 14 33,2),(.join 14 50,2),
  (.join 15 48,4),(.join 16 70,2),(.join 16 71,4),(.join 17 68,2),
  (.join 20 77,2),(.join 25 64,2),(.join 28 78,2),(.join 32 77,2),
  (.join 32 78,2),(.join 36 65,2),(.join 40 66,2),(.present 4,22),
  (.present 5,16),(.present 14,20),(.present 127,8),(.absent 11,5),
  (.absent 60,4)}

private theorem vaughanSunflowerOrdinaryLeaf3Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf3Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf3Yes vaughanSunflowerOrdinaryLeaf3No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf3Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf3Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf3Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf3Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf4Yes : Finset ℕ := {127,4,5}
private def vaughanSunflowerOrdinaryLeaf4No : Finset ℕ := {11,60,14}
private def vaughanSunflowerOrdinaryLeaf4Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 115,4),(.upper 1,4),(.stable 1 112,2),
  (.stable 2 76,2),(.stable 2 124,4),(.stable 4 67,4),(.stable 4 79,4),
  (.stable 4 112,2),(.stable 4 115,6),(.stable 4 124,4),(.stable 5 76,4),
  (.stable 5 112,4),(.stable 5 124,6),(.stable 6 112,4),(.stable 8 67,2),
  (.stable 8 112,2),(.stable 8 115,2),(.stable 9 112,4),(.stable 16 79,6),
  (.stable 17 76,2),(.stable 18 76,2),(.stable 19 67,2),(.stable 20 76,2),
  (.stable 21 67,2),(.stable 22 76,2),(.stable 24 67,4),(.stable 26 112,2),
  (.stable 32 76,2),(.stable 32 79,2),(.stable 33 67,2),(.stable 33 76,2),
  (.stable 34 76,4),(.stable 35 76,2),(.stable 36 67,4),(.stable 37 76,2),
  (.stable 40 67,2),(.stable 40 115,2),(.stable 41 67,2),(.stable 42 112,2),
  (.stable 50 76,2),(.lower 59,2),(.lower 62,2),(.lower 63,4),
  (.stable 66 112,2),(.stable 72 115,2),(.lower 90,2),(.stable 96 79,2),
  (.lower 105,2),(.lower 106,2),(.join 3 28,2),(.join 3 44,2),
  (.join 4 10,4),(.join 4 56,2),(.join 4 82,2),(.join 5 80,2),
  (.join 5 100,2),(.join 7 49,2),(.join 12 48,2),(.join 12 52,2),
  (.join 13 48,2),(.join 17 71,2),(.join 18 64,2),(.join 20 77,2),
  (.join 25 65,2),(.join 32 68,2),(.join 38 64,2),(.present 4,22),
  (.present 5,14),(.present 127,8),(.absent 11,2),(.absent 14,6),
  (.absent 60,6)}

private theorem vaughanSunflowerOrdinaryLeaf4Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf4Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf4Yes vaughanSunflowerOrdinaryLeaf4No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf4Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf4Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf4Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf4Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf5Yes : Finset ℕ := {127,4,12,8}
private def vaughanSunflowerOrdinaryLeaf5No : Finset ℕ := {5}
private def vaughanSunflowerOrdinaryLeaf5Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 115,4),(.stable 2 112,2),(.stable 2 124,4),
  (.stable 4 67,6),(.stable 4 79,4),(.stable 4 112,2),(.stable 4 115,6),
  (.stable 4 124,4),(.stable 6 112,4),(.stable 8 67,2),(.stable 8 112,2),
  (.stable 8 115,6),(.stable 9 112,4),(.stable 10 112,4),(.stable 13 76,2),
  (.stable 14 112,2),(.stable 16 67,2),(.stable 17 76,4),(.stable 18 76,2),
  (.stable 20 79,4),(.stable 21 112,2),(.stable 22 76,2),(.stable 24 67,4),
  (.stable 25 124,2),(.stable 28 67,2),(.stable 32 67,2),(.stable 32 76,2),
  (.stable 32 79,2),(.stable 33 76,2),(.stable 33 124,2),(.stable 34 76,2),
  (.stable 36 67,4),(.stable 37 76,2),(.stable 38 76,2),(.stable 40 67,4),
  (.stable 41 112,2),(.stable 44 67,2),(.stable 65 112,2),(.stable 66 76,2),
  (.stable 80 76,2),(.lower 85,2),(.lower 89,2),(.stable 96 79,2),
  (.lower 101,2),(.lower 105,2),(.lower 117,2),(.stable 121 76,2),
  (.join 1 4,6),(.join 3 4,2),(.join 3 8,2),(.join 4 98,2),
  (.join 7 48,2),(.join 7 56,2),(.join 11 48,2),(.join 11 52,2),
  (.join 12 19,2),(.join 12 35,2),(.join 12 49,2),(.join 12 50,2),
  (.join 16 71,4),(.join 18 68,2),(.join 26 64,2),(.join 34 64,2),
  (.join 42 72,2),(.present 4,26),(.present 8,6),(.present 12,4),
  (.present 127,8),(.absent 5,10)}

private theorem vaughanSunflowerOrdinaryLeaf5Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf5Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf5Yes vaughanSunflowerOrdinaryLeaf5No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf5Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf5Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf5Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf5Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf6Yes : Finset ℕ := {127,4,12}
private def vaughanSunflowerOrdinaryLeaf6No : Finset ℕ := {5,8}
private def vaughanSunflowerOrdinaryLeaf6Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 115,4),(.stable 2 112,2),(.stable 4 67,6),
  (.stable 4 79,4),(.stable 4 112,12),(.stable 4 115,6),(.stable 4 124,4),
  (.stable 6 124,4),(.stable 9 112,4),(.stable 10 112,4),(.stable 11 67,2),
  (.stable 13 76,2),(.stable 14 112,2),(.stable 16 67,2),(.stable 18 76,4),
  (.stable 20 79,4),(.stable 21 76,2),(.stable 24 67,2),(.stable 24 112,2),
  (.stable 25 67,2),(.stable 26 115,2),(.stable 28 67,2),(.stable 32 67,2),
  (.stable 32 79,4),(.stable 33 76,2),(.stable 34 76,4),(.stable 36 67,4),
  (.stable 37 76,2),(.stable 40 67,4),(.stable 41 124,2),(.stable 44 67,2),
  (.stable 56 67,2),(.lower 59,2),(.stable 65 112,2),(.stable 66 76,2),
  (.stable 72 115,2),(.stable 80 76,2),(.lower 85,2),(.lower 89,2),
  (.lower 90,2),(.lower 93,2),(.stable 96 76,2),(.lower 101,2),
  (.lower 105,2),(.stable 117 76,2),(.lower 125,2),(.join 1 4,6),
  (.join 2 116,4),(.join 3 52,2),(.join 3 60,2),(.join 7 60,2),
  (.join 12 19,2),(.join 12 35,2),(.join 12 48,4),(.join 12 49,2),
  (.join 12 50,2),(.join 16 71,4),(.join 17 116,4),(.join 22 64,2),
  (.join 33 116,2),(.join 38 68,2),(.join 42 64,2),(.present 4,32),
  (.present 12,8),(.present 127,8),(.absent 5,10),(.absent 8,6)}

private theorem vaughanSunflowerOrdinaryLeaf6Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf6Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf6Yes vaughanSunflowerOrdinaryLeaf6No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf6Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf6Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf6Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf6Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf7Yes : Finset ℕ := {127,4}
private def vaughanSunflowerOrdinaryLeaf7No : Finset ℕ := {5,12}
private def vaughanSunflowerOrdinaryLeaf7Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 115,4),(.stable 2 76,2),(.stable 4 67,6),
  (.stable 4 79,4),(.stable 4 112,8),(.stable 4 115,6),(.stable 4 124,4),
  (.stable 6 124,4),(.stable 9 112,4),(.stable 10 67,2),(.stable 10 112,2),
  (.stable 13 76,2),(.stable 16 67,2),(.stable 16 76,2),(.stable 17 76,4),
  (.stable 18 76,2),(.stable 20 76,4),(.stable 21 112,2),(.stable 22 76,2),
  (.stable 24 115,4),(.stable 25 67,2),(.stable 26 67,2),(.stable 32 76,2),
  (.stable 32 79,4),(.stable 33 124,4),(.stable 34 76,4),(.stable 35 76,2),
  (.stable 36 67,4),(.stable 37 76,2),(.stable 40 67,4),(.stable 42 112,2),
  (.stable 50 76,2),(.stable 56 67,2),(.lower 59,2),(.lower 61,2),
  (.lower 63,2),(.stable 65 124,2),(.stable 66 112,2),(.stable 72 112,2),
  (.stable 80 79,2),(.lower 85,2),(.lower 89,2),(.lower 90,2),
  (.stable 92 67,4),(.stable 96 67,2),(.lower 101,2),(.lower 106,2),
  (.lower 109,2),(.lower 113,2),(.join 1 4,6),(.join 2 116,4),
  (.join 3 28,2),(.join 3 44,2),(.join 4 8,6),(.join 7 48,2),
  (.join 11 52,2),(.join 14 48,2),(.join 16 71,2),(.join 18 68,2),
  (.join 19 71,2),(.join 38 64,2),(.join 41 64,2),(.join 49 116,2),
  (.present 4,34),(.present 127,8),(.absent 5,10),(.absent 12,10)}

private theorem vaughanSunflowerOrdinaryLeaf7Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf7Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf7Yes vaughanSunflowerOrdinaryLeaf7No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf7Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf7Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf7Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf7Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf8Yes : Finset ℕ := {127,2,1,6}
private def vaughanSunflowerOrdinaryLeaf8No : Finset ℕ := {4}
private def vaughanSunflowerOrdinaryLeaf8Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 124,4),(.stable 1 76,4),(.stable 1 79,4),
  (.stable 1 112,2),(.stable 1 115,4),(.stable 1 124,6),(.stable 2 76,4),
  (.stable 2 112,6),(.stable 2 124,6),(.stable 5 112,4),(.stable 6 67,6),
  (.stable 6 112,4),(.stable 6 115,6),(.stable 8 67,2),(.stable 9 112,4),
  (.stable 10 115,4),(.stable 11 112,2),(.stable 16 76,2),(.stable 17 79,4),
  (.stable 18 67,2),(.stable 19 76,2),(.stable 21 76,2),(.stable 22 76,2),
  (.stable 24 112,2),(.stable 25 67,2),(.stable 26 67,2),(.stable 32 76,2),
  (.stable 32 79,4),(.stable 33 76,4),(.stable 34 76,2),(.stable 34 79,2),
  (.stable 35 67,2),(.stable 36 67,2),(.stable 37 67,2),(.stable 38 76,2),
  (.stable 40 67,4),(.stable 68 112,2),(.lower 89,2),(.join 1 2,2),
  (.join 1 6,1),(.join 1 52,1),(.join 1 84,2),(.join 1 100,2),
  (.join 2 61,2),(.join 3 44,2),(.join 3 52,1),(.join 3 56,2),
  (.join 3 60,1),(.join 6 80,2),(.join 6 96,2),(.join 7 24,2),
  (.join 7 50,1),(.join 8 114,4),(.join 12 48,1),(.join 12 49,2),
  (.join 12 50,1),(.join 13 48,2),(.join 14 48,1),(.join 14 53,1),
  (.join 16 71,4),(.join 18 72,2),(.join 20 64,2),(.join 20 78,2),
  (.join 28 77,2),(.join 36 64,2),(.join 41 65,2),(.join 42 66,2),
  (.present 1,22),(.present 2,14),(.present 6,17),(.present 127,8),
  (.absent 4,6)}

private theorem vaughanSunflowerOrdinaryLeaf8Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf8Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf8Yes vaughanSunflowerOrdinaryLeaf8No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf8Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf8Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf8Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf8Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf9Yes : Finset ℕ := {127,2,1}
private def vaughanSunflowerOrdinaryLeaf9No : Finset ℕ := {4,6}
private def vaughanSunflowerOrdinaryLeaf9Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 124,4),(.stable 1 76,6),(.stable 1 79,4),
  (.stable 1 112,8),(.stable 1 115,4),(.stable 1 124,6),(.stable 2 76,6),
  (.stable 2 112,2),(.stable 2 124,6),(.stable 5 67,2),(.stable 5 112,2),
  (.stable 7 112,2),(.stable 8 67,2),(.stable 9 115,4),(.stable 10 112,4),
  (.stable 11 112,2),(.stable 16 76,2),(.stable 17 76,4),(.stable 18 79,4),
  (.stable 19 67,2),(.stable 20 67,2),(.stable 21 67,2),(.stable 22 112,2),
  (.stable 24 67,4),(.stable 32 76,2),(.stable 33 79,4),(.stable 34 76,4),
  (.stable 35 76,2),(.stable 36 67,4),(.stable 37 115,2),(.stable 38 112,2),
  (.stable 40 67,2),(.stable 41 67,2),(.stable 52 67,2),(.lower 55,2),
  (.stable 68 112,2),(.stable 72 112,2),(.stable 80 79,2),(.lower 85,2),
  (.lower 86,2),(.stable 96 67,2),(.lower 101,2),(.lower 102,2),
  (.join 1 2,2),(.join 1 62,2),(.join 2 60,3),(.join 3 28,2),
  (.join 3 44,2),(.join 3 56,2),(.join 8 113,4),(.join 12 48,3),
  (.join 12 49,1),(.join 13 48,1),(.join 13 50,1),(.join 14 49,1),
  (.join 14 50,1),(.join 16 78,4),(.join 20 113,2),(.join 25 64,2),
  (.join 26 66,2),(.join 32 77,4),(.join 40 65,2),(.join 42 64,2),
  (.present 1,26),(.present 2,13),(.present 127,8),(.absent 4,6),
  (.absent 6,4)}

private theorem vaughanSunflowerOrdinaryLeaf9Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf9Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf9Yes vaughanSunflowerOrdinaryLeaf9No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf9Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf9Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf9Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf9Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf10Yes : Finset ℕ := {127,2,3}
private def vaughanSunflowerOrdinaryLeaf10No : Finset ℕ := {4,1}
private def vaughanSunflowerOrdinaryLeaf10Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 124,4),(.stable 2 76,10),(.stable 2 79,4),
  (.stable 2 112,6),(.stable 2 115,4),(.stable 2 124,6),(.stable 5 112,4),
  (.stable 6 112,4),(.stable 7 67,2),(.stable 8 112,2),(.stable 9 76,2),
  (.stable 9 112,2),(.stable 10 67,2),(.stable 10 115,2),(.stable 11 112,2),
  (.stable 13 112,2),(.stable 16 76,2),(.stable 17 76,4),(.stable 18 79,4),
  (.stable 19 67,2),(.stable 20 67,4),(.stable 21 115,2),(.stable 24 67,4),
  (.stable 25 76,2),(.stable 32 76,2),(.stable 33 76,4),(.stable 34 67,4),
  (.stable 35 76,2),(.stable 36 67,2),(.stable 36 112,2),(.stable 37 67,2),
  (.stable 38 115,2),(.stable 40 67,4),(.stable 41 112,2),(.stable 49 76,2),
  (.lower 61,2),(.stable 65 112,2),(.stable 68 112,2),(.stable 72 115,2),
  (.stable 80 79,2),(.lower 85,2),(.lower 89,2),(.stable 93 112,2),
  (.stable 96 79,2),(.stable 99 76,2),(.lower 101,2),(.lower 102,2),
  (.lower 105,2),(.stable 116 67,2),(.join 3 28,2),(.join 3 44,2),
  (.join 3 48,2),(.join 3 50,2),(.join 3 52,2),(.join 3 56,2),
  (.join 8 114,4),(.join 12 51,4),(.join 14 48,2),(.join 16 78,4),
  (.join 22 64,2),(.join 26 64,2),(.join 32 78,4),(.join 42 66,2),
  (.present 2,24),(.present 3,8),(.present 127,8),(.absent 1,6),
  (.absent 4,6)}

private theorem vaughanSunflowerOrdinaryLeaf10Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf10Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf10Yes vaughanSunflowerOrdinaryLeaf10No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf10Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf10Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf10Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf10Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf11Yes : Finset ℕ := {127,2}
private def vaughanSunflowerOrdinaryLeaf11No : Finset ℕ := {4,1,3}
private def vaughanSunflowerOrdinaryLeaf11Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 124,4),(.stable 2 76,6),(.stable 2 79,4),
  (.stable 2 112,6),(.stable 2 115,4),(.stable 2 124,6),(.stable 5 67,2),
  (.stable 5 112,2),(.stable 6 112,4),(.stable 8 112,2),(.stable 9 112,4),
  (.stable 10 115,4),(.stable 13 112,2),(.stable 16 67,2),(.stable 17 76,2),
  (.stable 17 124,2),(.stable 18 79,4),(.stable 20 67,4),(.stable 21 112,2),
  (.stable 22 115,2),(.stable 24 67,4),(.stable 25 76,2),(.stable 28 67,2),
  (.stable 32 76,2),(.stable 32 79,4),(.stable 33 76,2),(.stable 33 112,2),
  (.stable 34 67,2),(.stable 34 76,2),(.stable 36 67,4),(.stable 37 76,2),
  (.stable 38 115,2),(.stable 40 67,2),(.stable 42 67,2),(.stable 44 67,2),
  (.stable 49 76,2),(.stable 52 67,2),(.stable 56 67,2),(.lower 61,2),
  (.lower 63,4),(.stable 65 76,2),(.stable 68 112,2),(.stable 72 67,2),
  (.stable 80 76,2),(.lower 85,2),(.lower 86,2),(.lower 89,2),
  (.stable 98 76,2),(.lower 101,2),(.lower 102,2),(.join 2 96,2),
  (.join 2 104,2),(.join 7 50,2),(.join 8 114,4),(.join 11 48,2),
  (.join 12 19,2),(.join 12 35,2),(.join 14 48,2),(.join 16 78,4),
  (.join 26 66,2),(.join 40 64,2),(.join 41 64,2),(.present 2,24),
  (.present 127,8),(.absent 1,6),(.absent 3,4),(.absent 4,6)}

private theorem vaughanSunflowerOrdinaryLeaf11Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf11Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf11Yes vaughanSunflowerOrdinaryLeaf11No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf11Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf11Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf11Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf11Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf12Yes : Finset ℕ := {127,1,3}
private def vaughanSunflowerOrdinaryLeaf12No : Finset ℕ := {4,2}
private def vaughanSunflowerOrdinaryLeaf12Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 124,4),(.stable 1 76,2),(.stable 1 79,4),
  (.stable 1 112,2),(.stable 1 115,4),(.stable 1 124,6),(.stable 5 67,2),
  (.stable 5 112,2),(.stable 6 112,4),(.stable 7 112,2),(.stable 8 67,2),
  (.stable 8 112,2),(.stable 8 115,2),(.stable 9 112,4),(.stable 10 76,2),
  (.stable 10 112,2),(.stable 11 112,2),(.stable 14 112,2),(.stable 16 76,2),
  (.stable 16 79,4),(.stable 17 76,4),(.stable 18 76,2),(.stable 18 124,2),
  (.stable 19 67,2),(.stable 20 67,2),(.stable 21 112,2),(.stable 22 67,2),
  (.stable 24 67,4),(.stable 26 76,2),(.stable 32 76,2),(.stable 32 79,4),
  (.stable 33 76,4),(.stable 34 76,4),(.stable 35 76,2),(.stable 36 67,2),
  (.stable 36 115,2),(.stable 37 67,2),(.stable 38 115,2),(.stable 40 67,2),
  (.stable 41 67,2),(.stable 42 112,2),(.stable 50 112,2),(.lower 62,2),
  (.stable 66 112,2),(.stable 68 112,2),(.stable 72 115,2),(.stable 80 79,2),
  (.lower 86,2),(.lower 90,2),(.stable 96 67,2),(.lower 101,2),
  (.lower 102,2),(.lower 106,2),(.stable 114 76,2),(.join 1 104,2),
  (.join 3 28,2),(.join 3 44,2),(.join 3 52,2),(.join 3 56,2),
  (.join 3 60,4),(.join 12 48,4),(.join 13 49,2),(.join 20 65,2),
  (.join 25 64,2),(.join 40 64,2),(.present 1,14),(.present 3,8),
  (.present 127,8),(.absent 2,6),(.absent 4,6)}

private theorem vaughanSunflowerOrdinaryLeaf12Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf12Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf12Yes vaughanSunflowerOrdinaryLeaf12No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf12Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf12Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf12Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf12Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf13Yes : Finset ℕ := {127,1}
private def vaughanSunflowerOrdinaryLeaf13No : Finset ℕ := {4,2,3}
private def vaughanSunflowerOrdinaryLeaf13Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 124,4),(.stable 1 76,6),(.stable 1 79,4),
  (.stable 1 112,6),(.stable 1 115,4),(.stable 1 124,6),(.stable 5 112,4),
  (.stable 6 112,4),(.stable 8 112,2),(.stable 9 115,4),(.stable 10 76,2),
  (.stable 10 112,2),(.stable 14 112,2),(.stable 16 67,2),(.stable 17 79,4),
  (.stable 18 76,4),(.stable 20 67,4),(.stable 21 67,2),(.stable 22 67,2),
  (.stable 24 67,4),(.stable 26 124,2),(.stable 28 67,2),(.stable 32 76,2),
  (.stable 32 79,4),(.stable 33 76,4),(.stable 34 76,4),(.stable 36 67,4),
  (.stable 38 115,2),(.stable 40 67,2),(.stable 41 67,2),(.stable 42 112,2),
  (.stable 44 67,2),(.stable 50 76,2),(.stable 52 112,2),(.stable 56 67,2),
  (.lower 62,2),(.lower 63,4),(.stable 66 112,2),(.stable 68 67,2),
  (.stable 72 67,2),(.stable 80 76,2),(.lower 85,2),(.lower 86,2),
  (.stable 87 112,4),(.lower 90,2),(.stable 96 67,2),(.lower 102,2),
  (.lower 106,2),(.join 1 64,2),(.join 7 48,2),(.join 8 113,4),
  (.join 11 49,2),(.join 12 19,2),(.join 12 35,2),(.join 13 48,2),
  (.join 16 77,4),(.join 25 64,2),(.join 37 65,2),(.join 40 65,2),
  (.present 1,22),(.present 127,8),(.absent 2,6),(.absent 3,4),
  (.absent 4,6)}

private theorem vaughanSunflowerOrdinaryLeaf13Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf13Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf13Yes vaughanSunflowerOrdinaryLeaf13No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf13Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf13Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf13Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf13Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf14Yes : Finset ℕ := {127,3}
private def vaughanSunflowerOrdinaryLeaf14No : Finset ℕ := {4,2,1}
private def vaughanSunflowerOrdinaryLeaf14Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,4),(.stable 0 124,4),(.stable 3 79,4),(.stable 3 115,4),
  (.stable 5 67,2),(.stable 5 112,2),(.stable 6 112,2),(.stable 6 124,2),
  (.stable 7 112,2),(.stable 8 112,2),(.stable 8 115,4),(.stable 9 112,4),
  (.stable 10 112,4),(.stable 11 67,2),(.stable 13 112,2),(.stable 14 112,2),
  (.stable 16 76,2),(.stable 16 79,4),(.stable 17 76,4),(.stable 18 76,2),
  (.stable 18 112,2),(.stable 19 76,2),(.stable 20 67,4),(.stable 22 112,2),
  (.stable 24 67,4),(.stable 25 76,2),(.stable 26 76,2),(.stable 32 67,2),
  (.stable 32 76,2),(.stable 32 79,2),(.stable 33 76,4),(.stable 34 76,4),
  (.stable 35 76,2),(.stable 36 67,2),(.stable 36 115,2),(.stable 37 112,2),
  (.stable 38 67,2),(.stable 40 67,4),(.stable 41 124,2),(.stable 49 112,2),
  (.stable 50 76,2),(.stable 52 67,2),(.lower 55,2),(.lower 61,2),
  (.lower 62,2),(.stable 65 76,2),(.stable 66 76,2),(.stable 68 112,2),
  (.stable 72 115,2),(.stable 80 67,2),(.lower 86,2),(.lower 89,2),
  (.lower 90,2),(.stable 93 112,2),(.stable 96 79,2),(.lower 101,2),
  (.lower 102,2),(.lower 105,2),(.join 3 28,2),(.join 3 44,2),
  (.join 3 48,4),(.join 3 56,2),(.join 12 51,4),(.join 21 64,2),
  (.join 42 64,2),(.present 3,14),(.present 127,8),(.absent 1,6),
  (.absent 2,6),(.absent 4,6)}

private theorem vaughanSunflowerOrdinaryLeaf14Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf14Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf14Yes vaughanSunflowerOrdinaryLeaf14No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf14Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf14Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf14Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf14Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf15Yes : Finset ℕ := {127,6}
private def vaughanSunflowerOrdinaryLeaf15No : Finset ℕ := {4,2,1,3}
private def vaughanSunflowerOrdinaryLeaf15Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 115,8),(.stable 0 124,8),(.stable 5 76,4),(.stable 5 112,4),
  (.stable 6 67,4),(.stable 6 76,12),(.stable 6 79,8),(.stable 6 112,8),
  (.stable 6 115,12),(.stable 6 124,12),(.stable 8 67,4),(.stable 8 112,4),
  (.stable 8 115,4),(.stable 9 112,8),(.stable 10 112,8),(.stable 13 112,3),
  (.stable 16 67,4),(.stable 17 76,8),(.stable 18 79,8),(.stable 20 67,4),
  (.stable 20 76,4),(.stable 21 112,4),(.stable 22 67,4),(.stable 24 67,8),
  (.stable 28 67,4),(.stable 32 67,3),(.stable 32 76,4),(.stable 32 79,5),
  (.stable 33 76,1),(.stable 33 124,7),(.stable 34 76,8),(.stable 35 67,1),
  (.stable 36 67,8),(.stable 37 76,4),(.stable 38 79,4),(.stable 40 67,5),
  (.stable 41 76,3),(.stable 42 67,3),(.stable 44 67,3),(.stable 49 76,2),
  (.stable 50 112,3),(.stable 56 67,4),(.lower 61,2),(.lower 63,6),
  (.stable 65 112,4),(.stable 66 112,1),(.stable 68 112,4),(.stable 72 115,4),
  (.lower 85,4),(.lower 89,1),(.lower 101,4),(.lower 105,4),
  (.join 6 25,1),(.join 6 41,1),(.join 6 80,4),(.join 6 96,4),
  (.join 7 48,4),(.join 11 48,4),(.join 12 19,3),(.join 12 35,3),
  (.join 12 49,2),(.join 13 50,1),(.join 14 52,4),(.join 16 78,8),
  (.join 19 44,1),(.join 25 64,3),(.join 26 64,4),(.join 40 66,3),
  (.join 42 64,1),(.present 6,58),(.present 127,16),(.absent 1,12),
  (.absent 2,12),(.absent 3,8),(.absent 4,12)}

private theorem vaughanSunflowerOrdinaryLeaf15Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf15Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf15Yes vaughanSunflowerOrdinaryLeaf15No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf15Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf15Rows<(2:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf15Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf15Rows a=(2:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

private def vaughanSunflowerOrdinaryLeaf16Yes : Finset ℕ := {127}
private def vaughanSunflowerOrdinaryLeaf16No : Finset ℕ := {4,2,1,3,6}
private def vaughanSunflowerOrdinaryLeaf16Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 79,4),(.stable 0 124,4),(.stable 5 112,4),(.stable 7 112,2),
  (.stable 8 67,2),(.stable 8 112,2),(.stable 8 115,2),(.stable 9 76,2),
  (.stable 9 112,2),(.stable 10 112,2),(.stable 10 124,2),(.stable 13 112,2),
  (.stable 16 67,2),(.stable 16 76,2),(.stable 16 79,2),(.stable 17 76,2),
  (.stable 17 112,2),(.stable 18 76,4),(.stable 20 67,4),(.stable 21 67,2),
  (.stable 22 112,2),(.stable 24 67,4),(.stable 25 76,2),(.stable 26 112,2),
  (.stable 28 67,2),(.stable 32 67,2),(.stable 32 79,4),(.stable 33 76,4),
  (.stable 34 124,4),(.stable 36 67,2),(.stable 36 112,2),(.stable 37 67,2),
  (.stable 38 112,2),(.stable 40 67,4),(.stable 41 112,2),(.stable 42 76,2),
  (.stable 44 67,2),(.stable 49 76,2),(.stable 50 112,2),(.stable 52 67,2),
  (.lower 55,2),(.stable 56 67,2),(.lower 61,2),(.lower 63,4),
  (.stable 64 115,4),(.stable 65 124,2),(.stable 66 76,2),(.stable 68 67,2),
  (.stable 72 115,2),(.stable 80 79,2),(.lower 85,2),(.lower 86,2),
  (.stable 87 112,2),(.lower 89,2),(.lower 90,2),(.stable 96 76,2),
  (.lower 101,2),(.lower 102,2),(.lower 105,2),(.lower 106,2),
  (.lower 110,2),(.join 11 48,2),(.join 12 19,2),(.join 12 35,2),
  (.join 14 48,2),(.present 127,8),(.absent 1,6),(.absent 2,6),
  (.absent 3,4),(.absent 4,6),(.absent 6,4)}

private theorem vaughanSunflowerOrdinaryLeaf16Valid :
    ∀ e∈vaughanSunflowerOrdinaryLeaf16Rows,validMaskRow (range 128) vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf16Yes vaughanSunflowerOrdinaryLeaf16No e.1=true := by decide
private theorem vaughanSunflowerOrdinaryLeaf16Offset : maskCertificateOffset vaughanSunflowerOrdinaryLeaf16Rows<(1:ℤ) := by decide
private theorem vaughanSunflowerOrdinaryLeaf16Coeff :
    ∀ a∈range 128,maskCertificateCoeff vaughanSunflowerOrdinaryLeaf16Rows a=(1:ℤ)*vaughanSunflowerOrdinaryMaskScore a := by decide

theorem vaughanSunflowerOrdinary_mask_law (S : Finset ℕ) (sub : S⊆range 128)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanSunflowerMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanSunflowerOrdinaryMaskScore a := by
  have top : 127∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 127 vaughanSunflower_full_move
    rw [vaughanSunflower_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · by_cases h1 : 5∈S
    · by_cases h2 : 11∈S
      · by_cases h3 : 16∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf0Yes vaughanSunflowerOrdinaryLeaf0No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf0Valid (by decide) vaughanSunflowerOrdinaryLeaf0Offset vaughanSunflowerOrdinaryLeaf0Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl|rfl
            · exact top
            · exact h0
            · exact h1
            · exact h2
            · exact h3
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf0No,notMem_empty] at ha
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf1Yes vaughanSunflowerOrdinaryLeaf1No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf1Valid (by decide) vaughanSunflowerOrdinaryLeaf1Offset vaughanSunflowerOrdinaryLeaf1Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact top
            · exact h0
            · exact h1
            · exact h2
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf1No,mem_singleton] at ha
            subst a
            exact h3 aS
      · by_cases h4 : 60∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf2Yes vaughanSunflowerOrdinaryLeaf2No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf2Valid (by decide) vaughanSunflowerOrdinaryLeaf2Offset vaughanSunflowerOrdinaryLeaf2Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf2Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact top
            · exact h0
            · exact h1
            · exact h4
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf2No,mem_singleton] at ha
            subst a
            exact h2 aS
        · by_cases h5 : 14∈S
          · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf3Yes vaughanSunflowerOrdinaryLeaf3No
              vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf3Rows 1 sub cl stable ?_ ?_
              vaughanSunflowerOrdinaryLeaf3Valid (by decide) vaughanSunflowerOrdinaryLeaf3Offset vaughanSunflowerOrdinaryLeaf3Coeff
            · intro a ha
              simp only [vaughanSunflowerOrdinaryLeaf3Yes,mem_insert,mem_singleton] at ha
              rcases ha with rfl|rfl|rfl|rfl
              · exact top
              · exact h0
              · exact h1
              · exact h5
            · apply disjoint_left.mpr
              intro a ha aS
              simp only [vaughanSunflowerOrdinaryLeaf3No,mem_insert,mem_singleton] at ha
              rcases ha with rfl|rfl
              · exact h2 aS
              · exact h4 aS
          · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf4Yes vaughanSunflowerOrdinaryLeaf4No
              vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf4Rows 1 sub cl stable ?_ ?_
              vaughanSunflowerOrdinaryLeaf4Valid (by decide) vaughanSunflowerOrdinaryLeaf4Offset vaughanSunflowerOrdinaryLeaf4Coeff
            · intro a ha
              simp only [vaughanSunflowerOrdinaryLeaf4Yes,mem_insert,mem_singleton] at ha
              rcases ha with rfl|rfl|rfl
              · exact top
              · exact h0
              · exact h1
            · apply disjoint_left.mpr
              intro a ha aS
              simp only [vaughanSunflowerOrdinaryLeaf4No,mem_insert,mem_singleton] at ha
              rcases ha with rfl|rfl|rfl
              · exact h2 aS
              · exact h4 aS
              · exact h5 aS
    · by_cases h6 : 12∈S
      · by_cases h7 : 8∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf5Yes vaughanSunflowerOrdinaryLeaf5No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf5Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf5Valid (by decide) vaughanSunflowerOrdinaryLeaf5Offset vaughanSunflowerOrdinaryLeaf5Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf5Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact top
            · exact h0
            · exact h6
            · exact h7
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf5No,mem_singleton] at ha
            subst a
            exact h1 aS
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf6Yes vaughanSunflowerOrdinaryLeaf6No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf6Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf6Valid (by decide) vaughanSunflowerOrdinaryLeaf6Offset vaughanSunflowerOrdinaryLeaf6Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf6Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact top
            · exact h0
            · exact h6
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf6No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h1 aS
            · exact h7 aS
      · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf7Yes vaughanSunflowerOrdinaryLeaf7No
          vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf7Rows 1 sub cl stable ?_ ?_
          vaughanSunflowerOrdinaryLeaf7Valid (by decide) vaughanSunflowerOrdinaryLeaf7Offset vaughanSunflowerOrdinaryLeaf7Coeff
        · intro a ha
          simp only [vaughanSunflowerOrdinaryLeaf7Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h0
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanSunflowerOrdinaryLeaf7No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h1 aS
          · exact h6 aS
  · by_cases h8 : 2∈S
    · by_cases h9 : 1∈S
      · by_cases h10 : 6∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf8Yes vaughanSunflowerOrdinaryLeaf8No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf8Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf8Valid (by decide) vaughanSunflowerOrdinaryLeaf8Offset vaughanSunflowerOrdinaryLeaf8Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf8Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact top
            · exact h8
            · exact h9
            · exact h10
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf8No,mem_singleton] at ha
            subst a
            exact h0 aS
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf9Yes vaughanSunflowerOrdinaryLeaf9No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf9Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf9Valid (by decide) vaughanSunflowerOrdinaryLeaf9Offset vaughanSunflowerOrdinaryLeaf9Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf9Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact top
            · exact h8
            · exact h9
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf9No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h0 aS
            · exact h10 aS
      · by_cases h11 : 3∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf10Yes vaughanSunflowerOrdinaryLeaf10No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf10Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf10Valid (by decide) vaughanSunflowerOrdinaryLeaf10Offset vaughanSunflowerOrdinaryLeaf10Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf10Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact top
            · exact h8
            · exact h11
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf10No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h0 aS
            · exact h9 aS
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf11Yes vaughanSunflowerOrdinaryLeaf11No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf11Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf11Valid (by decide) vaughanSunflowerOrdinaryLeaf11Offset vaughanSunflowerOrdinaryLeaf11Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf11Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact top
            · exact h8
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf11No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h0 aS
            · exact h9 aS
            · exact h11 aS
    · by_cases h12 : 1∈S
      · by_cases h13 : 3∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf12Yes vaughanSunflowerOrdinaryLeaf12No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf12Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf12Valid (by decide) vaughanSunflowerOrdinaryLeaf12Offset vaughanSunflowerOrdinaryLeaf12Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf12Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact top
            · exact h12
            · exact h13
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf12No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h0 aS
            · exact h8 aS
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf13Yes vaughanSunflowerOrdinaryLeaf13No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf13Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf13Valid (by decide) vaughanSunflowerOrdinaryLeaf13Offset vaughanSunflowerOrdinaryLeaf13Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf13Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact top
            · exact h12
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf13No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h0 aS
            · exact h8 aS
            · exact h13 aS
      · by_cases h14 : 3∈S
        · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf14Yes vaughanSunflowerOrdinaryLeaf14No
            vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf14Rows 1 sub cl stable ?_ ?_
            vaughanSunflowerOrdinaryLeaf14Valid (by decide) vaughanSunflowerOrdinaryLeaf14Offset vaughanSunflowerOrdinaryLeaf14Coeff
          · intro a ha
            simp only [vaughanSunflowerOrdinaryLeaf14Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact top
            · exact h14
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanSunflowerOrdinaryLeaf14No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h0 aS
            · exact h8 aS
            · exact h12 aS
        · by_cases h15 : 6∈S
          · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf15Yes vaughanSunflowerOrdinaryLeaf15No
              vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf15Rows 2 sub cl stable ?_ ?_
              vaughanSunflowerOrdinaryLeaf15Valid (by decide) vaughanSunflowerOrdinaryLeaf15Offset vaughanSunflowerOrdinaryLeaf15Coeff
            · intro a ha
              simp only [vaughanSunflowerOrdinaryLeaf15Yes,mem_insert,mem_singleton] at ha
              rcases ha with rfl|rfl
              · exact top
              · exact h15
            · apply disjoint_left.mpr
              intro a ha aS
              simp only [vaughanSunflowerOrdinaryLeaf15No,mem_insert,mem_singleton] at ha
              rcases ha with rfl|rfl|rfl|rfl
              · exact h0 aS
              · exact h8 aS
              · exact h12 aS
              · exact h14 aS
          · refine linear_mask_certificate (range 128) S vaughanSunflowerMoves vaughanSunflowerOrdinaryLeaf16Yes vaughanSunflowerOrdinaryLeaf16No
              vaughanSunflowerOrdinaryMaskScore vaughanSunflowerOrdinaryLeaf16Rows 1 sub cl stable ?_ ?_
              vaughanSunflowerOrdinaryLeaf16Valid (by decide) vaughanSunflowerOrdinaryLeaf16Offset vaughanSunflowerOrdinaryLeaf16Coeff
            · intro a ha
              simp only [vaughanSunflowerOrdinaryLeaf16Yes,mem_singleton] at ha
              subst a
              exact top
            · apply disjoint_left.mpr
              intro a ha aS
              simp only [vaughanSunflowerOrdinaryLeaf16No,mem_insert,mem_singleton] at ha
              rcases ha with rfl|rfl|rfl|rfl|rfl
              · exact h0 aS
              · exact h8 aS
              · exact h12 aS
              · exact h14 aS
              · exact h15 aS

#print axioms vaughanSunflowerOrdinary_mask_law
end UnionClosedBoundary
