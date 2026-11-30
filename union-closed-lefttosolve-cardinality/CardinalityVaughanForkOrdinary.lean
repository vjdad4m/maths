import CardinalityVaughanForkMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanForkOrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanForkWeights (decodeSubset 6 a)

private def vaughanForkOrdinaryLeaf0Yes : Finset ℕ := {63,4,6,7}
private def vaughanForkOrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanForkOrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 56,248),(.stable 1 56,74),(.stable 2 56,58),(.stable 3 56,90),
  (.stable 4 37,72),(.stable 4 38,72),(.stable 4 39,152),(.stable 4 56,88),
  (.stable 4 61,168),(.stable 4 62,168),(.upper 6,10),(.stable 8 38,120),
  (.stable 8 39,80),(.stable 9 37,120),(.stable 10 37,30),(.stable 12 39,90),
  (.stable 16 37,110),(.stable 16 38,90),(.stable 17 38,88),(.stable 18 37,82),
  (.stable 18 38,20),(.stable 20 39,30),(.stable 21 37,10),(.stable 22 38,10),
  (.upper 24,14),(.stable 25 56,32),(.upper 28,10),(.upper 56,270),
  (.join 1 2,44),(.join 1 40,22),(.join 1 50,28),(.join 2 25,8),
  (.join 2 40,8),(.join 2 41,12),(.join 2 48,38),(.join 3 32,42),
  (.join 4 40,40),(.join 4 48,32),(.join 5 14,10),(.join 5 18,18),
  (.join 5 24,6),(.join 5 26,24),(.join 6 13,10),(.join 6 24,38),
  (.join 7 10,50),(.join 7 20,52),(.join 7 24,94),(.join 10 33,38),
  (.join 10 34,2),(.join 11 32,26),(.join 11 34,14),(.join 17 32,10),
  (.join 17 34,22),(.join 19 32,40),(.join 20 36,8),(.join 25 28,32),
  (.join 26 57,48),(.present 4,654),(.present 7,218),(.present 63,248)}

private theorem vaughanForkOrdinaryLeaf0Valid :
    ∀ e∈vaughanForkOrdinaryLeaf0Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf0Yes vaughanForkOrdinaryLeaf0No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf0Offset : maskCertificateOffset vaughanForkOrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf0Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf1Yes : Finset ℕ := {63,4,6}
private def vaughanForkOrdinaryLeaf1No : Finset ℕ := {7}
private def vaughanForkOrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 56,248),(.upper 2,70),(.stable 2 56,58),(.stable 4 37,72),
  (.stable 4 38,72),(.stable 4 39,152),(.stable 4 56,88),(.stable 4 61,168),
  (.stable 4 62,168),(.stable 8 37,120),(.stable 8 38,80),(.stable 10 37,120),
  (.stable 12 38,40),(.stable 12 39,18),(.stable 14 37,10),(.stable 16 37,50),
  (.stable 16 38,140),(.stable 18 37,120),(.stable 20 39,50),(.stable 22 37,10),
  (.upper 24,126),(.stable 27 56,26),(.lower 29,28),(.lower 31,16),
  (.upper 32,26),(.lower 35,42),(.stable 40 39,52),(.lower 43,90),
  (.stable 48 37,70),(.lower 51,90),(.stable 54 37,20),(.upper 56,154),
  (.lower 59,26),(.join 1 6,168),(.join 2 9,20),(.join 2 21,10),
  (.join 2 40,10),(.join 3 6,88),(.join 4 26,38),(.join 5 6,58),
  (.join 6 9,70),(.join 6 17,60),(.join 6 25,60),(.join 9 32,10),
  (.join 9 56,20),(.join 11 28,2),(.join 11 56,58),(.join 12 32,32),
  (.join 13 24,10),(.join 16 34,10),(.join 17 24,16),(.join 17 26,34),
  (.join 17 32,10),(.join 19 28,40),(.join 20 32,40),(.join 25 34,28),
  (.join 33 56,38),(.join 36 40,8),(.present 4,620),(.present 6,446),
  (.present 63,248),(.absent 7,292)}

private theorem vaughanForkOrdinaryLeaf1Valid :
    ∀ e∈vaughanForkOrdinaryLeaf1Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf1Yes vaughanForkOrdinaryLeaf1No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf1Offset : maskCertificateOffset vaughanForkOrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf1Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf2Yes : Finset ℕ := {63,4,10}
private def vaughanForkOrdinaryLeaf2No : Finset ℕ := {6}
private def vaughanForkOrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 56,248),(.stable 1 56,58),(.stable 4 37,72),(.stable 4 38,72),
  (.stable 4 39,152),(.stable 4 56,88),(.stable 4 61,168),(.stable 4 62,168),
  (.upper 8,60),(.stable 8 37,120),(.stable 10 38,120),(.stable 10 39,200),
  (.stable 10 56,196),(.stable 16 37,80),(.stable 16 38,120),(.stable 17 37,40),
  (.stable 18 37,90),(.stable 20 39,77),(.upper 24,144),(.stable 48 39,33),
  (.lower 51,41),(.upper 56,270),(.join 1 10,51),(.join 1 22,10),
  (.join 1 58,49),(.join 2 4,168),(.join 3 4,22),(.join 3 28,13),
  (.join 3 32,43),(.join 3 48,10),(.join 4 10,96),(.join 4 19,40),
  (.join 4 48,27),(.join 5 10,14),(.join 5 18,20),(.join 5 26,24),
  (.join 8 21,10),(.join 8 33,10),(.join 9 14,56),(.join 9 58,64),
  (.join 10 32,10),(.join 10 33,28),(.join 11 28,29),(.join 11 40,62),
  (.join 12 25,20),(.join 12 26,38),(.join 12 32,32),(.join 13 24,8),
  (.join 13 26,2),(.join 14 17,31),(.join 14 25,19),(.join 17 32,10),
  (.join 17 34,38),(.join 17 35,1),(.join 18 32,10),(.join 20 32,13),
  (.join 25 26,8),(.join 25 58,25),(.join 36 40,8),(.present 4,935),
  (.present 10,595),(.present 63,248),(.absent 6,226)}

private theorem vaughanForkOrdinaryLeaf2Valid :
    ∀ e∈vaughanForkOrdinaryLeaf2Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf2Yes vaughanForkOrdinaryLeaf2No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf2Offset : maskCertificateOffset vaughanForkOrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf2Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf3Yes : Finset ℕ := {63,4}
private def vaughanForkOrdinaryLeaf3No : Finset ℕ := {6,10}
private def vaughanForkOrdinaryLeaf3Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 56,248),(.upper 1,66),(.stable 1 56,58),(.stable 3 56,88),
  (.stable 4 37,72),(.stable 4 38,72),(.stable 4 39,152),(.stable 4 56,88),
  (.stable 4 61,168),(.stable 4 62,168),(.lower 7,22),(.stable 8 37,120),
  (.stable 8 38,70),(.stable 9 38,120),(.stable 12 38,50),(.stable 12 39,40),
  (.stable 13 38,10),(.lower 15,60),(.stable 16 37,2),(.stable 16 38,120),
  (.stable 16 39,78),(.stable 17 38,112),(.stable 20 37,50),(.stable 21 38,10),
  (.upper 24,68),(.upper 25,10),(.lower 31,96),(.upper 32,2),
  (.lower 35,42),(.stable 40 39,30),(.lower 42,10),(.lower 43,90),
  (.stable 48 37,60),(.lower 51,22),(.upper 56,230),(.lower 59,4),
  (.join 1 4,24),(.join 1 14,10),(.join 1 48,10),(.join 2 4,168),
  (.join 4 24,34),(.join 4 40,40),(.join 5 18,82),(.join 8 33,10),
  (.join 11 56,40),(.join 17 36,8),(.join 18 32,10),(.join 18 33,28),
  (.join 19 32,40),(.join 20 32,40),(.join 22 25,10),(.join 23 24,12),
  (.join 24 34,38),(.join 25 26,8),(.join 25 28,38),(.join 25 58,6),
  (.join 26 28,38),(.join 26 32,26),(.present 4,848),(.present 63,248),
  (.absent 6,226),(.absent 10,120)}

private theorem vaughanForkOrdinaryLeaf3Valid :
    ∀ e∈vaughanForkOrdinaryLeaf3Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf3Yes vaughanForkOrdinaryLeaf3No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf3Offset : maskCertificateOffset vaughanForkOrdinaryLeaf3Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf3Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf4Yes : Finset ℕ := {63,0,1,3}
private def vaughanForkOrdinaryLeaf4No : Finset ℕ := {4}
private def vaughanForkOrdinaryLeaf4Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 37,72),(.stable 0 38,72),(.stable 0 39,152),(.stable 0 61,168),
  (.stable 0 62,168),(.upper 1,98),(.stable 1 56,58),(.upper 2,56),
  (.stable 2 56,20),(.stable 3 56,138),(.stable 8 37,120),(.stable 8 38,80),
  (.stable 9 38,120),(.stable 10 37,80),(.stable 10 38,30),(.stable 16 37,90),
  (.stable 16 38,110),(.stable 17 37,30),(.stable 17 38,80),(.stable 18 37,120),
  (.stable 20 56,38),(.upper 24,30),(.upper 25,10),(.upper 26,62),
  (.stable 28 56,42),(.lower 31,62),(.stable 40 38,10),(.lower 44,36),
  (.stable 48 38,10),(.lower 52,40),(.upper 56,22),(.join 1 6,2),
  (.join 1 22,10),(.join 2 5,20),(.join 2 12,26),(.join 2 13,10),
  (.join 2 21,8),(.join 2 33,18),(.join 2 48,10),(.join 3 12,60),
  (.join 3 20,52),(.join 3 32,24),(.join 3 40,50),(.join 3 48,50),
  (.join 5 24,38),(.join 6 24,38),(.join 6 25,18),(.join 10 32,10),
  (.join 11 32,40),(.join 12 32,4),(.join 14 25,36),(.join 17 33,10),
  (.join 19 32,40),(.join 21 26,2),(.join 24 34,38),(.join 24 36,8),
  (.join 25 26,8),(.join 33 40,10),(.present 0,384),(.present 3,286),
  (.present 63,248),(.absent 4,138)}

private theorem vaughanForkOrdinaryLeaf4Valid :
    ∀ e∈vaughanForkOrdinaryLeaf4Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf4Yes vaughanForkOrdinaryLeaf4No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf4Offset : maskCertificateOffset vaughanForkOrdinaryLeaf4Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf4Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf4Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf5Yes : Finset ℕ := {63,0,1}
private def vaughanForkOrdinaryLeaf5No : Finset ℕ := {4,3}
private def vaughanForkOrdinaryLeaf5Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 37,72),(.stable 0 38,72),(.stable 0 39,152),(.stable 0 61,168),
  (.stable 0 62,168),(.stable 1 56,156),(.stable 8 37,120),(.stable 8 38,80),
  (.stable 9 38,120),(.stable 10 37,60),(.stable 10 56,58),(.stable 11 56,40),
  (.stable 12 56,33),(.lower 15,58),(.stable 16 37,60),(.stable 16 38,120),
  (.stable 16 39,20),(.stable 17 38,120),(.stable 18 37,1),(.stable 19 37,4),
  (.stable 20 39,45),(.stable 20 56,5),(.stable 21 38,10),(.lower 23,25),
  (.upper 24,77),(.upper 25,47),(.stable 28 56,42),(.lower 31,110),
  (.lower 35,4),(.stable 40 38,40),(.stable 40 39,20),(.lower 42,10),
  (.lower 43,90),(.stable 48 37,60),(.lower 51,24),(.upper 56,22),
  (.join 1 2,168),(.join 1 6,22),(.join 1 14,10),(.join 1 34,38),
  (.join 1 40,10),(.join 1 48,10),(.join 5 18,45),(.join 5 24,13),
  (.join 6 24,36),(.join 10 13,2),(.join 12 25,17),(.join 12 32,40),
  (.join 13 24,8),(.join 18 32,10),(.join 18 33,38),(.join 18 57,26),
  (.join 19 24,8),(.join 19 32,28),(.join 20 32,40),(.join 22 24,2),
  (.join 22 25,8),(.join 24 36,8),(.join 26 57,72),(.present 0,384),
  (.present 1,246),(.present 63,248),(.absent 3,256),(.absent 4,138)}

private theorem vaughanForkOrdinaryLeaf5Valid :
    ∀ e∈vaughanForkOrdinaryLeaf5Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf5Yes vaughanForkOrdinaryLeaf5No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf5Offset : maskCertificateOffset vaughanForkOrdinaryLeaf5Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf5Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf5Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf6Yes : Finset ℕ := {63,0}
private def vaughanForkOrdinaryLeaf6No : Finset ℕ := {4,1}
private def vaughanForkOrdinaryLeaf6Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 37,72),(.stable 0 38,72),(.stable 0 39,152),(.stable 0 61,168),
  (.stable 0 62,168),(.stable 2 56,78),(.stable 3 56,88),(.stable 8 37,62),
  (.stable 8 38,120),(.stable 8 39,18),(.stable 9 38,2),(.stable 9 56,58),
  (.stable 10 37,120),(.stable 12 37,58),(.lower 15,20),(.stable 16 37,80),
  (.stable 16 38,120),(.stable 17 37,40),(.stable 17 38,30),(.stable 18 37,120),
  (.stable 20 56,45),(.lower 23,58),(.upper 24,72),(.stable 26 56,30),
  (.stable 28 56,42),(.lower 31,88),(.lower 35,4),(.stable 36 56,1),
  (.stable 40 39,60),(.lower 43,58),(.lower 44,8),(.stable 48 39,50),
  (.lower 51,12),(.lower 52,29),(.upper 56,22),(.join 2 5,22),
  (.join 2 21,10),(.join 2 33,38),(.join 2 40,10),(.join 2 48,10),
  (.join 5 24,36),(.join 6 9,40),(.join 6 24,18),(.join 9 14,10),
  (.join 9 32,10),(.join 11 24,8),(.join 11 32,32),(.join 12 32,32),
  (.join 13 24,10),(.join 17 22,2),(.join 17 34,38),(.join 17 48,10),
  (.join 19 32,40),(.join 20 25,22),(.join 20 26,12),(.join 20 32,4),
  (.join 20 36,7),(.join 22 24,8),(.join 25 58,50),(.join 26 29,30),
  (.present 0,384),(.present 63,248),(.absent 1,168),(.absent 4,138)}

private theorem vaughanForkOrdinaryLeaf6Valid :
    ∀ e∈vaughanForkOrdinaryLeaf6Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf6Yes vaughanForkOrdinaryLeaf6No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf6Offset : maskCertificateOffset vaughanForkOrdinaryLeaf6Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf6Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf6Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf7Yes : Finset ℕ := {63,2}
private def vaughanForkOrdinaryLeaf7No : Finset ℕ := {4,0}
private def vaughanForkOrdinaryLeaf7Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 37,72),(.stable 1 56,58),(.stable 2 38,72),(.stable 2 39,152),
  (.stable 2 56,156),(.stable 2 62,168),(.stable 3 56,40),(.stable 8 37,120),
  (.stable 8 38,77),(.stable 8 39,3),(.stable 9 38,25),(.stable 10 37,120),
  (.stable 12 38,43),(.stable 12 56,24),(.lower 15,50),(.stable 16 37,60),
  (.stable 16 38,120),(.stable 16 39,20),(.stable 17 38,60),(.stable 18 37,120),
  (.stable 20 56,64),(.lower 23,21),(.stable 24 37,146),(.lower 29,38),
  (.stable 40 39,52),(.lower 43,12),(.lower 44,32),(.stable 48 37,60),
  (.lower 51,36),(.lower 52,40),(.stable 56 37,22),(.join 1 6,28),
  (.join 1 14,10),(.join 2 13,10),(.join 2 21,10),(.join 2 25,8),
  (.join 2 28,24),(.join 2 33,38),(.join 2 40,10),(.join 2 48,10),
  (.join 2 49,37),(.join 3 20,26),(.join 3 28,18),(.join 3 32,4),
  (.join 5 26,58),(.join 6 17,13),(.join 6 25,3),(.join 6 26,14),
  (.join 7 24,6),(.join 9 22,10),(.join 9 32,10),(.join 9 34,38),
  (.join 9 58,37),(.join 11 32,40),(.join 12 19,23),(.join 17 32,47),
  (.join 19 32,17),(.join 25 58,61),(.join 36 40,8),(.present 2,527),
  (.present 63,248),(.absent 0,248),(.absent 4,138)}

private theorem vaughanForkOrdinaryLeaf7Valid :
    ∀ e∈vaughanForkOrdinaryLeaf7Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf7Yes vaughanForkOrdinaryLeaf7No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf7Offset : maskCertificateOffset vaughanForkOrdinaryLeaf7Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf7Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf7Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

private def vaughanForkOrdinaryLeaf8Yes : Finset ℕ := {63}
private def vaughanForkOrdinaryLeaf8No : Finset ℕ := {4,0,2}
private def vaughanForkOrdinaryLeaf8Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 37,72),(.stable 1 38,96),(.stable 3 37,18),(.stable 3 56,70),
  (.stable 6 38,50),(.lower 7,22),(.stable 8 37,120),(.stable 8 38,80),
  (.stable 9 38,118),(.stable 10 37,72),(.stable 10 38,14),(.stable 10 56,30),
  (.stable 11 56,40),(.stable 12 56,58),(.stable 14 37,10),(.lower 15,62),
  (.stable 16 37,102),(.stable 16 38,86),(.stable 17 38,110),(.stable 18 37,82),
  (.stable 19 56,28),(.stable 20 38,34),(.stable 20 56,2),(.stable 21 38,8),
  (.lower 23,22),(.stable 24 37,142),(.stable 25 56,58),(.stable 26 38,72),
  (.lower 27,8),(.stable 28 56,28),(.lower 30,34),(.lower 31,118),
  (.stable 32 38,22),(.stable 32 62,96),(.stable 33 38,38),(.stable 34 56,28),
  (.lower 35,42),(.stable 40 38,26),(.stable 40 61,4),(.lower 41,10),
  (.lower 42,10),(.lower 43,90),(.stable 48 37,18),(.lower 49,10),
  (.lower 51,78),(.stable 56 37,22),(.join 5 18,38),(.join 5 24,10),
  (.join 5 28,10),(.join 6 13,8),(.join 9 21,2),(.join 10 28,4),
  (.join 12 40,32),(.join 13 16,2),(.join 16 34,10),(.join 17 22,10),
  (.join 19 48,12),(.join 20 25,14),(.join 20 48,40),(.join 36 40,8),
  (.present 63,248),(.absent 0,248),(.absent 2,168),(.absent 4,138)}

private theorem vaughanForkOrdinaryLeaf8Valid :
    ∀ e∈vaughanForkOrdinaryLeaf8Rows,validMaskRow (range 64) vaughanForkMoves vaughanForkOrdinaryLeaf8Yes vaughanForkOrdinaryLeaf8No e.1=true := by decide
private theorem vaughanForkOrdinaryLeaf8Offset : maskCertificateOffset vaughanForkOrdinaryLeaf8Rows<(1:ℤ) := by decide
private theorem vaughanForkOrdinaryLeaf8Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanForkOrdinaryLeaf8Rows a=(1:ℤ)*vaughanForkOrdinaryMaskScore a := by decide

theorem vaughanForkOrdinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanForkMoves,a|||b∈S) :
    0≤∑ a∈S,vaughanForkOrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanFork_full_move
    rw [vaughanFork_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · by_cases h1 : 6∈S
    · by_cases h2 : 7∈S
      · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf0Yes vaughanForkOrdinaryLeaf0No
          vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
          vaughanForkOrdinaryLeaf0Valid (by decide) vaughanForkOrdinaryLeaf0Offset vaughanForkOrdinaryLeaf0Coeff
        · intro a ha
          simp only [vaughanForkOrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl|rfl
          · exact top
          · exact h0
          · exact h1
          · exact h2
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanForkOrdinaryLeaf0No,notMem_empty] at ha
      · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf1Yes vaughanForkOrdinaryLeaf1No
          vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
          vaughanForkOrdinaryLeaf1Valid (by decide) vaughanForkOrdinaryLeaf1Offset vaughanForkOrdinaryLeaf1Coeff
        · intro a ha
          simp only [vaughanForkOrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact top
          · exact h0
          · exact h1
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanForkOrdinaryLeaf1No,mem_singleton] at ha
          subst a
          exact h2 aS
    · by_cases h3 : 10∈S
      · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf2Yes vaughanForkOrdinaryLeaf2No
          vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
          vaughanForkOrdinaryLeaf2Valid (by decide) vaughanForkOrdinaryLeaf2Offset vaughanForkOrdinaryLeaf2Coeff
        · intro a ha
          simp only [vaughanForkOrdinaryLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact top
          · exact h0
          · exact h3
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanForkOrdinaryLeaf2No,mem_singleton] at ha
          subst a
          exact h1 aS
      · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf3Yes vaughanForkOrdinaryLeaf3No
          vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf3Rows 1 sub cl stable ?_ ?_
          vaughanForkOrdinaryLeaf3Valid (by decide) vaughanForkOrdinaryLeaf3Offset vaughanForkOrdinaryLeaf3Coeff
        · intro a ha
          simp only [vaughanForkOrdinaryLeaf3Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h0
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanForkOrdinaryLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h1 aS
          · exact h3 aS
  · by_cases h4 : 0∈S
    · by_cases h5 : 1∈S
      · by_cases h6 : 3∈S
        · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf4Yes vaughanForkOrdinaryLeaf4No
            vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf4Rows 1 sub cl stable ?_ ?_
            vaughanForkOrdinaryLeaf4Valid (by decide) vaughanForkOrdinaryLeaf4Offset vaughanForkOrdinaryLeaf4Coeff
          · intro a ha
            simp only [vaughanForkOrdinaryLeaf4Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact top
            · exact h4
            · exact h5
            · exact h6
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanForkOrdinaryLeaf4No,mem_singleton] at ha
            subst a
            exact h0 aS
        · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf5Yes vaughanForkOrdinaryLeaf5No
            vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf5Rows 1 sub cl stable ?_ ?_
            vaughanForkOrdinaryLeaf5Valid (by decide) vaughanForkOrdinaryLeaf5Offset vaughanForkOrdinaryLeaf5Coeff
          · intro a ha
            simp only [vaughanForkOrdinaryLeaf5Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact top
            · exact h4
            · exact h5
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [vaughanForkOrdinaryLeaf5No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h0 aS
            · exact h6 aS
      · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf6Yes vaughanForkOrdinaryLeaf6No
          vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf6Rows 1 sub cl stable ?_ ?_
          vaughanForkOrdinaryLeaf6Valid (by decide) vaughanForkOrdinaryLeaf6Offset vaughanForkOrdinaryLeaf6Coeff
        · intro a ha
          simp only [vaughanForkOrdinaryLeaf6Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h4
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanForkOrdinaryLeaf6No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h0 aS
          · exact h5 aS
    · by_cases h7 : 2∈S
      · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf7Yes vaughanForkOrdinaryLeaf7No
          vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf7Rows 1 sub cl stable ?_ ?_
          vaughanForkOrdinaryLeaf7Valid (by decide) vaughanForkOrdinaryLeaf7Offset vaughanForkOrdinaryLeaf7Coeff
        · intro a ha
          simp only [vaughanForkOrdinaryLeaf7Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h7
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanForkOrdinaryLeaf7No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h0 aS
          · exact h4 aS
      · refine linear_mask_certificate (range 64) S vaughanForkMoves vaughanForkOrdinaryLeaf8Yes vaughanForkOrdinaryLeaf8No
          vaughanForkOrdinaryMaskScore vaughanForkOrdinaryLeaf8Rows 1 sub cl stable ?_ ?_
          vaughanForkOrdinaryLeaf8Valid (by decide) vaughanForkOrdinaryLeaf8Offset vaughanForkOrdinaryLeaf8Coeff
        · intro a ha
          simp only [vaughanForkOrdinaryLeaf8Yes,mem_singleton] at ha
          subst a
          exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanForkOrdinaryLeaf8No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h0 aS
          · exact h4 aS
          · exact h7 aS

#print axioms vaughanForkOrdinary_mask_law
end UnionClosedBoundary
