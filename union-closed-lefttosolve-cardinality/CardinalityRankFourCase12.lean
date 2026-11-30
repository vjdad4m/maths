import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_12Weights (i : Fin 6) : ℕ := if i.val=0 then 9 else if i.val=1 then 9 else if i.val=2 then 9 else if i.val=3 then 9 else if i.val=4 then 9 else 11
def vaughanLift4_12Moves : Finset ℕ := {0,43,45,46,47,
  51,53,54,55,58,
  59,60,61,62,63}
def vaughanLift4_12Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,46,53,
  45,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_12_moves_generated :
    generatedFamily vaughanLift4_12Seeds=vaughanLift4_12Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_12_moves_bound : ∀ t∈vaughanLift4_12Moves,t<2^6 := by decide
theorem vaughanLift4_12_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_12_full_move : (63:ℕ)∈vaughanLift4_12Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_12OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_12Weights (decodeSubset 6 a)

private def vaughanLift4_12OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_12OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_12OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 43,20),(.stable 0 45,20),(.stable 0 46,20),(.stable 0 47,38),
  (.stable 0 51,20),(.stable 0 53,20),(.stable 0 54,20),(.stable 0 55,38),
  (.stable 0 58,20),(.stable 0 59,38),(.stable 0 60,20),(.stable 0 61,38),
  (.stable 0 62,38),(.upper 2,8),(.upper 4,12),(.upper 8,6),
  (.upper 16,12),(.upper 32,24),(.upper 34,12),(.upper 40,12),
  (.join 1 8,14),(.join 1 16,2),(.join 1 28,2),(.join 1 30,18),
  (.join 1 34,2),(.join 2 4,4),(.join 2 13,2),(.join 2 16,20),
  (.join 2 29,4),(.join 3 24,10),(.join 3 36,10),(.join 4 8,18),
  (.join 4 11,2),(.join 4 19,2),(.join 5 10,12),(.join 5 30,8),
  (.join 6 17,14),(.join 6 32,2),(.join 6 33,8),(.join 7 32,2),
  (.join 9 20,18),(.join 9 40,2),(.join 9 48,14),(.join 10 17,6),
  (.join 10 32,2),(.join 12 18,38),(.join 14 16,2),(.join 16 34,2),
  (.join 17 32,2),(.join 18 21,2),(.join 20 26,2),(.join 22 25,2),
  (.join 23 24,2),(.join 24 32,2),(.join 24 33,6),(.join 33 36,2),
  (.join 36 40,2),(.join 36 48,2),(.present 0,294),(.present 63,56)}

private theorem vaughanLift4_12OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_12OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf0Yes vaughanLift4_12OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_12OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_12OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_12OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_12OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_12OrdinaryMaskScore a := by decide

private def vaughanLift4_12OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_12OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_12OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 43,1),(.stable 2 51,20),(.stable 2 59,1),(.stable 4 45,20),
  (.stable 4 46,20),(.stable 4 47,38),(.stable 4 53,20),(.stable 4 54,20),
  (.stable 4 55,38),(.stable 4 60,20),(.stable 4 61,38),(.stable 4 62,38),
  (.stable 8 43,5),(.stable 8 51,16),(.stable 16 43,11),(.lower 31,1),
  (.stable 32 43,14),(.stable 32 58,20),(.upper 36,6),(.stable 48 43,10),
  (.join 1 4,2),(.join 1 18,16),(.join 1 26,2),(.join 1 28,9),
  (.join 1 30,4),(.join 1 40,2),(.join 1 48,2),(.join 2 25,2),
  (.join 2 29,9),(.join 2 33,2),(.join 2 36,2),(.join 2 48,2),
  (.join 3 20,16),(.join 3 24,4),(.join 4 8,13),(.join 4 10,14),
  (.join 5 24,8),(.join 5 34,14),(.join 6 9,16),(.join 6 33,4),
  (.join 7 36,2),(.join 8 34,2),(.join 8 48,2),(.join 9 18,4),
  (.join 10 17,2),(.join 10 20,4),(.join 11 16,2),(.join 12 16,7),
  (.join 12 17,6),(.join 12 19,18),(.join 12 21,2),(.join 13 22,2),
  (.join 14 16,16),(.join 16 36,2),(.join 17 40,12),(.join 24 33,8),
  (.join 33 36,2),(.join 36 40,2),(.present 4,243),(.present 63,56),
  (.absent 0,56)}

private theorem vaughanLift4_12OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_12OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf1Yes vaughanLift4_12OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_12OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_12OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_12OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_12OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_12OrdinaryMaskScore a := by decide

private def vaughanLift4_12OrdinaryLeaf2Yes : Finset ℕ := {63,2}
private def vaughanLift4_12OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_12OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 45,54),(.stable 2 43,60),(.stable 2 46,60),(.stable 2 47,114),
  (.stable 2 51,60),(.stable 2 54,60),(.stable 2 55,114),(.stable 2 58,60),
  (.stable 2 59,114),(.stable 2 62,114),(.stable 8 53,38),(.stable 8 60,60),
  (.stable 16 45,60),(.stable 16 53,32),(.lower 31,54),(.upper 32,48),
  (.stable 32 45,6),(.stable 32 53,18),(.upper 34,26),(.stable 40 53,16),
  (.stable 48 53,10),(.join 1 10,32),(.join 1 14,2),(.join 1 56,26),
  (.join 2 8,10),(.join 2 13,6),(.join 2 16,16),(.join 2 28,6),
  (.join 2 48,6),(.join 3 12,6),(.join 3 22,6),(.join 3 34,6),
  (.join 3 36,42),(.join 5 10,28),(.join 5 18,22),(.join 5 34,10),
  (.join 6 9,6),(.join 6 17,8),(.join 6 19,6),(.join 6 24,26),
  (.join 6 25,6),(.join 6 32,6),(.join 6 33,2),(.join 7 32,6),
  (.join 8 34,6),(.join 9 18,48),(.join 9 32,6),(.join 10 20,10),
  (.join 11 20,38),(.join 12 17,48),(.join 12 32,6),(.join 14 17,4),
  (.join 16 33,6),(.join 18 21,6),(.join 20 26,6),(.join 20 32,6),
  (.join 24 33,34),(.join 33 36,6),(.join 40 48,32),(.present 2,686),
  (.present 63,168),(.absent 0,168),(.absent 4,114)}

private theorem vaughanLift4_12OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_12OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf2Yes vaughanLift4_12OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_12OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_12OrdinaryLeaf2Rows<(3:ℤ) := by decide
private theorem vaughanLift4_12OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_12OrdinaryLeaf2Rows a=(3:ℤ)*vaughanLift4_12OrdinaryMaskScore a := by decide

private def vaughanLift4_12OrdinaryLeaf3Yes : Finset ℕ := {63}
private def vaughanLift4_12OrdinaryLeaf3No : Finset ℕ := {0,4,2}
private def vaughanLift4_12OrdinaryLeaf3Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 46,8),(.stable 1 51,20),(.stable 1 53,8),(.stable 3 53,18),
  (.stable 5 51,8),(.stable 5 53,12),(.stable 6 51,12),(.stable 6 54,3),
  (.stable 8 46,20),(.stable 8 47,18),(.stable 9 45,18),(.stable 10 43,20),
  (.stable 12 53,20),(.stable 13 45,2),(.lower 15,16),(.stable 16 43,28),
  (.stable 16 46,8),(.stable 17 43,10),(.stable 18 46,18),(.stable 20 45,16),
  (.stable 20 60,2),(.lower 23,10),(.stable 24 60,1),(.lower 27,12),
  (.stable 28 45,2),(.lower 29,16),(.lower 30,13),(.lower 31,30),
  (.stable 32 54,10),(.stable 32 58,20),(.stable 34 60,12),(.lower 35,2),
  (.stable 36 43,12),(.lower 37,2),(.lower 39,20),(.stable 40 60,8),
  (.lower 42,2),(.stable 48 54,7),(.stable 48 60,9),(.lower 52,2),
  (.join 1 40,2),(.join 3 22,2),(.join 6 24,1),(.join 6 25,2),
  (.join 6 26,2),(.join 7 17,2),(.join 9 18,2),(.join 11 17,2),
  (.join 14 21,2),(.join 16 34,2),(.join 17 32,2),(.join 17 40,4),
  (.join 19 20,2),(.join 24 32,2),(.join 24 33,16),(.join 34 36,2),
  (.join 36 40,2),(.present 63,56),(.absent 0,56),(.absent 2,38),
  (.absent 4,38)}

private theorem vaughanLift4_12OrdinaryLeaf3Valid :
    ∀ e∈vaughanLift4_12OrdinaryLeaf3Rows,validMaskRow (range 64) vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf3Yes vaughanLift4_12OrdinaryLeaf3No e.1=true := by decide
private theorem vaughanLift4_12OrdinaryLeaf3Offset : maskCertificateOffset vaughanLift4_12OrdinaryLeaf3Rows<(1:ℤ) := by decide
private theorem vaughanLift4_12OrdinaryLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_12OrdinaryLeaf3Rows a=(1:ℤ)*vaughanLift4_12OrdinaryMaskScore a := by decide

theorem vaughanLift4_12Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_12Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_12OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_12_full_move
    rw [vaughanLift4_12_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf0Yes vaughanLift4_12OrdinaryLeaf0No
      vaughanLift4_12OrdinaryMaskScore vaughanLift4_12OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_12OrdinaryLeaf0Valid (by decide) vaughanLift4_12OrdinaryLeaf0Offset vaughanLift4_12OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_12OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_12OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf1Yes vaughanLift4_12OrdinaryLeaf1No
        vaughanLift4_12OrdinaryMaskScore vaughanLift4_12OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_12OrdinaryLeaf1Valid (by decide) vaughanLift4_12OrdinaryLeaf1Offset vaughanLift4_12OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_12OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_12OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · by_cases h2 : 2∈S
      · refine linear_mask_certificate (range 64) S vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf2Yes vaughanLift4_12OrdinaryLeaf2No
          vaughanLift4_12OrdinaryMaskScore vaughanLift4_12OrdinaryLeaf2Rows 3 sub cl stable ?_ ?_
          vaughanLift4_12OrdinaryLeaf2Valid (by decide) vaughanLift4_12OrdinaryLeaf2Offset vaughanLift4_12OrdinaryLeaf2Coeff
        · intro a ha
          simp only [vaughanLift4_12OrdinaryLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h2
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_12OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h0 aS
          · exact h1 aS
      · refine linear_mask_certificate (range 64) S vaughanLift4_12Moves vaughanLift4_12OrdinaryLeaf3Yes vaughanLift4_12OrdinaryLeaf3No
          vaughanLift4_12OrdinaryMaskScore vaughanLift4_12OrdinaryLeaf3Rows 1 sub cl stable ?_ ?_
          vaughanLift4_12OrdinaryLeaf3Valid (by decide) vaughanLift4_12OrdinaryLeaf3Offset vaughanLift4_12OrdinaryLeaf3Coeff
        · intro a ha
          simp only [vaughanLift4_12OrdinaryLeaf3Yes,mem_singleton] at ha
          subst a
          exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_12OrdinaryLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h0 aS
          · exact h1 aS
          · exact h2 aS

#print axioms vaughanLift4_12Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_12WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_12Weights (decodeSubset 6 a)

private def vaughanLift4_12WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_12WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_12WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 43,82),(.stable 0 59,30),(.upper 1,83),(.stable 1 51,19),
  (.upper 2,170),(.upper 3,18),(.stable 4 45,124),(.stable 4 46,124),
  (.stable 4 47,362),(.stable 4 53,124),(.stable 4 54,124),(.stable 4 55,362),
  (.stable 4 60,124),(.stable 4 61,362),(.stable 4 62,362),(.upper 5,138),
  (.upper 6,48),(.upper 7,70),(.upper 8,128),(.upper 9,48),
  (.stable 16 43,106),(.stable 32 59,158),(.upper 33,9),(.upper 34,70),
  (.upper 36,96),(.upper 40,80),(.upper 44,42),(.upper 52,42),
  (.join 1 16,8),(.join 1 26,18),(.join 1 42,42),(.join 3 12,111),
  (.join 3 28,27),(.join 5 18,18),(.join 6 9,108),(.join 8 49,42),
  (.join 10 18,9),(.join 10 21,81),(.join 10 48,66),(.join 11 24,70),
  (.join 12 26,45),(.join 13 18,52),(.join 13 24,18),(.join 14 17,27),
  (.join 14 28,43),(.join 15 16,56),(.join 15 20,75),(.join 17 20,11),
  (.join 17 22,70),(.join 17 40,56),(.join 18 33,35),(.join 18 41,42),
  (.join 19 48,70),(.join 20 25,70),(.join 24 33,26),(.join 24 50,42),
  (.join 26 56,16),(.join 33 34,24),(.join 33 38,42),(.join 34 37,42),
  (.join 35 36,40),(.join 35 56,26),(.present 4,1898),(.present 63,672)}

private theorem vaughanLift4_12WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_12WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_12Moves vaughanLift4_12WeightedLeaf0Yes vaughanLift4_12WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_12WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_12WeightedLeaf0Rows<(2:ℤ) := by decide
private theorem vaughanLift4_12WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_12WeightedLeaf0Rows a=(2:ℤ)*vaughanLift4_12WeightedMaskScore a := by decide

private def vaughanLift4_12WeightedLeaf1Yes : Finset ℕ := {63,2}
private def vaughanLift4_12WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_12WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,21),(.stable 0 61,35),(.upper 1,5),(.stable 2 43,62),
  (.stable 2 46,62),(.stable 2 47,181),(.stable 2 51,62),(.stable 2 54,62),
  (.stable 2 55,181),(.stable 2 58,62),(.stable 2 59,181),(.stable 2 62,181),
  (.upper 3,78),(.upper 8,56),(.stable 9 53,78),(.upper 10,5),
  (.stable 12 45,62),(.upper 16,64),(.upper 17,1),(.upper 18,27),
  (.stable 20 53,20),(.stable 24 60,62),(.upper 32,79),(.upper 33,40),
  (.upper 34,34),(.upper 35,21),(.stable 36 61,68),(.upper 40,27),
  (.upper 42,21),(.upper 44,21),(.upper 48,68),(.upper 50,21),
  (.join 1 10,14),(.join 1 12,16),(.join 1 14,35),(.join 1 26,9),
  (.join 1 28,6),(.join 5 18,9),(.join 5 24,9),(.join 5 26,26),
  (.join 5 34,34),(.join 6 25,71),(.join 6 33,7),(.join 7 22,35),
  (.join 8 17,29),(.join 10 13,9),(.join 10 20,44),(.join 10 21,6),
  (.join 11 19,35),(.join 11 20,14),(.join 13 18,42),(.join 16 37,21),
  (.join 17 24,7),(.join 17 40,41),(.join 21 28,29),(.join 33 38,21),
  (.join 41 56,21),(.join 49 52,21),(.present 2,949),(.present 63,336),
  (.absent 4,85)}

private theorem vaughanLift4_12WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_12WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_12Moves vaughanLift4_12WeightedLeaf1Yes vaughanLift4_12WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_12WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_12WeightedLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_12WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_12WeightedLeaf1Rows a=(1:ℤ)*vaughanLift4_12WeightedMaskScore a := by decide

private def vaughanLift4_12WeightedLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_12WeightedLeaf2No : Finset ℕ := {4,2}
private def vaughanLift4_12WeightedLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 45,112),(.stable 1 46,152),(.stable 3 51,67),(.stable 5 43,60),
  (.stable 5 51,64),(.stable 6 46,82),(.stable 6 51,24),(.stable 8 51,120),
  (.stable 9 51,156),(.stable 10 51,18),(.stable 10 54,138),(.stable 12 43,68),
  (.stable 13 43,70),(.stable 14 54,52),(.stable 16 46,170),(.stable 18 53,32),
  (.stable 18 54,124),(.stable 20 45,156),(.stable 21 45,70),(.stable 22 46,2),
  (.stable 24 60,32),(.stable 25 43,2),(.lower 30,88),(.lower 31,186),
  (.stable 32 55,158),(.stable 33 46,12),(.stable 34 58,94),(.stable 35 53,42),
  (.stable 36 53,117),(.stable 38 46,42),(.lower 39,63),(.stable 40 43,124),
  (.stable 40 51,12),(.stable 41 51,12),(.stable 41 53,30),(.stable 42 51,42),
  (.stable 44 45,12),(.stable 44 60,30),(.stable 48 45,84),(.stable 48 51,45),
  (.stable 48 53,7),(.stable 49 54,42),(.stable 50 51,12),(.stable 50 58,30),
  (.stable 52 45,22),(.stable 52 60,20),(.stable 56 60,42),(.join 1 14,18),
  (.join 3 28,70),(.join 3 36,19),(.join 5 26,32),(.join 6 19,20),
  (.join 6 25,30),(.join 7 11,70),(.join 8 19,50),(.join 12 17,88),
  (.join 17 22,68),(.join 24 33,124),(.join 25 26,38),(.join 34 37,42),
  (.present 63,672),(.absent 2,170),(.absent 4,170)}

private theorem vaughanLift4_12WeightedLeaf2Valid :
    ∀ e∈vaughanLift4_12WeightedLeaf2Rows,validMaskRow (range 64) vaughanLift4_12Moves vaughanLift4_12WeightedLeaf2Yes vaughanLift4_12WeightedLeaf2No e.1=true := by decide
private theorem vaughanLift4_12WeightedLeaf2Offset : maskCertificateOffset vaughanLift4_12WeightedLeaf2Rows<(2:ℤ) := by decide
private theorem vaughanLift4_12WeightedLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_12WeightedLeaf2Rows a=(2:ℤ)*vaughanLift4_12WeightedMaskScore a := by decide

theorem vaughanLift4_12Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_12Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_12WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_12_full_move
    rw [vaughanLift4_12_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_12Moves vaughanLift4_12WeightedLeaf0Yes vaughanLift4_12WeightedLeaf0No
      vaughanLift4_12WeightedMaskScore vaughanLift4_12WeightedLeaf0Rows 2 sub cl stable ?_ ?_
      vaughanLift4_12WeightedLeaf0Valid (by decide) vaughanLift4_12WeightedLeaf0Offset vaughanLift4_12WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_12WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_12WeightedLeaf0No,notMem_empty] at ha
  · by_cases h1 : 2∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_12Moves vaughanLift4_12WeightedLeaf1Yes vaughanLift4_12WeightedLeaf1No
        vaughanLift4_12WeightedMaskScore vaughanLift4_12WeightedLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_12WeightedLeaf1Valid (by decide) vaughanLift4_12WeightedLeaf1Offset vaughanLift4_12WeightedLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_12WeightedLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_12WeightedLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_12Moves vaughanLift4_12WeightedLeaf2Yes vaughanLift4_12WeightedLeaf2No
        vaughanLift4_12WeightedMaskScore vaughanLift4_12WeightedLeaf2Rows 2 sub cl stable ?_ ?_
        vaughanLift4_12WeightedLeaf2Valid (by decide) vaughanLift4_12WeightedLeaf2Offset vaughanLift4_12WeightedLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_12WeightedLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_12WeightedLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_12Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase12_seeds :
    rankFourRootFamily (rankFourOrbitCode 12)=vaughanLift4_12Seeds := by decide

theorem rankFourCase12_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 12),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_12Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_12Weights A) := by
  rw [rankFourCase12_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_12Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_12Seeds one A a
    rw [vaughanLift4_12_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_12Moves (maskWeightedIntrinsic vaughanLift4_12Weights)
      vaughanLift4_12_moves_bound vaughanLift4_12Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_12Moves (maskWeightedOrdinary vaughanLift4_12Weights)
      vaughanLift4_12_moves_bound vaughanLift4_12Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase12_law
end UnionClosedBoundary
