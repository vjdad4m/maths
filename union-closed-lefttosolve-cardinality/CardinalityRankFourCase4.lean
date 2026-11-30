import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_4Weights (i : Fin 6) : ℕ := if i.val=0 then 9 else if i.val=1 then 9 else if i.val=2 then 9 else if i.val=3 then 9 else if i.val=4 then 9 else 11
def vaughanLift4_4Moves : Finset ℕ := {0,45,46,47,51,
  53,54,55,57,58,
  59,60,61,62,63}
def vaughanLift4_4Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,46,57,
  53,45,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_4_moves_generated :
    generatedFamily vaughanLift4_4Seeds=vaughanLift4_4Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_4_moves_bound : ∀ t∈vaughanLift4_4Moves,t<2^6 := by decide
theorem vaughanLift4_4_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_4_full_move : (63:ℕ)∈vaughanLift4_4Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_4OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_4Weights (decodeSubset 6 a)

private def vaughanLift4_4OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_4OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_4OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 45,20),(.stable 0 46,20),(.stable 0 47,38),(.stable 0 51,20),
  (.stable 0 53,20),(.stable 0 54,20),(.stable 0 55,38),(.stable 0 57,20),
  (.stable 0 58,20),(.stable 0 59,38),(.stable 0 60,20),(.stable 0 61,38),
  (.stable 0 62,38),(.upper 4,12),(.upper 8,16),(.upper 16,18),
  (.upper 32,24),(.upper 36,8),(.upper 48,12),(.join 1 2,12),
  (.join 1 8,4),(.join 1 14,6),(.join 1 22,2),(.join 1 30,14),
  (.join 2 8,18),(.join 2 12,4),(.join 2 21,2),(.join 2 32,2),
  (.join 3 4,4),(.join 3 24,12),(.join 3 36,4),(.join 3 40,12),
  (.join 4 9,4),(.join 4 16,18),(.join 5 10,2),(.join 5 18,10),
  (.join 5 26,2),(.join 5 34,6),(.join 6 9,8),(.join 6 32,2),
  (.join 6 33,10),(.join 7 24,6),(.join 9 28,2),(.join 9 32,2),
  (.join 9 34,8),(.join 10 20,36),(.join 11 24,2),(.join 12 17,14),
  (.join 12 32,2),(.join 13 18,6),(.join 16 36,2),(.join 17 30,6),
  (.join 18 25,2),(.join 18 32,2),(.join 19 20,2),(.join 33 34,2),
  (.join 33 36,2),(.join 33 48,2),(.join 34 40,2),(.join 40 48,2),
  (.present 0,294),(.present 63,56)}

private theorem vaughanLift4_4OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_4OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf0Yes vaughanLift4_4OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_4OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_4OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_4OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_4OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_4OrdinaryMaskScore a := by decide

private def vaughanLift4_4OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_4OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_4OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 57,1),(.stable 2 57,1),(.stable 4 45,20),(.stable 4 46,20),
  (.stable 4 47,38),(.stable 4 53,20),(.stable 4 54,20),(.stable 4 55,38),
  (.stable 4 60,20),(.stable 4 61,38),(.stable 4 62,38),(.stable 8 51,21),
  (.stable 16 57,19),(.stable 16 59,12),(.lower 31,1),(.stable 32 51,14),
  (.stable 32 58,20),(.stable 48 51,6),(.stable 48 59,4),(.join 1 4,15),
  (.join 1 6,6),(.join 1 22,2),(.join 1 26,8),(.join 1 40,6),
  (.join 2 16,3),(.join 2 24,14),(.join 2 28,2),(.join 2 33,2),
  (.join 2 36,2),(.join 2 40,8),(.join 2 41,4),(.join 2 48,2),
  (.join 3 20,12),(.join 3 36,8),(.join 4 11,2),(.join 4 19,2),
  (.join 4 25,2),(.join 4 48,2),(.join 5 8,15),(.join 5 26,8),
  (.join 5 30,2),(.join 5 34,10),(.join 6 9,14),(.join 7 24,6),
  (.join 7 36,2),(.join 8 48,2),(.join 9 34,6),(.join 10 17,8),
  (.join 10 20,8),(.join 10 33,4),(.join 12 17,12),(.join 12 18,6),
  (.join 12 21,2),(.join 13 18,17),(.join 14 16,2),(.join 16 33,2),
  (.join 33 36,2),(.join 33 42,6),(.join 36 40,2),(.present 4,237),
  (.present 63,56),(.absent 0,56)}

private theorem vaughanLift4_4OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_4OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf1Yes vaughanLift4_4OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_4OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_4OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_4OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_4OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_4OrdinaryMaskScore a := by decide

private def vaughanLift4_4OrdinaryLeaf2Yes : Finset ℕ := {63,2}
private def vaughanLift4_4OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_4OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 45,18),(.stable 2 46,20),(.stable 2 47,38),(.stable 2 51,20),
  (.stable 2 54,20),(.stable 2 55,38),(.stable 2 58,20),(.stable 2 59,38),
  (.stable 2 62,38),(.stable 8 45,2),(.stable 8 53,28),(.stable 16 45,10),
  (.stable 16 53,20),(.stable 16 57,2),(.upper 18,2),(.lower 31,16),
  (.upper 32,2),(.stable 32 57,18),(.upper 34,14),(.lower 39,2),
  (.stable 40 60,4),(.stable 48 60,16),(.join 1 2,14),(.join 1 6,2),
  (.join 1 26,2),(.join 1 28,2),(.join 2 13,6),(.join 2 29,16),
  (.join 3 12,10),(.join 3 32,2),(.join 3 36,14),(.join 3 40,8),
  (.join 5 8,4),(.join 5 18,12),(.join 5 24,2),(.join 5 32,2),
  (.join 6 17,2),(.join 6 24,14),(.join 6 32,2),(.join 7 32,4),
  (.join 8 19,2),(.join 8 33,2),(.join 9 18,4),(.join 9 20,16),
  (.join 10 17,6),(.join 10 33,12),(.join 10 40,2),(.join 11 16,2),
  (.join 12 17,10),(.join 14 17,2),(.join 16 33,2),(.join 16 34,2),
  (.join 18 21,2),(.join 20 25,2),(.join 20 32,2),(.join 22 24,2),
  (.join 24 32,2),(.join 36 40,2),(.present 2,230),(.present 63,56),
  (.absent 0,56),(.absent 4,38)}

private theorem vaughanLift4_4OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_4OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf2Yes vaughanLift4_4OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_4OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_4OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_4OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_4OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_4OrdinaryMaskScore a := by decide

private def vaughanLift4_4OrdinaryLeaf3Yes : Finset ℕ := {63}
private def vaughanLift4_4OrdinaryLeaf3No : Finset ℕ := {0,4,2}
private def vaughanLift4_4OrdinaryLeaf3Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 45,8),(.stable 1 46,28),(.stable 3 45,10),(.stable 3 51,10),
  (.stable 5 51,18),(.stable 6 51,9),(.stable 6 54,4),(.stable 7 51,2),
  (.stable 8 51,38),(.stable 9 57,4),(.stable 10 46,20),(.stable 12 60,16),
  (.lower 15,14),(.stable 16 45,36),(.stable 17 51,10),(.stable 17 54,7),
  (.stable 17 57,1),(.stable 19 53,2),(.stable 20 46,16),(.stable 20 54,4),
  (.lower 23,16),(.stable 24 57,1),(.stable 24 58,6),(.stable 26 46,2),
  (.lower 29,10),(.lower 30,3),(.lower 31,34),(.stable 32 53,20),
  (.stable 32 54,12),(.stable 33 57,14),(.stable 34 58,14),(.lower 35,2),
  (.stable 36 45,12),(.lower 39,20),(.stable 40 53,2),(.stable 40 54,8),
  (.stable 40 60,4),(.lower 41,2),(.lower 42,2),(.lower 43,20),
  (.stable 48 46,12),(.lower 52,2),(.join 1 36,2),(.join 5 11,2),
  (.join 6 24,5),(.join 6 32,2),(.join 9 18,16),(.join 12 18,4),
  (.join 13 25,2),(.join 14 24,2),(.join 16 33,2),(.join 17 28,2),
  (.join 21 24,2),(.join 22 24,2),(.join 24 48,2),(.join 34 48,2),
  (.join 36 40,2),(.present 63,56),(.absent 0,56),(.absent 2,38),
  (.absent 4,38)}

private theorem vaughanLift4_4OrdinaryLeaf3Valid :
    ∀ e∈vaughanLift4_4OrdinaryLeaf3Rows,validMaskRow (range 64) vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf3Yes vaughanLift4_4OrdinaryLeaf3No e.1=true := by decide
private theorem vaughanLift4_4OrdinaryLeaf3Offset : maskCertificateOffset vaughanLift4_4OrdinaryLeaf3Rows<(1:ℤ) := by decide
private theorem vaughanLift4_4OrdinaryLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_4OrdinaryLeaf3Rows a=(1:ℤ)*vaughanLift4_4OrdinaryMaskScore a := by decide

theorem vaughanLift4_4Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_4Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_4OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_4_full_move
    rw [vaughanLift4_4_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf0Yes vaughanLift4_4OrdinaryLeaf0No
      vaughanLift4_4OrdinaryMaskScore vaughanLift4_4OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_4OrdinaryLeaf0Valid (by decide) vaughanLift4_4OrdinaryLeaf0Offset vaughanLift4_4OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_4OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_4OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf1Yes vaughanLift4_4OrdinaryLeaf1No
        vaughanLift4_4OrdinaryMaskScore vaughanLift4_4OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_4OrdinaryLeaf1Valid (by decide) vaughanLift4_4OrdinaryLeaf1Offset vaughanLift4_4OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_4OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_4OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · by_cases h2 : 2∈S
      · refine linear_mask_certificate (range 64) S vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf2Yes vaughanLift4_4OrdinaryLeaf2No
          vaughanLift4_4OrdinaryMaskScore vaughanLift4_4OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
          vaughanLift4_4OrdinaryLeaf2Valid (by decide) vaughanLift4_4OrdinaryLeaf2Offset vaughanLift4_4OrdinaryLeaf2Coeff
        · intro a ha
          simp only [vaughanLift4_4OrdinaryLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h2
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_4OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h0 aS
          · exact h1 aS
      · refine linear_mask_certificate (range 64) S vaughanLift4_4Moves vaughanLift4_4OrdinaryLeaf3Yes vaughanLift4_4OrdinaryLeaf3No
          vaughanLift4_4OrdinaryMaskScore vaughanLift4_4OrdinaryLeaf3Rows 1 sub cl stable ?_ ?_
          vaughanLift4_4OrdinaryLeaf3Valid (by decide) vaughanLift4_4OrdinaryLeaf3Offset vaughanLift4_4OrdinaryLeaf3Coeff
        · intro a ha
          simp only [vaughanLift4_4OrdinaryLeaf3Yes,mem_singleton] at ha
          subst a
          exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_4OrdinaryLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h0 aS
          · exact h1 aS
          · exact h2 aS

#print axioms vaughanLift4_4Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_4WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_4Weights (decodeSubset 6 a)

private def vaughanLift4_4WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_4WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_4WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 51,27),(.stable 0 59,29),(.upper 1,8),(.stable 1 58,32),
  (.upper 2,59),(.upper 3,3),(.stable 4 45,62),(.stable 4 46,62),
  (.stable 4 47,181),(.stable 4 53,62),(.stable 4 54,62),(.stable 4 55,181),
  (.stable 4 60,62),(.stable 4 61,181),(.stable 4 62,181),(.upper 5,65),
  (.upper 6,28),(.upper 7,21),(.upper 8,64),(.upper 9,3),
  (.upper 20,24),(.stable 32 59,79),(.upper 34,47),(.upper 36,62),
  (.upper 44,21),(.upper 48,32),(.upper 52,21),(.join 1 20,19),
  (.join 1 26,5),(.join 1 42,21),(.join 2 13,26),(.join 3 12,69),
  (.join 3 36,6),(.join 5 18,13),(.join 6 9,50),(.join 7 33,14),
  (.join 8 35,21),(.join 9 18,4),(.join 9 50,21),(.join 10 21,54),
  (.join 10 23,4),(.join 10 33,20),(.join 11 24,35),(.join 12 26,9),
  (.join 13 24,9),(.join 14 28,35),(.join 15 16,85),(.join 15 17,16),
  (.join 17 22,35),(.join 17 40,27),(.join 18 40,41),(.join 18 41,20),
  (.join 19 48,35),(.join 20 25,35),(.join 24 33,13),(.join 24 49,21),
  (.join 26 56,21),(.join 33 38,21),(.join 34 37,21),(.join 41 48,1),
  (.present 4,949),(.present 63,336)}

private theorem vaughanLift4_4WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_4WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_4Moves vaughanLift4_4WeightedLeaf0Yes vaughanLift4_4WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_4WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_4WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_4WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_4WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_4WeightedMaskScore a := by decide

private def vaughanLift4_4WeightedLeaf1Yes : Finset ℕ := {63,2}
private def vaughanLift4_4WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_4WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,15),(.stable 0 45,41),(.upper 1,77),(.stable 2 46,62),
  (.stable 2 47,181),(.stable 2 51,62),(.stable 2 54,62),(.stable 2 55,181),
  (.stable 2 58,62),(.stable 2 59,181),(.stable 2 62,181),(.upper 3,13),
  (.upper 6,15),(.upper 8,13),(.stable 9 57,62),(.upper 10,22),
  (.stable 12 53,71),(.upper 16,5),(.stable 16 60,62),(.upper 17,17),
  (.upper 18,63),(.upper 24,15),(.upper 26,27),(.upper 32,79),
  (.upper 34,27),(.upper 36,40),(.stable 37 53,21),(.upper 38,21),
  (.stable 40 53,68),(.stable 41 53,21),(.upper 42,6),(.stable 44 45,21),
  (.upper 48,68),(.upper 49,1),(.upper 50,21),(.join 1 26,8),
  (.join 3 20,30),(.join 3 28,35),(.join 5 10,9),(.join 5 24,28),
  (.join 5 34,41),(.join 6 8,28),(.join 6 25,35),(.join 7 8,9),
  (.join 7 13,26),(.join 8 19,35),(.join 9 18,1),(.join 9 42,15),
  (.join 10 33,47),(.join 11 20,35),(.join 12 17,7),(.join 13 16,9),
  (.join 14 16,9),(.join 14 17,54),(.join 18 21,14),(.join 20 49,13),
  (.join 21 56,21),(.join 22 24,35),(.join 33 52,21),(.join 35 36,21),
  (.join 36 49,7),(.present 2,887),(.present 63,336),(.absent 4,85)}

private theorem vaughanLift4_4WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_4WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_4Moves vaughanLift4_4WeightedLeaf1Yes vaughanLift4_4WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_4WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_4WeightedLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_4WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_4WeightedLeaf1Rows a=(1:ℤ)*vaughanLift4_4WeightedMaskScore a := by decide

private def vaughanLift4_4WeightedLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_4WeightedLeaf2No : Finset ℕ := {4,2}
private def vaughanLift4_4WeightedLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 46,224),(.stable 1 46,340),(.stable 3 53,132),(.stable 5 46,244),
  (.stable 6 51,95),(.stable 6 54,72),(.stable 8 51,340),(.stable 9 51,187),
  (.stable 10 51,64),(.stable 10 58,248),(.stable 12 53,136),(.stable 14 45,140),
  (.stable 16 55,340),(.stable 17 45,64),(.stable 17 53,36),(.stable 18 46,167),
  (.stable 20 46,312),(.stable 24 57,63),(.stable 25 57,140),(.stable 26 46,140),
  (.lower 27,36),(.stable 28 60,140),(.lower 30,176),(.lower 31,418),
  (.stable 32 51,164),(.stable 32 53,152),(.stable 33 54,157),(.stable 33 60,115),
  (.stable 35 57,84),(.stable 36 54,176),(.stable 38 58,84),(.stable 40 45,248),
  (.stable 40 46,24),(.stable 41 51,49),(.stable 41 57,35),(.lower 43,44),
  (.stable 44 60,84),(.stable 48 45,241),(.stable 48 46,21),(.stable 48 57,10),
  (.stable 49 45,84),(.stable 50 51,84),(.stable 52 53,60),(.stable 52 60,24),
  (.stable 56 45,84),(.join 3 36,96),(.join 3 42,84),(.join 5 34,68),
  (.join 6 9,5),(.join 6 11,140),(.join 7 13,31),(.join 7 24,109),
  (.join 9 34,120),(.join 12 17,176),(.join 13 18,5),(.join 13 22,104),
  (.join 17 22,36),(.join 18 21,140),(.join 19 24,140),(.join 34 37,84),
  (.present 63,1344),(.absent 2,340),(.absent 4,340)}

private theorem vaughanLift4_4WeightedLeaf2Valid :
    ∀ e∈vaughanLift4_4WeightedLeaf2Rows,validMaskRow (range 64) vaughanLift4_4Moves vaughanLift4_4WeightedLeaf2Yes vaughanLift4_4WeightedLeaf2No e.1=true := by decide
private theorem vaughanLift4_4WeightedLeaf2Offset : maskCertificateOffset vaughanLift4_4WeightedLeaf2Rows<(4:ℤ) := by decide
private theorem vaughanLift4_4WeightedLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_4WeightedLeaf2Rows a=(4:ℤ)*vaughanLift4_4WeightedMaskScore a := by decide

theorem vaughanLift4_4Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_4Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_4WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_4_full_move
    rw [vaughanLift4_4_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_4Moves vaughanLift4_4WeightedLeaf0Yes vaughanLift4_4WeightedLeaf0No
      vaughanLift4_4WeightedMaskScore vaughanLift4_4WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_4WeightedLeaf0Valid (by decide) vaughanLift4_4WeightedLeaf0Offset vaughanLift4_4WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_4WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_4WeightedLeaf0No,notMem_empty] at ha
  · by_cases h1 : 2∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_4Moves vaughanLift4_4WeightedLeaf1Yes vaughanLift4_4WeightedLeaf1No
        vaughanLift4_4WeightedMaskScore vaughanLift4_4WeightedLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_4WeightedLeaf1Valid (by decide) vaughanLift4_4WeightedLeaf1Offset vaughanLift4_4WeightedLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_4WeightedLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_4WeightedLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_4Moves vaughanLift4_4WeightedLeaf2Yes vaughanLift4_4WeightedLeaf2No
        vaughanLift4_4WeightedMaskScore vaughanLift4_4WeightedLeaf2Rows 4 sub cl stable ?_ ?_
        vaughanLift4_4WeightedLeaf2Valid (by decide) vaughanLift4_4WeightedLeaf2Offset vaughanLift4_4WeightedLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_4WeightedLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_4WeightedLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_4Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase4_seeds :
    rankFourRootFamily (rankFourOrbitCode 4)=vaughanLift4_4Seeds := by decide

theorem rankFourCase4_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 4),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_4Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_4Weights A) := by
  rw [rankFourCase4_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_4Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_4Seeds one A a
    rw [vaughanLift4_4_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_4Moves (maskWeightedIntrinsic vaughanLift4_4Weights)
      vaughanLift4_4_moves_bound vaughanLift4_4Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_4Moves (maskWeightedOrdinary vaughanLift4_4Weights)
      vaughanLift4_4_moves_bound vaughanLift4_4Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase4_law
end UnionClosedBoundary
