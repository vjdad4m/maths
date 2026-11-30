import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_7Weights (i : Fin 6) : ℕ := if i.val=0 then 9 else if i.val=1 then 9 else if i.val=2 then 9 else if i.val=3 then 9 else if i.val=4 then 9 else 11
def vaughanLift4_7Moves : Finset ℕ := {0,30,45,46,47,
  51,53,54,55,57,
  58,59,61,62,63}
def vaughanLift4_7Seeds : Finset (Finset (Fin 6)) :=
  ({58,54,46,30,57,
  53,45,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_7_moves_generated :
    generatedFamily vaughanLift4_7Seeds=vaughanLift4_7Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_7_moves_bound : ∀ t∈vaughanLift4_7Moves,t<2^6 := by decide
theorem vaughanLift4_7_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_7_full_move : (63:ℕ)∈vaughanLift4_7Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_7OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_7Weights (decodeSubset 6 a)

private def vaughanLift4_7OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_7OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_7OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,16),(.stable 0 45,20),(.stable 0 46,20),(.stable 0 47,38),
  (.stable 0 51,20),(.stable 0 53,20),(.stable 0 54,20),(.stable 0 55,38),
  (.stable 0 57,20),(.stable 0 58,20),(.stable 0 59,38),(.stable 0 61,38),
  (.stable 0 62,38),(.stable 1 30,30),(.upper 2,28),(.upper 4,36),
  (.upper 6,6),(.upper 8,38),(.upper 16,36),(.upper 18,10),
  (.stable 21 30,2),(.upper 24,6),(.upper 32,22),(.upper 48,8),
  (.join 1 2,8),(.join 2 48,2),(.join 3 12,14),(.join 3 32,2),
  (.join 3 40,12),(.join 4 34,2),(.join 5 18,8),(.join 5 32,2),
  (.join 5 34,10),(.join 6 17,4),(.join 6 33,10),(.join 7 16,2),
  (.join 9 14,2),(.join 9 20,14),(.join 9 32,2),(.join 9 34,2),
  (.join 10 17,14),(.join 10 33,6),(.join 11 18,2),(.join 12 36,2),
  (.join 12 48,4),(.join 13 20,2),(.join 17 32,2),(.join 19 22,2),
  (.join 20 25,2),(.join 20 32,2),(.join 24 36,14),(.join 26 29,2),
  (.join 28 32,2),(.join 34 40,2),(.join 40 48,2),(.present 0,290),
  (.present 63,56)}

private theorem vaughanLift4_7OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_7OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_7Moves vaughanLift4_7OrdinaryLeaf0Yes vaughanLift4_7OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_7OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_7OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_7OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_7OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_7OrdinaryMaskScore a := by decide

private def vaughanLift4_7OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_7OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_7OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,30),(.stable 2 51,16),(.stable 2 57,4),(.stable 2 58,12),
  (.stable 4 30,16),(.stable 4 45,20),(.stable 4 46,20),(.stable 4 47,38),
  (.stable 4 53,20),(.stable 4 54,20),(.stable 4 55,38),(.stable 4 61,38),
  (.stable 4 62,38),(.stable 5 30,4),(.upper 6,14),(.stable 8 57,8),
  (.upper 16,22),(.stable 16 51,2),(.stable 16 57,12),(.upper 20,6),
  (.stable 24 51,20),(.stable 32 51,2),(.upper 36,4),(.stable 40 51,14),
  (.stable 48 58,4),(.join 1 22,2),(.join 1 32,6),(.join 2 21,2),
  (.join 2 36,2),(.join 2 48,2),(.join 3 12,14),(.join 3 36,6),
  (.join 4 19,2),(.join 4 25,16),(.join 5 18,4),(.join 5 34,12),
  (.join 6 17,6),(.join 7 32,2),(.join 8 17,14),(.join 8 20,14),
  (.join 8 48,2),(.join 9 18,16),(.join 9 32,2),(.join 9 34,2),
  (.join 10 32,2),(.join 10 33,16),(.join 10 48,2),(.join 11 40,2),
  (.join 12 32,2),(.join 12 48,4),(.join 13 14,2),(.join 16 33,2),
  (.join 26 32,2),(.join 28 32,16),(.join 33 34,2),(.join 33 36,2),
  (.join 36 48,2),(.present 4,228),(.present 63,56),(.absent 0,56)}

private theorem vaughanLift4_7OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_7OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_7Moves vaughanLift4_7OrdinaryLeaf1Yes vaughanLift4_7OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_7OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_7OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_7OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_7OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_7OrdinaryMaskScore a := by decide

private def vaughanLift4_7OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_7OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_7OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,34),(.stable 1 45,4),(.stable 2 30,14),(.stable 2 45,24),
  (.stable 3 45,14),(.stable 3 51,6),(.stable 5 45,16),(.stable 5 51,1),
  (.stable 5 57,2),(.stable 6 51,11),(.stable 8 46,2),(.stable 8 51,36),
  (.stable 10 54,20),(.stable 12 54,18),(.stable 13 53,2),(.stable 14 46,2),
  (.lower 15,9),(.stable 16 53,6),(.stable 16 55,26),(.stable 17 57,18),
  (.stable 18 54,4),(.stable 18 58,2),(.stable 20 45,2),(.stable 22 30,2),
  (.lower 23,11),(.stable 24 57,2),(.stable 24 58,18),(.stable 25 51,2),
  (.lower 27,1),(.lower 29,12),(.stable 32 61,32),(.stable 33 53,14),
  (.stable 34 51,14),(.lower 35,2),(.stable 36 46,16),(.lower 37,2),
  (.lower 38,2),(.lower 39,20),(.lower 41,2),(.lower 42,2),
  (.lower 43,20),(.lower 44,2),(.stable 48 54,16),(.lower 60,6),
  (.join 5 18,1),(.join 6 9,7),(.join 6 19,2),(.join 7 20,2),
  (.join 9 18,13),(.join 11 26,2),(.join 12 21,2),(.join 16 33,2),
  (.join 16 34,2),(.join 16 40,2),(.join 17 28,2),(.join 20 32,2),
  (.join 20 40,14),(.present 63,56),(.absent 0,56),(.absent 4,38)}

private theorem vaughanLift4_7OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_7OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_7Moves vaughanLift4_7OrdinaryLeaf2Yes vaughanLift4_7OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_7OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_7OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_7OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_7OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_7OrdinaryMaskScore a := by decide

theorem vaughanLift4_7Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_7Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_7OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_7_full_move
    rw [vaughanLift4_7_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_7Moves vaughanLift4_7OrdinaryLeaf0Yes vaughanLift4_7OrdinaryLeaf0No
      vaughanLift4_7OrdinaryMaskScore vaughanLift4_7OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_7OrdinaryLeaf0Valid (by decide) vaughanLift4_7OrdinaryLeaf0Offset vaughanLift4_7OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_7OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_7OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_7Moves vaughanLift4_7OrdinaryLeaf1Yes vaughanLift4_7OrdinaryLeaf1No
        vaughanLift4_7OrdinaryMaskScore vaughanLift4_7OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_7OrdinaryLeaf1Valid (by decide) vaughanLift4_7OrdinaryLeaf1Offset vaughanLift4_7OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_7OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_7OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_7Moves vaughanLift4_7OrdinaryLeaf2Yes vaughanLift4_7OrdinaryLeaf2No
        vaughanLift4_7OrdinaryMaskScore vaughanLift4_7OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_7OrdinaryLeaf2Valid (by decide) vaughanLift4_7OrdinaryLeaf2Offset vaughanLift4_7OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_7OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_7OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_7Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_7WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_7Weights (decodeSubset 6 a)

private def vaughanLift4_7WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_7WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_7WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 58,56),(.stable 1 30,29),(.upper 2,37),(.stable 2 57,36),
  (.stable 4 30,44),(.stable 4 45,62),(.stable 4 46,62),(.stable 4 47,181),
  (.stable 4 53,62),(.stable 4 54,62),(.stable 4 55,181),(.stable 4 61,181),
  (.stable 4 62,181),(.upper 5,34),(.upper 6,69),(.upper 8,43),
  (.stable 8 57,13),(.stable 8 58,6),(.stable 9 51,9),(.upper 10,8),
  (.upper 12,8),(.upper 13,35),(.upper 14,35),(.upper 16,57),
  (.upper 17,61),(.stable 17 30,8),(.upper 18,78),(.upper 20,78),
  (.upper 24,16),(.upper 32,79),(.stable 33 58,68),(.stable 34 51,41),
  (.upper 37,21),(.stable 40 51,47),(.upper 48,47),(.upper 52,7),
  (.stable 56 57,21),(.join 1 26,35),(.join 1 38,21),(.join 2 41,12),
  (.join 3 22,35),(.join 3 36,41),(.join 3 41,2),(.join 5 10,44),
  (.join 6 21,9),(.join 7 24,35),(.join 8 21,9),(.join 8 52,14),
  (.join 9 34,27),(.join 9 42,21),(.join 9 50,21),(.join 10 17,9),
  (.join 10 21,17),(.join 11 28,35),(.join 12 19,35),(.join 12 25,35),
  (.join 16 35,21),(.join 16 41,7),(.join 24 36,27),(.join 40 49,21),
  (.join 44 48,21),(.present 4,931),(.present 63,336)}

private theorem vaughanLift4_7WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_7WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_7Moves vaughanLift4_7WeightedLeaf0Yes vaughanLift4_7WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_7WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_7WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_7WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_7WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_7WeightedMaskScore a := by decide

private def vaughanLift4_7WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_7WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_7WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 58,112),(.stable 1 30,152),(.stable 2 45,104),(.stable 3 30,134),
  (.stable 5 30,32),(.stable 5 45,124),(.stable 6 51,52),(.stable 6 58,74),
  (.stable 9 46,156),(.stable 10 45,86),(.stable 10 46,54),(.stable 10 51,16),
  (.stable 11 51,70),(.stable 12 53,156),(.stable 13 46,16),(.stable 14 46,70),
  (.stable 16 45,94),(.stable 16 57,52),(.stable 17 53,124),(.stable 17 54,32),
  (.stable 18 51,124),(.stable 18 53,32),(.stable 21 51,4),(.stable 22 46,57),
  (.stable 24 30,36),(.stable 24 51,120),(.stable 25 51,6),(.stable 26 30,52),
  (.stable 28 45,70),(.stable 32 55,158),(.stable 33 57,72),(.stable 33 58,24),
  (.stable 34 57,52),(.stable 36 51,42),(.stable 36 54,82),(.stable 38 54,42),
  (.lower 39,70),(.stable 40 30,95),(.stable 42 51,2),(.stable 48 30,136),
  (.stable 49 54,42),(.stable 50 57,42),(.stable 52 45,42),(.stable 56 51,30),
  (.stable 56 58,12),(.lower 60,41),(.join 1 26,18),(.join 2 21,66),
  (.join 3 20,9),(.join 3 22,13),(.join 6 13,30),(.join 7 8,58),
  (.join 7 36,12),(.join 8 19,70),(.join 8 35,42),(.join 13 16,24),
  (.join 20 25,64),(.join 20 40,41),(.join 20 44,42),(.join 33 42,40),
  (.join 34 37,42),(.join 34 41,42),(.present 63,672),(.absent 4,170)}

private theorem vaughanLift4_7WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_7WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_7Moves vaughanLift4_7WeightedLeaf1Yes vaughanLift4_7WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_7WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_7WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_7WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_7WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_7WeightedMaskScore a := by decide

theorem vaughanLift4_7Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_7Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_7WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_7_full_move
    rw [vaughanLift4_7_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_7Moves vaughanLift4_7WeightedLeaf0Yes vaughanLift4_7WeightedLeaf0No
      vaughanLift4_7WeightedMaskScore vaughanLift4_7WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_7WeightedLeaf0Valid (by decide) vaughanLift4_7WeightedLeaf0Offset vaughanLift4_7WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_7WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_7WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_7Moves vaughanLift4_7WeightedLeaf1Yes vaughanLift4_7WeightedLeaf1No
      vaughanLift4_7WeightedMaskScore vaughanLift4_7WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_7WeightedLeaf1Valid (by decide) vaughanLift4_7WeightedLeaf1Offset vaughanLift4_7WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_7WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_7WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_7Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase7_seeds :
    rankFourRootFamily (rankFourOrbitCode 7)=vaughanLift4_7Seeds := by decide

theorem rankFourCase7_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 7),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_7Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_7Weights A) := by
  rw [rankFourCase7_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_7Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_7Seeds one A a
    rw [vaughanLift4_7_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_7Moves (maskWeightedIntrinsic vaughanLift4_7Weights)
      vaughanLift4_7_moves_bound vaughanLift4_7Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_7Moves (maskWeightedOrdinary vaughanLift4_7Weights)
      vaughanLift4_7_moves_bound vaughanLift4_7Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase7_law
end UnionClosedBoundary
