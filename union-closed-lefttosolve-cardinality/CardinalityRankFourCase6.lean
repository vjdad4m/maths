import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_6Weights (i : Fin 6) : ℕ := if i.val=0 then 9 else if i.val=1 then 9 else if i.val=2 then 9 else if i.val=3 then 9 else if i.val=4 then 9 else 11
def vaughanLift4_6Moves : Finset ℕ := {0,30,45,46,47,
  51,53,55,57,58,
  59,60,61,62,63}
def vaughanLift4_6Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,46,30,57,
  53,45,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_6_moves_generated :
    generatedFamily vaughanLift4_6Seeds=vaughanLift4_6Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_6_moves_bound : ∀ t∈vaughanLift4_6Moves,t<2^6 := by decide
theorem vaughanLift4_6_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_6_full_move : (63:ℕ)∈vaughanLift4_6Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_6OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_6Weights (decodeSubset 6 a)

private def vaughanLift4_6OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_6OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_6OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,32),(.stable 0 45,40),(.stable 0 46,40),(.stable 0 47,76),
  (.stable 0 51,40),(.stable 0 53,40),(.stable 0 55,76),(.stable 0 57,40),
  (.stable 0 58,40),(.stable 0 59,76),(.stable 0 60,40),(.stable 0 61,76),
  (.stable 0 62,76),(.stable 1 30,60),(.upper 2,51),(.upper 4,70),
  (.upper 8,69),(.upper 12,7),(.upper 14,1),(.upper 16,67),
  (.stable 21 30,4),(.upper 24,17),(.upper 26,4),(.upper 32,14),
  (.upper 40,24),(.upper 48,18),(.join 1 32,16),(.join 2 36,15),
  (.join 2 48,10),(.join 3 12,29),(.join 3 32,11),(.join 4 50,6),
  (.join 5 24,23),(.join 5 34,6),(.join 5 38,11),(.join 6 17,17),
  (.join 6 33,23),(.join 7 16,4),(.join 8 35,7),(.join 9 18,20),
  (.join 9 34,9),(.join 9 42,11),(.join 10 17,12),(.join 10 32,15),
  (.join 10 33,13),(.join 11 20,4),(.join 12 32,4),(.join 13 14,3),
  (.join 13 16,1),(.join 16 33,4),(.join 17 18,7),(.join 17 28,4),
  (.join 18 36,13),(.join 19 20,11),(.join 20 25,4),(.join 20 32,4),
  (.join 20 34,17),(.join 22 32,4),(.join 33 36,4),(.join 33 40,4),
  (.join 40 48,4),(.present 0,580),(.present 63,112)}

private theorem vaughanLift4_6OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_6OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_6Moves vaughanLift4_6OrdinaryLeaf0Yes vaughanLift4_6OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_6OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_6OrdinaryLeaf0Rows<(2:ℤ) := by decide
private theorem vaughanLift4_6OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_6OrdinaryLeaf0Rows a=(2:ℤ)*vaughanLift4_6OrdinaryMaskScore a := by decide

private def vaughanLift4_6OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_6OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_6OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,24),(.stable 2 51,2),(.stable 2 57,6),(.stable 2 58,20),
  (.stable 4 30,16),(.stable 4 45,20),(.stable 4 46,20),(.stable 4 47,38),
  (.stable 4 53,20),(.stable 4 55,38),(.stable 4 60,20),(.stable 4 61,38),
  (.stable 4 62,38),(.upper 8,28),(.upper 12,8),(.stable 16 51,16),
  (.stable 16 57,20),(.stable 17 30,10),(.stable 24 51,18),(.upper 32,14),
  (.stable 32 51,2),(.stable 40 51,14),(.join 1 10,12),(.join 1 22,2),
  (.join 2 8,2),(.join 2 13,2),(.join 2 21,2),(.join 2 36,2),
  (.join 2 40,2),(.join 3 12,12),(.join 3 36,6),(.join 3 42,2),
  (.join 5 14,2),(.join 5 18,10),(.join 5 34,8),(.join 6 33,6),
  (.join 6 48,14),(.join 7 20,2),(.join 8 19,2),(.join 8 33,2),
  (.join 8 34,2),(.join 8 36,2),(.join 9 18,6),(.join 9 20,14),
  (.join 10 17,6),(.join 10 33,4),(.join 11 32,14),(.join 16 34,2),
  (.join 17 26,2),(.join 17 32,2),(.join 18 36,4),(.join 20 32,2),
  (.join 20 34,2),(.join 24 48,2),(.join 25 28,2),(.join 33 34,2),
  (.join 33 36,2),(.present 4,210),(.present 63,56),(.absent 0,56)}

private theorem vaughanLift4_6OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_6OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_6Moves vaughanLift4_6OrdinaryLeaf1Yes vaughanLift4_6OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_6OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_6OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_6OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_6OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_6OrdinaryMaskScore a := by decide

private def vaughanLift4_6OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_6OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_6OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,34),(.stable 1 45,4),(.stable 2 30,14),(.stable 2 45,24),
  (.stable 3 45,14),(.stable 3 51,6),(.stable 5 45,6),(.stable 5 51,5),
  (.stable 8 46,2),(.stable 8 51,18),(.stable 8 53,16),(.stable 9 53,16),
  (.stable 10 58,9),(.stable 12 53,6),(.stable 12 58,12),(.stable 14 46,2),
  (.lower 15,1),(.stable 16 46,26),(.stable 16 51,5),(.stable 16 55,1),
  (.stable 17 51,9),(.stable 17 57,9),(.stable 18 57,20),(.stable 19 53,2),
  (.stable 20 51,14),(.stable 22 30,2),(.lower 23,16),(.stable 24 57,9),
  (.stable 24 58,11),(.stable 25 57,2),(.lower 27,14),(.lower 29,10),
  (.stable 32 53,8),(.stable 32 55,4),(.stable 32 60,20),(.stable 33 53,12),
  (.stable 34 53,12),(.lower 35,2),(.stable 36 46,16),(.lower 37,2),
  (.lower 38,2),(.lower 39,20),(.stable 40 45,10),(.lower 43,20),
  (.lower 44,2),(.lower 50,2),(.join 5 10,9),(.join 6 9,4),
  (.join 6 48,16),(.join 7 8,2),(.join 10 40,2),(.join 11 26,2),
  (.join 12 21,2),(.join 13 16,2),(.join 16 33,2),(.join 16 40,2),
  (.join 17 28,2),(.join 20 32,2),(.join 20 34,4),(.join 33 40,2),
  (.present 63,56),(.absent 0,56),(.absent 4,38)}

private theorem vaughanLift4_6OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_6OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_6Moves vaughanLift4_6OrdinaryLeaf2Yes vaughanLift4_6OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_6OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_6OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_6OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_6OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_6OrdinaryMaskScore a := by decide

theorem vaughanLift4_6Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_6Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_6OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_6_full_move
    rw [vaughanLift4_6_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_6Moves vaughanLift4_6OrdinaryLeaf0Yes vaughanLift4_6OrdinaryLeaf0No
      vaughanLift4_6OrdinaryMaskScore vaughanLift4_6OrdinaryLeaf0Rows 2 sub cl stable ?_ ?_
      vaughanLift4_6OrdinaryLeaf0Valid (by decide) vaughanLift4_6OrdinaryLeaf0Offset vaughanLift4_6OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_6OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_6OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_6Moves vaughanLift4_6OrdinaryLeaf1Yes vaughanLift4_6OrdinaryLeaf1No
        vaughanLift4_6OrdinaryMaskScore vaughanLift4_6OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_6OrdinaryLeaf1Valid (by decide) vaughanLift4_6OrdinaryLeaf1Offset vaughanLift4_6OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_6OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_6OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_6Moves vaughanLift4_6OrdinaryLeaf2Yes vaughanLift4_6OrdinaryLeaf2No
        vaughanLift4_6OrdinaryMaskScore vaughanLift4_6OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_6OrdinaryLeaf2Valid (by decide) vaughanLift4_6OrdinaryLeaf2Offset vaughanLift4_6OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_6OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_6OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_6Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_6WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_6Weights (decodeSubset 6 a)

private def vaughanLift4_6WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_6WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_6WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 51,41),(.stable 0 58,11),(.stable 0 59,4),(.stable 1 30,56),
  (.stable 2 57,64),(.upper 3,41),(.stable 4 30,44),(.stable 4 45,62),
  (.stable 4 46,62),(.stable 4 47,181),(.stable 4 53,62),(.stable 4 55,181),
  (.stable 4 60,62),(.stable 4 61,181),(.stable 4 62,181),(.upper 5,48),
  (.upper 6,57),(.upper 8,85),(.stable 9 30,21),(.stable 10 58,16),
  (.upper 12,34),(.stable 16 59,64),(.upper 17,60),(.upper 20,58),
  (.upper 21,35),(.upper 24,26),(.stable 32 59,16),(.upper 34,48),
  (.upper 36,62),(.upper 40,62),(.upper 42,9),(.upper 44,21),
  (.upper 48,47),(.stable 56 51,21),(.join 1 22,14),(.join 1 50,15),
  (.join 2 52,21),(.join 3 12,9),(.join 3 24,22),(.join 3 36,6),
  (.join 5 18,30),(.join 6 35,21),(.join 7 32,14),(.join 7 37,21),
  (.join 9 18,22),(.join 9 28,35),(.join 10 33,62),(.join 11 12,35),
  (.join 13 18,26),(.join 13 24,9),(.join 14 19,35),(.join 16 38,21),
  (.join 17 40,6),(.join 17 42,12),(.join 20 34,20),(.join 22 25,21),
  (.join 24 49,21),(.join 25 32,14),(.join 26 32,35),(.join 33 50,6),
  (.join 41 48,21),(.present 4,931),(.present 63,336)}

private theorem vaughanLift4_6WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_6WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_6Moves vaughanLift4_6WeightedLeaf0Yes vaughanLift4_6WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_6WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_6WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_6WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_6WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_6WeightedMaskScore a := by decide

private def vaughanLift4_6WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_6WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_6WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 59,112),(.stable 1 30,164),(.stable 2 45,170),(.stable 3 30,70),
  (.stable 5 30,74),(.stable 5 45,82),(.stable 6 45,100),(.stable 6 51,39),
  (.stable 7 45,40),(.stable 8 51,58),(.stable 9 51,20),(.stable 9 57,124),
  (.stable 10 51,156),(.stable 12 46,124),(.stable 12 53,32),(.stable 14 45,52),
  (.stable 16 45,170),(.stable 17 30,10),(.stable 17 51,86),(.stable 17 55,58),
  (.stable 18 46,20),(.stable 21 45,4),(.stable 21 51,66),(.stable 22 30,24),
  (.stable 22 51,44),(.stable 24 45,156),(.stable 26 30,64),(.stable 28 46,70),
  (.lower 29,18),(.stable 32 53,30),(.stable 32 55,46),(.stable 32 60,82),
  (.stable 33 53,94),(.stable 34 51,38),(.stable 34 57,16),(.stable 34 58,82),
  (.stable 37 51,25),(.lower 39,53),(.stable 40 30,136),(.lower 43,40),
  (.stable 44 45,42),(.stable 48 30,136),(.stable 49 55,42),(.stable 50 53,42),
  (.stable 52 60,42),(.stable 56 58,42),(.join 1 26,6),(.join 3 20,86),
  (.join 6 37,17),(.join 7 14,18),(.join 7 36,12),(.join 8 19,70),
  (.join 8 35,42),(.join 9 18,12),(.join 11 13,70),(.join 17 22,2),
  (.join 18 36,124),(.join 20 25,70),(.join 33 38,42),(.join 41 42,42),
  (.present 63,672),(.absent 4,170)}

private theorem vaughanLift4_6WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_6WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_6Moves vaughanLift4_6WeightedLeaf1Yes vaughanLift4_6WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_6WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_6WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_6WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_6WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_6WeightedMaskScore a := by decide

theorem vaughanLift4_6Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_6Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_6WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_6_full_move
    rw [vaughanLift4_6_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_6Moves vaughanLift4_6WeightedLeaf0Yes vaughanLift4_6WeightedLeaf0No
      vaughanLift4_6WeightedMaskScore vaughanLift4_6WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_6WeightedLeaf0Valid (by decide) vaughanLift4_6WeightedLeaf0Offset vaughanLift4_6WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_6WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_6WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_6Moves vaughanLift4_6WeightedLeaf1Yes vaughanLift4_6WeightedLeaf1No
      vaughanLift4_6WeightedMaskScore vaughanLift4_6WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_6WeightedLeaf1Valid (by decide) vaughanLift4_6WeightedLeaf1Offset vaughanLift4_6WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_6WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_6WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_6Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase6_seeds :
    rankFourRootFamily (rankFourOrbitCode 6)=vaughanLift4_6Seeds := by decide

theorem rankFourCase6_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 6),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_6Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_6Weights A) := by
  rw [rankFourCase6_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_6Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_6Seeds one A a
    rw [vaughanLift4_6_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_6Moves (maskWeightedIntrinsic vaughanLift4_6Weights)
      vaughanLift4_6_moves_bound vaughanLift4_6Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_6Moves (maskWeightedOrdinary vaughanLift4_6Weights)
      vaughanLift4_6_moves_bound vaughanLift4_6Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase6_law
end UnionClosedBoundary
