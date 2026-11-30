import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_5Weights (i : Fin 6) : ℕ := if i.val=0 then 7 else if i.val=1 then 7 else if i.val=2 then 7 else if i.val=3 then 7 else if i.val=4 then 8 else 8
def vaughanLift4_5Moves : Finset ℕ := {0,30,45,51,53,
  54,55,57,58,59,
  60,61,62,63}
def vaughanLift4_5Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,30,57,
  53,45,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_5_moves_generated :
    generatedFamily vaughanLift4_5Seeds=vaughanLift4_5Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_5_moves_bound : ∀ t∈vaughanLift4_5Moves,t<2^6 := by decide
theorem vaughanLift4_5_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_5_full_move : (63:ℕ)∈vaughanLift4_5Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_5OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_5Weights (decodeSubset 6 a)

private def vaughanLift4_5OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_5OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_5OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,14),(.stable 0 45,14),(.stable 0 51,16),(.stable 0 53,16),
  (.stable 0 54,16),(.stable 0 55,30),(.stable 0 57,16),(.stable 0 58,16),
  (.stable 0 59,30),(.stable 0 60,16),(.stable 0 61,30),(.stable 0 62,30),
  (.stable 1 30,28),(.stable 2 45,20),(.upper 4,22),(.upper 8,26),
  (.upper 12,4),(.stable 14 45,2),(.upper 16,22),(.upper 20,2),
  (.upper 24,10),(.upper 32,20),(.stable 34 45,6),(.upper 36,10),
  (.upper 48,10),(.join 1 24,2),(.join 2 4,8),(.join 2 48,2),
  (.join 3 8,4),(.join 3 12,12),(.join 5 18,14),(.join 5 34,2),
  (.join 6 33,10),(.join 6 40,14),(.join 7 36,2),(.join 9 20,10),
  (.join 9 34,6),(.join 10 17,14),(.join 10 33,2),(.join 11 32,6),
  (.join 13 16,2),(.join 16 33,2),(.join 16 36,2),(.join 20 25,2),
  (.join 24 32,2),(.present 0,200),(.present 63,44)}

private theorem vaughanLift4_5OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_5OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_5Moves vaughanLift4_5OrdinaryLeaf0Yes vaughanLift4_5OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_5OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_5OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_5OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_5OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_5OrdinaryMaskScore a := by decide

private def vaughanLift4_5OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_5OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_5OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,28),(.stable 2 45,22),(.stable 4 30,14),(.stable 4 45,14),
  (.stable 4 53,16),(.stable 4 54,16),(.stable 4 55,30),(.stable 4 60,16),
  (.stable 4 61,30),(.stable 4 62,30),(.upper 8,10),(.stable 8 51,6),
  (.stable 14 45,6),(.stable 16 58,2),(.stable 16 59,24),(.upper 20,6),
  (.upper 24,4),(.stable 32 51,16),(.stable 32 57,10),(.stable 40 58,14),
  (.stable 48 57,6),(.join 1 18,2),(.join 2 8,8),(.join 3 12,12),
  (.join 3 20,4),(.join 4 48,2),(.join 5 24,8),(.join 5 34,8),
  (.join 6 8,4),(.join 6 17,8),(.join 6 33,4),(.join 7 32,2),
  (.join 8 48,2),(.join 9 18,12),(.join 9 34,4),(.join 10 33,10),
  (.join 10 36,14),(.join 11 24,2),(.join 12 17,4),(.join 13 20,2),
  (.join 16 34,2),(.join 17 48,2),(.join 19 20,2),(.present 4,138),
  (.present 63,44),(.absent 0,44)}

private theorem vaughanLift4_5OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_5OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_5Moves vaughanLift4_5OrdinaryLeaf1Yes vaughanLift4_5OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_5OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_5OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_5OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_5OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_5OrdinaryMaskScore a := by decide

private def vaughanLift4_5OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_5OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_5OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,28),(.stable 1 51,2),(.stable 2 30,14),(.stable 2 45,12),
  (.stable 2 51,2),(.stable 2 53,2),(.stable 3 53,12),(.stable 3 57,4),
  (.stable 5 51,16),(.stable 6 45,16),(.stable 8 51,14),(.stable 8 53,4),
  (.stable 8 54,10),(.stable 9 53,2),(.stable 10 58,5),(.stable 12 45,14),
  (.stable 12 53,2),(.lower 15,10),(.stable 16 45,22),(.stable 16 60,6),
  (.stable 17 53,5),(.stable 18 54,12),(.lower 23,14),(.stable 24 58,7),
  (.stable 24 60,7),(.lower 27,5),(.stable 32 30,12),(.stable 32 57,16),
  (.stable 33 51,12),(.stable 34 54,4),(.stable 34 58,4),(.stable 36 53,11),
  (.stable 36 60,3),(.lower 39,12),(.stable 40 51,12),(.lower 43,12),
  (.lower 46,12),(.stable 48 30,8),(.lower 52,2),(.join 7 34,2),
  (.join 8 48,2),(.join 9 20,14),(.join 10 13,2),(.join 10 17,9),
  (.join 11 40,2),(.join 14 34,2),(.join 18 34,2),(.join 33 48,2),
  (.present 63,44),(.absent 0,44),(.absent 4,30)}

private theorem vaughanLift4_5OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_5OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_5Moves vaughanLift4_5OrdinaryLeaf2Yes vaughanLift4_5OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_5OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_5OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_5OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_5OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_5OrdinaryMaskScore a := by decide

theorem vaughanLift4_5Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_5Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_5OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_5_full_move
    rw [vaughanLift4_5_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_5Moves vaughanLift4_5OrdinaryLeaf0Yes vaughanLift4_5OrdinaryLeaf0No
      vaughanLift4_5OrdinaryMaskScore vaughanLift4_5OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_5OrdinaryLeaf0Valid (by decide) vaughanLift4_5OrdinaryLeaf0Offset vaughanLift4_5OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_5OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_5OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_5Moves vaughanLift4_5OrdinaryLeaf1Yes vaughanLift4_5OrdinaryLeaf1No
        vaughanLift4_5OrdinaryMaskScore vaughanLift4_5OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_5OrdinaryLeaf1Valid (by decide) vaughanLift4_5OrdinaryLeaf1Offset vaughanLift4_5OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_5OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_5OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_5Moves vaughanLift4_5OrdinaryLeaf2Yes vaughanLift4_5OrdinaryLeaf2No
        vaughanLift4_5OrdinaryMaskScore vaughanLift4_5OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_5OrdinaryLeaf2Valid (by decide) vaughanLift4_5OrdinaryLeaf2Offset vaughanLift4_5OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_5OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_5OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_5Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_5WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_5Weights (decodeSubset 6 a)

private def vaughanLift4_5WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_5WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_5WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 59,44),(.stable 1 30,45),(.upper 2,33),(.stable 4 30,41),
  (.stable 4 45,41),(.stable 4 53,50),(.stable 4 54,50),(.stable 4 55,143),
  (.stable 4 60,50),(.stable 4 61,143),(.stable 4 62,143),(.upper 5,17),
  (.stable 5 30,23),(.upper 6,32),(.upper 8,30),(.stable 10 45,43),
  (.upper 12,28),(.upper 16,14),(.stable 16 51,50),(.upper 17,9),
  (.upper 18,57),(.upper 20,57),(.upper 24,28),(.upper 32,2),
  (.stable 32 58,20),(.stable 32 59,42),(.upper 33,38),(.upper 34,16),
  (.stable 40 51,57),(.upper 44,1),(.upper 48,17),(.stable 49 57,15),
  (.upper 52,15),(.join 1 26,22),(.join 2 44,19),(.join 2 56,15),
  (.join 3 12,3),(.join 3 13,29),(.join 3 36,28),(.join 3 44,2),
  (.join 4 19,19),(.join 4 35,13),(.join 5 28,22),(.join 6 21,22),
  (.join 6 41,8),(.join 7 24,29),(.join 8 38,22),(.join 8 50,15),
  (.join 9 34,41),(.join 9 48,21),(.join 10 17,19),(.join 11 36,29),
  (.join 12 17,19),(.join 12 19,3),(.join 12 35,9),(.join 14 17,10),
  (.join 14 33,19),(.join 22 25,22),(.join 37 42,22),(.join 41 48,14),
  (.present 4,626),(.present 63,264)}

private theorem vaughanLift4_5WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_5WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_5Moves vaughanLift4_5WeightedLeaf0Yes vaughanLift4_5WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_5WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_5WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_5WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_5WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_5WeightedMaskScore a := by decide

private def vaughanLift4_5WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_5WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_5WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,38),(.stable 0 45,50),(.stable 1 30,134),(.stable 2 45,134),
  (.stable 3 30,119),(.stable 5 51,124),(.stable 6 45,23),(.stable 7 45,52),
  (.stable 8 51,134),(.stable 9 30,11),(.stable 9 51,25),(.stable 10 45,55),
  (.stable 10 51,69),(.stable 11 51,58),(.stable 12 53,54),(.stable 12 60,70),
  (.stable 13 53,24),(.stable 16 45,41),(.stable 16 55,37),(.stable 16 58,50),
  (.stable 17 45,101),(.stable 18 51,70),(.stable 18 58,6),(.stable 20 53,64),
  (.stable 22 30,44),(.lower 23,25),(.stable 24 57,100),(.lower 29,18),
  (.stable 32 30,66),(.stable 32 54,62),(.stable 33 54,114),(.stable 34 30,70),
  (.stable 35 53,11),(.stable 36 54,38),(.stable 37 53,6),(.stable 40 30,82),
  (.stable 40 45,32),(.stable 42 58,44),(.lower 43,38),(.stable 48 30,68),
  (.stable 48 45,36),(.stable 49 45,30),(.stable 50 51,30),(.stable 52 53,30),
  (.stable 56 60,30),(.join 3 36,5),(.join 6 9,44),(.join 6 17,13),
  (.join 6 44,44),(.join 7 38,6),(.join 9 26,44),(.join 13 14,20),
  (.join 13 24,14),(.join 14 36,38),(.join 18 25,38),(.join 19 20,44),
  (.join 20 25,6),(.join 21 28,44),(.join 34 41,44),(.join 35 36,33),
  (.join 37 38,38),(.present 63,528),(.absent 4,134)}

private theorem vaughanLift4_5WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_5WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_5Moves vaughanLift4_5WeightedLeaf1Yes vaughanLift4_5WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_5WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_5WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_5WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_5WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_5WeightedMaskScore a := by decide

theorem vaughanLift4_5Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_5Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_5WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_5_full_move
    rw [vaughanLift4_5_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_5Moves vaughanLift4_5WeightedLeaf0Yes vaughanLift4_5WeightedLeaf0No
      vaughanLift4_5WeightedMaskScore vaughanLift4_5WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_5WeightedLeaf0Valid (by decide) vaughanLift4_5WeightedLeaf0Offset vaughanLift4_5WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_5WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_5WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_5Moves vaughanLift4_5WeightedLeaf1Yes vaughanLift4_5WeightedLeaf1No
      vaughanLift4_5WeightedMaskScore vaughanLift4_5WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_5WeightedLeaf1Valid (by decide) vaughanLift4_5WeightedLeaf1Offset vaughanLift4_5WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_5WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_5WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_5Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase5_seeds :
    rankFourRootFamily (rankFourOrbitCode 5)=vaughanLift4_5Seeds := by decide

theorem rankFourCase5_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 5),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_5Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_5Weights A) := by
  rw [rankFourCase5_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_5Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_5Seeds one A a
    rw [vaughanLift4_5_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_5Moves (maskWeightedIntrinsic vaughanLift4_5Weights)
      vaughanLift4_5_moves_bound vaughanLift4_5Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_5Moves (maskWeightedOrdinary vaughanLift4_5Weights)
      vaughanLift4_5_moves_bound vaughanLift4_5Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase5_law
end UnionClosedBoundary
