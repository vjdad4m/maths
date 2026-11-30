import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_3Weights (i : Fin 6) : ℕ := if i.val=0 then 11 else if i.val=1 then 11 else if i.val=2 then 11 else if i.val=3 then 12 else if i.val=4 then 11 else 16
def vaughanLift4_3Moves : Finset ℕ := {0,30,45,46,47,
  51,54,55,57,58,
  59,60,61,62,63}
def vaughanLift4_3Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,46,30,
  57,45,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_3_moves_generated :
    generatedFamily vaughanLift4_3Seeds=vaughanLift4_3Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_3_moves_bound : ∀ t∈vaughanLift4_3Moves,t<2^6 := by decide
theorem vaughanLift4_3_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_3_full_move : (63:ℕ)∈vaughanLift4_3Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_3OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_3Weights (decodeSubset 6 a)

private def vaughanLift4_3OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_3OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_3OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,18),(.stable 0 45,28),(.stable 0 46,28),(.stable 0 47,50),
  (.stable 0 51,26),(.stable 0 54,26),(.stable 0 55,48),(.stable 0 57,28),
  (.stable 0 58,28),(.stable 0 59,50),(.stable 0 60,28),(.stable 0 61,50),
  (.stable 0 62,50),(.stable 1 30,12),(.upper 2,48),(.upper 4,46),
  (.upper 6,6),(.upper 8,48),(.upper 10,2),(.upper 16,42),
  (.upper 18,4),(.stable 21 30,10),(.upper 22,4),(.upper 24,4),
  (.join 1 36,4),(.join 1 38,18),(.join 1 40,16),(.join 2 36,2),
  (.join 3 12,18),(.join 3 20,6),(.join 3 32,4),(.join 4 48,4),
  (.join 5 6,2),(.join 5 24,16),(.join 5 26,2),(.join 5 34,8),
  (.join 6 32,20),(.join 7 16,8),(.join 9 18,16),(.join 9 34,10),
  (.join 10 32,6),(.join 10 33,8),(.join 10 41,10),(.join 11 20,4),
  (.join 12 25,2),(.join 12 32,6),(.join 13 18,4),(.join 14 17,4),
  (.join 17 20,8),(.join 17 32,4),(.join 17 36,12),(.join 18 48,4),
  (.join 19 22,2),(.join 19 28,4),(.join 20 33,10),(.join 21 48,4),
  (.join 24 48,6),(.join 25 26,2),(.present 0,386),(.present 63,72)}

private theorem vaughanLift4_3OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_3OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf0Yes vaughanLift4_3OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_3OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_3OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_3OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_3OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_3OrdinaryMaskScore a := by decide

private def vaughanLift4_3OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_3OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_3OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,34),(.stable 2 57,26),(.stable 2 58,16),(.stable 4 30,18),
  (.stable 4 45,28),(.stable 4 46,28),(.stable 4 47,50),(.stable 4 54,26),
  (.stable 4 55,48),(.stable 4 60,28),(.stable 4 61,50),(.stable 4 62,50),
  (.upper 6,8),(.stable 8 57,22),(.stable 8 58,12),(.upper 16,6),
  (.stable 16 51,26),(.stable 16 57,6),(.upper 18,16),(.upper 20,14),
  (.stable 24 51,24),(.join 1 34,4),(.join 1 40,12),(.join 2 13,4),
  (.join 2 36,4),(.join 3 8,6),(.join 3 12,14),(.join 3 36,8),
  (.join 4 48,4),(.join 5 32,12),(.join 5 34,4),(.join 5 48,12),
  (.join 6 17,12),(.join 6 37,8),(.join 7 34,6),(.join 8 33,2),
  (.join 8 36,6),(.join 9 10,10),(.join 9 18,12),(.join 9 20,2),
  (.join 9 22,2),(.join 10 19,2),(.join 10 32,6),(.join 10 41,8),
  (.join 11 32,20),(.join 12 17,12),(.join 14 17,4),(.join 16 33,4),
  (.join 16 34,4),(.join 16 40,4),(.join 19 26,4),(.join 20 33,12),
  (.join 21 22,4),(.join 21 32,2),(.join 24 48,2),(.join 25 28,4),
  (.present 4,280),(.present 63,72),(.absent 0,72)}

private theorem vaughanLift4_3OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_3OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf1Yes vaughanLift4_3OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_3OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_3OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_3OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_3OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_3OrdinaryMaskScore a := by decide

private def vaughanLift4_3OrdinaryLeaf2Yes : Finset ℕ := {63,2}
private def vaughanLift4_3OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_3OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,40),(.stable 2 30,18),(.stable 2 46,28),(.stable 2 47,50),
  (.stable 2 51,26),(.stable 2 54,26),(.stable 2 55,48),(.stable 2 58,28),
  (.stable 2 59,50),(.stable 2 62,50),(.stable 8 45,16),(.stable 8 61,32),
  (.stable 12 45,12),(.upper 14,4),(.stable 16 57,28),(.stable 16 60,14),
  (.upper 18,22),(.stable 20 45,14),(.stable 20 60,2),(.stable 24 60,12),
  (.stable 28 45,4),(.join 1 6,4),(.join 1 36,6),(.join 2 33,4),
  (.join 2 37,2),(.join 3 20,6),(.join 3 22,6),(.join 3 40,16),
  (.join 5 10,16),(.join 5 48,12),(.join 6 9,2),(.join 6 17,4),
  (.join 6 32,4),(.join 6 33,14),(.join 7 32,10),(.join 9 20,6),
  (.join 9 32,6),(.join 9 34,12),(.join 10 25,4),(.join 10 34,6),
  (.join 11 18,2),(.join 11 24,2),(.join 12 17,8),(.join 12 32,6),
  (.join 13 16,4),(.join 16 36,4),(.join 17 26,4),(.join 17 32,4),
  (.join 17 36,8),(.join 18 32,4),(.join 19 24,6),(.join 21 48,6),
  (.join 24 32,6),(.present 2,280),(.present 63,72),(.absent 0,72),
  (.absent 4,50)}

private theorem vaughanLift4_3OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_3OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf2Yes vaughanLift4_3OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_3OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_3OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_3OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_3OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_3OrdinaryMaskScore a := by decide

private def vaughanLift4_3OrdinaryLeaf3Yes : Finset ℕ := {63}
private def vaughanLift4_3OrdinaryLeaf3No : Finset ℕ := {0,4,2}
private def vaughanLift4_3OrdinaryLeaf3Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,80),(.stable 3 54,37),(.stable 5 45,48),(.stable 6 45,47),
  (.stable 7 51,12),(.stable 8 45,8),(.stable 8 46,56),(.stable 8 47,2),
  (.stable 8 60,29),(.stable 9 46,43),(.stable 10 51,52),(.stable 11 51,8),
  (.stable 13 46,8),(.stable 16 30,36),(.stable 16 54,8),(.stable 16 58,56),
  (.stable 17 51,16),(.stable 17 57,19),(.stable 18 46,24),(.stable 18 57,32),
  (.stable 19 54,11),(.stable 20 45,56),(.lower 23,20),(.stable 24 45,44),
  (.stable 24 51,8),(.lower 27,27),(.stable 28 46,8),(.lower 29,3),
  (.stable 32 30,32),(.stable 32 54,35),(.stable 32 57,5),(.stable 33 51,36),
  (.stable 34 55,36),(.lower 35,8),(.stable 36 54,9),(.stable 36 60,27),
  (.lower 38,8),(.lower 39,52),(.stable 40 57,32),(.lower 41,12),
  (.lower 42,12),(.lower 43,56),(.lower 44,12),(.stable 48 30,36),
  (.lower 49,8),(.lower 50,8),(.lower 52,8),(.lower 53,52),
  (.lower 56,12),(.join 1 14,8),(.join 1 22,12),(.join 3 12,19),
  (.join 5 32,8),(.join 6 9,9),(.join 8 19,1),(.join 12 17,21),
  (.join 12 21,12),(.join 25 26,8),(.present 63,144),(.absent 0,144),
  (.absent 2,100),(.absent 4,100)}

private theorem vaughanLift4_3OrdinaryLeaf3Valid :
    ∀ e∈vaughanLift4_3OrdinaryLeaf3Rows,validMaskRow (range 64) vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf3Yes vaughanLift4_3OrdinaryLeaf3No e.1=true := by decide
private theorem vaughanLift4_3OrdinaryLeaf3Offset : maskCertificateOffset vaughanLift4_3OrdinaryLeaf3Rows<(2:ℤ) := by decide
private theorem vaughanLift4_3OrdinaryLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_3OrdinaryLeaf3Rows a=(2:ℤ)*vaughanLift4_3OrdinaryMaskScore a := by decide

theorem vaughanLift4_3Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_3Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_3OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_3_full_move
    rw [vaughanLift4_3_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf0Yes vaughanLift4_3OrdinaryLeaf0No
      vaughanLift4_3OrdinaryMaskScore vaughanLift4_3OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_3OrdinaryLeaf0Valid (by decide) vaughanLift4_3OrdinaryLeaf0Offset vaughanLift4_3OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_3OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_3OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf1Yes vaughanLift4_3OrdinaryLeaf1No
        vaughanLift4_3OrdinaryMaskScore vaughanLift4_3OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_3OrdinaryLeaf1Valid (by decide) vaughanLift4_3OrdinaryLeaf1Offset vaughanLift4_3OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_3OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_3OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · by_cases h2 : 2∈S
      · refine linear_mask_certificate (range 64) S vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf2Yes vaughanLift4_3OrdinaryLeaf2No
          vaughanLift4_3OrdinaryMaskScore vaughanLift4_3OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
          vaughanLift4_3OrdinaryLeaf2Valid (by decide) vaughanLift4_3OrdinaryLeaf2Offset vaughanLift4_3OrdinaryLeaf2Coeff
        · intro a ha
          simp only [vaughanLift4_3OrdinaryLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h2
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_3OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h0 aS
          · exact h1 aS
      · refine linear_mask_certificate (range 64) S vaughanLift4_3Moves vaughanLift4_3OrdinaryLeaf3Yes vaughanLift4_3OrdinaryLeaf3No
          vaughanLift4_3OrdinaryMaskScore vaughanLift4_3OrdinaryLeaf3Rows 2 sub cl stable ?_ ?_
          vaughanLift4_3OrdinaryLeaf3Valid (by decide) vaughanLift4_3OrdinaryLeaf3Offset vaughanLift4_3OrdinaryLeaf3Coeff
        · intro a ha
          simp only [vaughanLift4_3OrdinaryLeaf3Yes,mem_singleton] at ha
          subst a
          exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_3OrdinaryLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h0 aS
          · exact h1 aS
          · exact h2 aS

#print axioms vaughanLift4_3Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_3WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_3Weights (decodeSubset 6 a)

private def vaughanLift4_3WeightedLeaf0Yes : Finset ℕ := {63}
private def vaughanLift4_3WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_3WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 45,72),(.stable 1 46,111),(.stable 2 45,74),(.stable 3 30,44),
  (.stable 4 46,57),(.stable 4 47,54),(.stable 5 51,61),(.stable 6 46,28),
  (.stable 6 51,42),(.stable 7 51,57),(.stable 8 45,3),(.stable 8 51,11),
  (.stable 8 57,73),(.stable 8 60,21),(.stable 9 51,31),(.stable 10 51,101),
  (.stable 12 54,55),(.stable 12 57,46),(.stable 13 30,50),(.stable 14 46,5),
  (.stable 16 45,42),(.stable 16 54,69),(.stable 17 45,70),(.stable 18 51,81),
  (.stable 19 30,33),(.stable 19 54,4),(.stable 20 60,25),(.stable 21 30,57),
  (.stable 22 30,45),(.stable 22 54,3),(.stable 24 45,51),(.stable 24 51,50),
  (.stable 25 45,30),(.stable 26 46,41),(.stable 26 58,9),(.stable 28 46,5),
  (.stable 32 30,87),(.stable 34 57,31),(.stable 36 60,22),(.stable 38 51,22),
  (.stable 40 30,51),(.stable 42 51,15),(.stable 44 45,15),(.stable 48 58,81),
  (.stable 49 54,20),(.stable 49 57,2),(.stable 50 55,22),(.stable 52 60,22),
  (.stable 56 57,15),(.join 2 37,22),(.join 2 41,15),(.join 3 36,59),
  (.join 3 40,3),(.join 5 28,45),(.join 6 17,36),(.join 9 14,45),
  (.join 9 18,25),(.join 11 34,50),(.join 19 25,20),(.join 20 33,81),
  (.join 22 32,9),(.join 35 40,22),(.present 63,432)}

private theorem vaughanLift4_3WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_3WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_3Moves vaughanLift4_3WeightedLeaf0Yes vaughanLift4_3WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_3WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_3WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_3WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_3WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_3WeightedMaskScore a := by decide

theorem vaughanLift4_3Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_3Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_3WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_3_full_move
    rw [vaughanLift4_3_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 64) S vaughanLift4_3Moves vaughanLift4_3WeightedLeaf0Yes vaughanLift4_3WeightedLeaf0No
    vaughanLift4_3WeightedMaskScore vaughanLift4_3WeightedLeaf0Rows 1 sub cl stable ?_ ?_
    vaughanLift4_3WeightedLeaf0Valid (by decide) vaughanLift4_3WeightedLeaf0Offset vaughanLift4_3WeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanLift4_3WeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanLift4_3WeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanLift4_3Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase3_seeds :
    rankFourRootFamily (rankFourOrbitCode 3)=vaughanLift4_3Seeds := by decide

theorem rankFourCase3_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 3),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_3Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_3Weights A) := by
  rw [rankFourCase3_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_3Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_3Seeds one A a
    rw [vaughanLift4_3_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_3Moves (maskWeightedIntrinsic vaughanLift4_3Weights)
      vaughanLift4_3_moves_bound vaughanLift4_3Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_3Moves (maskWeightedOrdinary vaughanLift4_3Weights)
      vaughanLift4_3_moves_bound vaughanLift4_3Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase3_law
end UnionClosedBoundary
