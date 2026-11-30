import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_0Weights (i : Fin 6) : ℕ := if i.val=0 then 11 else if i.val=1 then 11 else if i.val=2 then 12 else if i.val=3 then 11 else if i.val=4 then 11 else 16
def vaughanLift4_0Moves : Finset ℕ := {0,30,45,46,47,
  53,54,55,57,58,
  59,60,61,62,63}
def vaughanLift4_0Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,46,30,
  57,53,45}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_0_moves_generated :
    generatedFamily vaughanLift4_0Seeds=vaughanLift4_0Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_0_moves_bound : ∀ t∈vaughanLift4_0Moves,t<2^6 := by decide
theorem vaughanLift4_0_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_0_full_move : (63:ℕ)∈vaughanLift4_0Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_0OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_0Weights (decodeSubset 6 a)

private def vaughanLift4_0OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_0OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_0OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,18),(.stable 0 45,28),(.stable 0 46,28),(.stable 0 47,50),
  (.stable 0 53,28),(.stable 0 54,28),(.stable 0 55,50),(.stable 0 57,26),
  (.stable 0 58,26),(.stable 0 59,48),(.stable 0 60,28),(.stable 0 61,50),
  (.stable 0 62,50),(.stable 1 30,26),(.upper 2,13),(.upper 4,39),
  (.upper 6,7),(.upper 8,50),(.upper 10,18),(.upper 12,2),
  (.upper 14,4),(.upper 16,45),(.upper 20,2),(.stable 21 30,4),
  (.upper 24,16),(.upper 26,2),(.join 1 36,3),(.join 1 40,12),
  (.join 1 48,9),(.join 2 33,7),(.join 2 36,13),(.join 2 41,8),
  (.join 2 48,9),(.join 3 12,18),(.join 3 20,10),(.join 4 33,3),
  (.join 4 40,6),(.join 5 24,8),(.join 5 38,18),(.join 6 32,11),
  (.join 6 33,8),(.join 7 16,2),(.join 7 32,2),(.join 9 18,10),
  (.join 9 34,18),(.join 10 17,6),(.join 10 32,4),(.join 11 20,6),
  (.join 12 25,6),(.join 13 26,4),(.join 16 35,3),(.join 17 28,4),
  (.join 17 32,13),(.join 17 50,5),(.join 18 49,18),(.join 19 20,2),
  (.join 19 22,4),(.join 20 32,6),(.join 24 32,4),(.present 0,386),
  (.present 63,72)}

private theorem vaughanLift4_0OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_0OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf0Yes vaughanLift4_0OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_0OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_0OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_0OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_0OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_0OrdinaryMaskScore a := by decide

private def vaughanLift4_0OrdinaryLeaf1Yes : Finset ℕ := {63,2}
private def vaughanLift4_0OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_0OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,36),(.stable 2 30,18),(.stable 2 46,28),(.stable 2 47,50),
  (.stable 2 54,28),(.stable 2 55,50),(.stable 2 58,26),(.stable 2 59,48),
  (.stable 2 62,50),(.stable 4 53,28),(.stable 4 57,20),(.stable 8 45,14),
  (.stable 8 53,10),(.stable 8 57,26),(.upper 10,4),(.stable 12 45,14),
  (.stable 16 45,18),(.stable 16 60,28),(.upper 20,10),(.stable 20 45,2),
  (.upper 24,20),(.upper 26,6),(.join 1 6,10),(.join 1 24,2),
  (.join 1 34,2),(.join 2 33,2),(.join 2 48,6),(.join 3 36,16),
  (.join 3 40,10),(.join 3 48,2),(.join 5 10,2),(.join 5 18,12),
  (.join 5 24,6),(.join 5 32,6),(.join 6 9,4),(.join 6 17,6),
  (.join 6 32,6),(.join 7 10,2),(.join 7 32,12),(.join 9 18,16),
  (.join 9 22,4),(.join 9 40,4),(.join 10 32,4),(.join 10 33,16),
  (.join 11 12,6),(.join 12 32,6),(.join 13 14,4),(.join 16 40,4),
  (.join 17 34,16),(.join 17 48,4),(.join 17 50,2),(.join 19 48,6),
  (.join 20 25,8),(.join 20 32,6),(.join 21 28,4),(.present 2,256),
  (.present 63,72),(.absent 0,72)}

private theorem vaughanLift4_0OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_0OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf1Yes vaughanLift4_0OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_0OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_0OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_0OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_0OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_0OrdinaryMaskScore a := by decide

private def vaughanLift4_0OrdinaryLeaf2Yes : Finset ℕ := {63,1}
private def vaughanLift4_0OrdinaryLeaf2No : Finset ℕ := {0,2}
private def vaughanLift4_0OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,40),(.stable 1 45,28),(.stable 1 47,50),(.stable 1 53,28),
  (.stable 1 55,50),(.stable 1 57,26),(.stable 1 59,48),(.stable 1 61,50),
  (.stable 4 30,18),(.stable 4 54,12),(.stable 4 58,8),(.stable 4 60,10),
  (.stable 6 54,2),(.stable 8 46,28),(.stable 8 60,18),(.upper 9,14),
  (.stable 12 54,10),(.upper 13,4),(.stable 16 54,14),(.stable 16 58,26),
  (.upper 17,20),(.stable 18 46,6),(.stable 20 46,8),(.stable 24 46,18),
  (.join 1 14,4),(.join 1 18,12),(.join 1 22,4),(.join 1 26,6),
  (.join 1 34,4),(.join 1 38,14),(.join 1 40,4),(.join 3 12,10),
  (.join 3 20,10),(.join 3 48,8),(.join 5 24,6),(.join 5 32,6),
  (.join 5 34,14),(.join 6 21,4),(.join 6 32,10),(.join 6 36,10),
  (.join 7 8,4),(.join 9 20,8),(.join 9 42,6),(.join 10 17,4),
  (.join 10 32,2),(.join 10 33,14),(.join 10 40,8),(.join 11 40,6),
  (.join 12 32,6),(.join 16 33,4),(.join 16 36,6),(.join 17 28,4),
  (.join 18 25,6),(.join 18 32,4),(.join 19 32,8),(.join 19 48,10),
  (.join 24 32,4),(.present 1,318),(.present 63,72),(.absent 0,72),
  (.absent 2,50)}

private theorem vaughanLift4_0OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_0OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf2Yes vaughanLift4_0OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_0OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_0OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_0OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_0OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_0OrdinaryMaskScore a := by decide

private def vaughanLift4_0OrdinaryLeaf3Yes : Finset ℕ := {63}
private def vaughanLift4_0OrdinaryLeaf3No : Finset ℕ := {0,2,1}
private def vaughanLift4_0OrdinaryLeaf3Rows : Finset (LocalMaskRow×ℕ) := {(.stable 3 30,2),(.stable 3 53,8),(.stable 3 57,18),(.stable 4 30,18),
  (.stable 4 45,24),(.stable 5 30,22),(.stable 6 45,14),(.stable 7 45,4),
  (.stable 8 45,4),(.stable 8 46,24),(.stable 8 47,22),(.stable 9 30,12),
  (.stable 10 45,10),(.stable 10 57,18),(.stable 12 60,20),(.stable 13 30,4),
  (.stable 14 46,4),(.stable 16 45,28),(.stable 16 53,5),(.stable 16 58,5),
  (.stable 16 60,8),(.stable 17 53,23),(.stable 18 53,24),(.stable 19 57,6),
  (.stable 20 45,18),(.stable 20 54,8),(.stable 21 54,4),(.lower 23,14),
  (.stable 24 57,8),(.stable 24 58,20),(.stable 25 57,6),(.stable 26 58,1),
  (.lower 27,11),(.stable 28 45,4),(.lower 29,18),(.stable 32 30,32),
  (.stable 32 54,4),(.stable 34 53,14),(.stable 36 54,16),(.lower 38,6),
  (.lower 39,28),(.stable 40 30,18),(.lower 42,4),(.lower 43,26),
  (.lower 44,6),(.stable 48 57,18),(.lower 50,4),(.lower 51,22),
  (.lower 52,6),(.lower 56,4),(.stable 57 58,6),(.join 4 33,6),
  (.join 5 22,4),(.join 6 9,12),(.join 9 32,4),(.join 11 12,6),
  (.join 16 33,4),(.join 17 26,5),(.join 18 33,4),(.join 33 34,4),
  (.present 63,72),(.absent 0,72),(.absent 1,50),(.absent 2,50)}

private theorem vaughanLift4_0OrdinaryLeaf3Valid :
    ∀ e∈vaughanLift4_0OrdinaryLeaf3Rows,validMaskRow (range 64) vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf3Yes vaughanLift4_0OrdinaryLeaf3No e.1=true := by decide
private theorem vaughanLift4_0OrdinaryLeaf3Offset : maskCertificateOffset vaughanLift4_0OrdinaryLeaf3Rows<(1:ℤ) := by decide
private theorem vaughanLift4_0OrdinaryLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_0OrdinaryLeaf3Rows a=(1:ℤ)*vaughanLift4_0OrdinaryMaskScore a := by decide

theorem vaughanLift4_0Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_0Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_0OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_0_full_move
    rw [vaughanLift4_0_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf0Yes vaughanLift4_0OrdinaryLeaf0No
      vaughanLift4_0OrdinaryMaskScore vaughanLift4_0OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_0OrdinaryLeaf0Valid (by decide) vaughanLift4_0OrdinaryLeaf0Offset vaughanLift4_0OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_0OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_0OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 2∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf1Yes vaughanLift4_0OrdinaryLeaf1No
        vaughanLift4_0OrdinaryMaskScore vaughanLift4_0OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_0OrdinaryLeaf1Valid (by decide) vaughanLift4_0OrdinaryLeaf1Offset vaughanLift4_0OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_0OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_0OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · by_cases h2 : 1∈S
      · refine linear_mask_certificate (range 64) S vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf2Yes vaughanLift4_0OrdinaryLeaf2No
          vaughanLift4_0OrdinaryMaskScore vaughanLift4_0OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
          vaughanLift4_0OrdinaryLeaf2Valid (by decide) vaughanLift4_0OrdinaryLeaf2Offset vaughanLift4_0OrdinaryLeaf2Coeff
        · intro a ha
          simp only [vaughanLift4_0OrdinaryLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact top
          · exact h2
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_0OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h0 aS
          · exact h1 aS
      · refine linear_mask_certificate (range 64) S vaughanLift4_0Moves vaughanLift4_0OrdinaryLeaf3Yes vaughanLift4_0OrdinaryLeaf3No
          vaughanLift4_0OrdinaryMaskScore vaughanLift4_0OrdinaryLeaf3Rows 1 sub cl stable ?_ ?_
          vaughanLift4_0OrdinaryLeaf3Valid (by decide) vaughanLift4_0OrdinaryLeaf3Offset vaughanLift4_0OrdinaryLeaf3Coeff
        · intro a ha
          simp only [vaughanLift4_0OrdinaryLeaf3Yes,mem_singleton] at ha
          subst a
          exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [vaughanLift4_0OrdinaryLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h0 aS
          · exact h1 aS
          · exact h2 aS

#print axioms vaughanLift4_0Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_0WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_0Weights (decodeSubset 6 a)

private def vaughanLift4_0WeightedLeaf0Yes : Finset ℕ := {63}
private def vaughanLift4_0WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_0WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 45,72),(.stable 1 30,77),(.stable 1 45,9),(.stable 1 46,3),
  (.stable 2 45,52),(.stable 2 58,37),(.stable 3 45,51),(.stable 4 47,92),
  (.stable 4 54,16),(.stable 5 53,9),(.stable 5 54,92),(.stable 6 53,40),
  (.stable 6 54,16),(.stable 8 53,111),(.stable 9 45,3),(.stable 10 54,79),
  (.stable 10 57,27),(.stable 11 57,57),(.stable 12 46,90),(.stable 12 53,11),
  (.stable 13 53,5),(.stable 14 45,5),(.stable 16 58,44),(.stable 17 45,2),
  (.stable 18 53,70),(.stable 19 30,57),(.stable 20 45,101),(.stable 21 30,50),
  (.stable 22 30,45),(.stable 22 54,2),(.stable 24 57,37),(.stable 24 59,69),
  (.stable 25 58,57),(.stable 26 46,57),(.stable 28 60,50),(.stable 32 30,43),
  (.stable 33 53,81),(.stable 36 47,36),(.stable 37 57,9),(.stable 38 53,15),
  (.stable 40 30,60),(.stable 44 60,15),(.stable 48 54,38),(.stable 48 59,18),
  (.stable 48 60,25),(.stable 49 57,22),(.stable 50 53,22),(.stable 52 54,15),
  (.stable 56 57,22),(.join 1 42,22),(.join 2 41,22),(.join 3 36,40),
  (.join 3 40,15),(.join 6 17,45),(.join 7 32,50),(.join 9 14,45),
  (.join 9 18,36),(.join 9 34,22),(.join 13 16,45),(.join 16 35,22),
  (.join 17 34,59),(.join 22 32,3),(.join 37 40,6),(.present 63,432)}

private theorem vaughanLift4_0WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_0WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_0Moves vaughanLift4_0WeightedLeaf0Yes vaughanLift4_0WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_0WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_0WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_0WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_0WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_0WeightedMaskScore a := by decide

theorem vaughanLift4_0Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_0Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_0WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_0_full_move
    rw [vaughanLift4_0_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 64) S vaughanLift4_0Moves vaughanLift4_0WeightedLeaf0Yes vaughanLift4_0WeightedLeaf0No
    vaughanLift4_0WeightedMaskScore vaughanLift4_0WeightedLeaf0Rows 1 sub cl stable ?_ ?_
    vaughanLift4_0WeightedLeaf0Valid (by decide) vaughanLift4_0WeightedLeaf0Offset vaughanLift4_0WeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanLift4_0WeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanLift4_0WeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanLift4_0Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase0_seeds :
    rankFourRootFamily (rankFourOrbitCode 0)=vaughanLift4_0Seeds := by decide

theorem rankFourCase0_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 0),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_0Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_0Weights A) := by
  rw [rankFourCase0_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_0Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_0Seeds one A a
    rw [vaughanLift4_0_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_0Moves (maskWeightedIntrinsic vaughanLift4_0Weights)
      vaughanLift4_0_moves_bound vaughanLift4_0Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_0Moves (maskWeightedOrdinary vaughanLift4_0Weights)
      vaughanLift4_0_moves_bound vaughanLift4_0Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase0_law
end UnionClosedBoundary
