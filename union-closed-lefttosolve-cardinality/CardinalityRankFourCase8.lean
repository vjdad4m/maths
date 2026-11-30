import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_8Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_8Moves : Finset ℕ := {0,29,30,31,45,
  46,47,51,54,55,
  58,59,60,61,62,
  63}
def vaughanLift4_8Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,46,30,
  45,29,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_8_moves_generated :
    generatedFamily vaughanLift4_8Seeds=vaughanLift4_8Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_8_moves_bound : ∀ t∈vaughanLift4_8Moves,t<2^6 := by decide
theorem vaughanLift4_8_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_8_full_move : (63:ℕ)∈vaughanLift4_8Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_8OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_8Weights (decodeSubset 6 a)

private def vaughanLift4_8OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_8OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_8OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 45,2),
  (.stable 0 46,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 54,2),
  (.stable 0 55,4),(.stable 0 58,2),(.stable 0 59,4),(.stable 0 60,2),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 2,2),(.upper 4,4),
  (.upper 8,2),(.upper 12,2),(.upper 16,4),(.upper 18,2),
  (.upper 32,4),(.upper 40,2),(.join 1 34,2),(.join 1 36,2),
  (.join 2 37,2),(.join 3 24,2),(.join 5 10,2),(.join 6 17,2),
  (.join 8 35,2),(.join 9 48,2),(.join 20 33,2),(.present 0,34),
  (.present 63,6)}

private theorem vaughanLift4_8OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_8OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_8Moves vaughanLift4_8OrdinaryLeaf0Yes vaughanLift4_8OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_8OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_8OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_8OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_8OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_8OrdinaryMaskScore a := by decide

private def vaughanLift4_8OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_8OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_8OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 2 59,2),(.stable 4 29,2),(.stable 4 30,2),(.stable 4 31,4),
  (.stable 4 45,2),(.stable 4 46,2),(.stable 4 47,4),(.stable 4 54,2),
  (.stable 4 55,4),(.stable 4 60,2),(.stable 4 61,4),(.stable 4 62,4),
  (.upper 6,2),(.upper 8,4),(.upper 16,2),(.stable 16 51,2),
  (.stable 32 58,2),(.stable 40 51,2),(.upper 48,2),(.join 1 2,2),
  (.join 1 32,2),(.join 3 12,2),(.join 3 20,2),(.join 5 34,2),
  (.join 9 18,2),(.join 10 33,2),(.join 17 36,2),(.join 24 33,2),
  (.present 4,28),(.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_8OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_8OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_8Moves vaughanLift4_8OrdinaryLeaf1Yes vaughanLift4_8OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_8OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_8OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_8OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_8OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_8OrdinaryMaskScore a := by decide

private def vaughanLift4_8OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_8OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_8OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 60,12),(.stable 2 29,6),(.stable 2 30,6),(.stable 3 29,5),
  (.stable 5 45,6),(.stable 6 45,2),(.stable 6 54,2),(.stable 8 46,6),
  (.stable 8 58,6),(.stable 9 46,4),(.stable 10 45,6),(.stable 12 60,6),
  (.lower 15,6),(.stable 16 51,6),(.stable 16 55,6),(.stable 18 55,6),
  (.stable 20 29,6),(.lower 23,6),(.stable 24 31,1),(.lower 27,5),
  (.stable 32 59,12),(.stable 34 30,6),(.lower 39,4),(.stable 40 30,6),
  (.lower 43,6),(.stable 48 54,4),(.join 3 24,1),(.join 6 33,2),
  (.join 9 48,2),(.join 17 36,6),(.join 24 33,4),(.present 63,18),
  (.absent 0,18),(.absent 4,12)}

private theorem vaughanLift4_8OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_8OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_8Moves vaughanLift4_8OrdinaryLeaf2Yes vaughanLift4_8OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_8OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_8OrdinaryLeaf2Rows<(3:ℤ) := by decide
private theorem vaughanLift4_8OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_8OrdinaryLeaf2Rows a=(3:ℤ)*vaughanLift4_8OrdinaryMaskScore a := by decide

theorem vaughanLift4_8Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_8Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_8OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_8_full_move
    rw [vaughanLift4_8_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_8Moves vaughanLift4_8OrdinaryLeaf0Yes vaughanLift4_8OrdinaryLeaf0No
      vaughanLift4_8OrdinaryMaskScore vaughanLift4_8OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_8OrdinaryLeaf0Valid (by decide) vaughanLift4_8OrdinaryLeaf0Offset vaughanLift4_8OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_8OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_8OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_8Moves vaughanLift4_8OrdinaryLeaf1Yes vaughanLift4_8OrdinaryLeaf1No
        vaughanLift4_8OrdinaryMaskScore vaughanLift4_8OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_8OrdinaryLeaf1Valid (by decide) vaughanLift4_8OrdinaryLeaf1Offset vaughanLift4_8OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_8OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_8OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_8Moves vaughanLift4_8OrdinaryLeaf2Yes vaughanLift4_8OrdinaryLeaf2No
        vaughanLift4_8OrdinaryMaskScore vaughanLift4_8OrdinaryLeaf2Rows 3 sub cl stable ?_ ?_
        vaughanLift4_8OrdinaryLeaf2Valid (by decide) vaughanLift4_8OrdinaryLeaf2Offset vaughanLift4_8OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_8OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_8OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_8Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_8WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_8Weights (decodeSubset 6 a)

private def vaughanLift4_8WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_8WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_8WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 51,3),(.stable 0 59,3),(.upper 1,1),(.stable 1 58,8),
  (.upper 2,6),(.stable 3 58,8),(.stable 4 29,6),(.stable 4 30,6),
  (.stable 4 31,19),(.stable 4 45,6),(.stable 4 46,6),(.stable 4 47,19),
  (.stable 4 54,6),(.stable 4 55,19),(.stable 4 60,6),(.stable 4 61,19),
  (.stable 4 62,19),(.upper 5,5),(.upper 6,5),(.upper 8,6),
  (.upper 9,2),(.upper 10,8),(.upper 11,3),(.upper 12,8),
  (.upper 16,6),(.upper 17,5),(.upper 18,2),(.upper 20,5),
  (.upper 24,5),(.upper 28,3),(.upper 32,9),(.upper 34,2),
  (.upper 36,8),(.upper 37,2),(.upper 40,8),(.upper 44,3),
  (.upper 48,5),(.join 2 13,3),(.join 5 18,3),(.join 6 35,3),
  (.join 7 14,3),(.join 8 19,3),(.join 9 34,3),(.join 9 48,3),
  (.join 16 41,3),(.join 17 52,3),(.join 18 49,3),(.join 20 33,2),
  (.join 20 37,1),(.join 21 22,3),(.join 24 34,3),(.join 25 26,3),
  (.join 33 38,3),(.join 33 42,3),(.join 50 56,3),(.present 4,122),
  (.present 63,36)}

private theorem vaughanLift4_8WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_8WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_8Moves vaughanLift4_8WeightedLeaf0Yes vaughanLift4_8WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_8WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_8WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_8WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_8WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_8WeightedMaskScore a := by decide

private def vaughanLift4_8WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_8WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_8WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 45,12),(.stable 1 30,18),(.stable 2 29,7),(.stable 2 45,11),
  (.stable 3 29,4),(.stable 5 46,10),(.stable 6 45,10),(.stable 8 46,12),
  (.stable 9 46,7),(.stable 9 51,9),(.stable 10 54,4),(.stable 11 51,6),
  (.stable 12 54,16),(.stable 14 54,6),(.lower 15,6),(.stable 16 30,6),
  (.stable 16 51,6),(.stable 17 45,13),(.stable 18 55,3),(.stable 18 59,13),
  (.stable 20 54,10),(.stable 21 30,6),(.stable 22 30,6),(.lower 23,6),
  (.stable 24 29,12),(.stable 26 29,3),(.lower 27,3),(.stable 28 60,6),
  (.stable 32 29,3),(.stable 32 30,9),(.stable 34 30,3),(.stable 34 55,13),
  (.stable 35 54,6),(.stable 36 29,4),(.stable 38 51,6),(.stable 40 29,4),
  (.stable 40 58,12),(.stable 41 51,4),(.stable 42 51,6),(.stable 44 29,6),
  (.stable 48 29,8),(.stable 49 51,6),(.stable 50 55,6),(.stable 52 51,4),
  (.stable 52 54,2),(.stable 56 60,6),(.join 3 36,12),(.join 5 48,6),
  (.join 6 13,6),(.join 7 20,6),(.join 8 19,6),(.join 10 33,12),
  (.join 16 37,6),(.join 17 26,3),(.join 24 33,4),(.join 25 32,6),
  (.join 41 48,2),(.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_8WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_8WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_8Moves vaughanLift4_8WeightedLeaf1Yes vaughanLift4_8WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_8WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_8WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_8WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_8WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_8WeightedMaskScore a := by decide

theorem vaughanLift4_8Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_8Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_8WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_8_full_move
    rw [vaughanLift4_8_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_8Moves vaughanLift4_8WeightedLeaf0Yes vaughanLift4_8WeightedLeaf0No
      vaughanLift4_8WeightedMaskScore vaughanLift4_8WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_8WeightedLeaf0Valid (by decide) vaughanLift4_8WeightedLeaf0Offset vaughanLift4_8WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_8WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_8WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_8Moves vaughanLift4_8WeightedLeaf1Yes vaughanLift4_8WeightedLeaf1No
      vaughanLift4_8WeightedMaskScore vaughanLift4_8WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_8WeightedLeaf1Valid (by decide) vaughanLift4_8WeightedLeaf1Offset vaughanLift4_8WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_8WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_8WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_8Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase8_seeds :
    rankFourRootFamily (rankFourOrbitCode 8)=vaughanLift4_8Seeds := by decide

theorem rankFourCase8_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 8),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_8Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_8Weights A) := by
  rw [rankFourCase8_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_8Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_8Seeds one A a
    rw [vaughanLift4_8_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_8Moves (maskWeightedIntrinsic vaughanLift4_8Weights)
      vaughanLift4_8_moves_bound vaughanLift4_8Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_8Moves (maskWeightedOrdinary vaughanLift4_8Weights)
      vaughanLift4_8_moves_bound vaughanLift4_8Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase8_law
end UnionClosedBoundary
