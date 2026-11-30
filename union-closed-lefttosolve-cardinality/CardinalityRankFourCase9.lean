import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_9Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_9Moves : Finset ℕ := {0,29,30,31,45,
  46,47,51,57,58,
  59,60,61,62,63}
def vaughanLift4_9Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,46,30,57,
  45,29,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_9_moves_generated :
    generatedFamily vaughanLift4_9Seeds=vaughanLift4_9Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_9_moves_bound : ∀ t∈vaughanLift4_9Moves,t<2^6 := by decide
theorem vaughanLift4_9_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_9_full_move : (63:ℕ)∈vaughanLift4_9Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_9OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_9Weights (decodeSubset 6 a)

private def vaughanLift4_9OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_9OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_9OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 45,2),
  (.stable 0 46,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 57,2),
  (.stable 0 58,2),(.stable 0 59,4),(.stable 0 60,2),(.stable 0 61,4),
  (.stable 0 62,4),(.upper 1,2),(.stable 4 51,4),(.upper 8,4),
  (.upper 10,2),(.upper 16,2),(.upper 24,2),(.upper 32,4),
  (.upper 48,2),(.join 1 40,2),(.join 2 5,2),(.join 2 41,2),
  (.join 3 12,2),(.join 6 33,2),(.join 7 16,2),(.join 9 18,2),
  (.join 17 36,2),(.join 20 34,2),(.present 0,30),(.present 63,6)}

private theorem vaughanLift4_9OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_9OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_9Moves vaughanLift4_9OrdinaryLeaf0Yes vaughanLift4_9OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_9OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_9OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_9OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_9OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_9OrdinaryMaskScore a := by decide

private def vaughanLift4_9OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_9OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_9OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 4 29,2),(.stable 4 30,2),(.stable 4 31,4),(.stable 4 45,2),
  (.stable 4 46,2),(.stable 4 47,4),(.stable 4 51,4),(.stable 4 60,2),
  (.stable 4 61,4),(.stable 4 62,4),(.upper 8,2),(.stable 8 57,2),
  (.stable 9 51,2),(.upper 12,1),(.upper 16,2),(.stable 18 58,2),
  (.stable 24 51,1),(.stable 32 51,2),(.stable 32 59,1),(.upper 48,1),
  (.join 1 2,2),(.join 1 10,1),(.join 1 24,1),(.join 2 4,1),
  (.join 2 25,1),(.join 3 12,1),(.join 3 32,1),(.join 3 40,2),
  (.join 5 10,1),(.join 5 34,1),(.join 6 17,2),(.join 6 48,1),
  (.join 11 16,1),(.join 16 38,1),(.join 20 33,2),(.join 34 36,1),
  (.join 35 36,1),(.present 4,27),(.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_9OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_9OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_9Moves vaughanLift4_9OrdinaryLeaf1Yes vaughanLift4_9OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_9OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_9OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_9OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_9OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_9OrdinaryMaskScore a := by decide

private def vaughanLift4_9OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_9OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_9OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,2),(.stable 1 30,2),(.stable 2 29,2),(.stable 2 30,2),
  (.stable 3 45,2),(.stable 5 51,1),(.stable 6 51,1),(.stable 8 47,2),
  (.stable 8 51,2),(.stable 9 51,2),(.stable 12 57,2),(.lower 15,2),
  (.stable 16 46,4),(.stable 17 57,2),(.stable 20 51,2),(.lower 23,1),
  (.stable 24 45,2),(.lower 27,2),(.stable 32 45,2),(.stable 32 46,1),
  (.stable 32 58,1),(.stable 34 51,2),(.stable 36 46,1),(.lower 39,2),
  (.stable 40 60,2),(.stable 48 58,1),(.lower 53,2),(.join 5 18,1),
  (.join 6 48,1),(.join 10 33,2),(.join 18 36,1),(.present 63,6),
  (.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_9OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_9OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_9Moves vaughanLift4_9OrdinaryLeaf2Yes vaughanLift4_9OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_9OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_9OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_9OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_9OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_9OrdinaryMaskScore a := by decide

theorem vaughanLift4_9Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_9Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_9OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_9_full_move
    rw [vaughanLift4_9_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_9Moves vaughanLift4_9OrdinaryLeaf0Yes vaughanLift4_9OrdinaryLeaf0No
      vaughanLift4_9OrdinaryMaskScore vaughanLift4_9OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_9OrdinaryLeaf0Valid (by decide) vaughanLift4_9OrdinaryLeaf0Offset vaughanLift4_9OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_9OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_9OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_9Moves vaughanLift4_9OrdinaryLeaf1Yes vaughanLift4_9OrdinaryLeaf1No
        vaughanLift4_9OrdinaryMaskScore vaughanLift4_9OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_9OrdinaryLeaf1Valid (by decide) vaughanLift4_9OrdinaryLeaf1Offset vaughanLift4_9OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_9OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_9OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_9Moves vaughanLift4_9OrdinaryLeaf2Yes vaughanLift4_9OrdinaryLeaf2No
        vaughanLift4_9OrdinaryMaskScore vaughanLift4_9OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_9OrdinaryLeaf2Valid (by decide) vaughanLift4_9OrdinaryLeaf2Offset vaughanLift4_9OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_9OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_9OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_9Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_9WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_9Weights (decodeSubset 6 a)

private def vaughanLift4_9WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_9WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_9WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 51,3),(.stable 0 59,3),(.stable 1 58,6),(.upper 2,2),
  (.stable 2 57,1),(.stable 2 58,6),(.upper 3,7),(.stable 4 29,6),
  (.stable 4 30,6),(.stable 4 31,19),(.stable 4 45,6),(.stable 4 46,6),
  (.stable 4 47,19),(.stable 4 51,19),(.stable 4 60,6),(.stable 4 61,19),
  (.stable 4 62,19),(.upper 6,7),(.upper 8,9),(.upper 9,3),
  (.upper 10,2),(.upper 12,8),(.upper 13,3),(.upper 14,3),
  (.upper 16,9),(.upper 17,4),(.upper 18,3),(.upper 20,2),
  (.upper 25,3),(.upper 28,3),(.upper 36,8),(.upper 40,7),
  (.upper 44,3),(.upper 48,4),(.stable 48 57,1),(.upper 52,3),
  (.join 1 22,3),(.join 3 40,1),(.join 5 10,6),(.join 5 18,2),
  (.join 6 17,1),(.join 7 32,3),(.join 9 18,3),(.join 9 34,2),
  (.join 11 32,3),(.join 17 42,3),(.join 19 24,3),(.join 20 34,6),
  (.join 21 32,3),(.join 24 33,5),(.join 26 41,3),(.join 33 38,3),
  (.join 35 56,3),(.join 37 48,3),(.join 49 50,3),(.present 4,116),
  (.present 63,36)}

private theorem vaughanLift4_9WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_9WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_9Moves vaughanLift4_9WeightedLeaf0Yes vaughanLift4_9WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_9WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_9WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_9WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_9WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_9WeightedMaskScore a := by decide

private def vaughanLift4_9WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_9WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_9WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 51,12),(.stable 1 29,12),(.stable 2 29,18),(.stable 3 29,14),
  (.stable 5 30,6),(.stable 5 46,8),(.stable 5 51,2),(.stable 7 51,6),
  (.stable 8 46,12),(.stable 9 46,10),(.stable 10 45,4),(.stable 11 51,6),
  (.stable 12 47,16),(.stable 13 45,6),(.stable 16 30,8),(.stable 16 45,9),
  (.stable 16 46,1),(.stable 17 58,4),(.stable 18 46,16),(.stable 20 51,14),
  (.stable 22 46,3),(.stable 24 30,4),(.stable 24 60,12),(.stable 25 51,6),
  (.stable 26 58,2),(.stable 28 45,6),(.stable 32 30,6),(.stable 32 59,12),
  (.stable 33 57,6),(.stable 34 58,10),(.stable 36 51,16),(.stable 40 29,10),
  (.stable 40 45,6),(.stable 41 57,6),(.stable 42 30,6),(.lower 43,2),
  (.stable 44 30,6),(.stable 48 29,13),(.stable 49 58,4),(.lower 53,10),
  (.lower 54,3),(.stable 56 51,6),(.join 1 14,6),(.join 3 20,2),
  (.join 6 9,6),(.join 6 19,6),(.join 6 21,4),(.join 8 35,6),
  (.join 10 17,8),(.join 10 33,4),(.join 17 26,4),(.join 21 49,2),
  (.join 22 48,3),(.join 33 38,6),(.join 34 37,6),(.join 50 52,6),
  (.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_9WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_9WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_9Moves vaughanLift4_9WeightedLeaf1Yes vaughanLift4_9WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_9WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_9WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_9WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_9WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_9WeightedMaskScore a := by decide

theorem vaughanLift4_9Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_9Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_9WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_9_full_move
    rw [vaughanLift4_9_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_9Moves vaughanLift4_9WeightedLeaf0Yes vaughanLift4_9WeightedLeaf0No
      vaughanLift4_9WeightedMaskScore vaughanLift4_9WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_9WeightedLeaf0Valid (by decide) vaughanLift4_9WeightedLeaf0Offset vaughanLift4_9WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_9WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_9WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_9Moves vaughanLift4_9WeightedLeaf1Yes vaughanLift4_9WeightedLeaf1No
      vaughanLift4_9WeightedMaskScore vaughanLift4_9WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_9WeightedLeaf1Valid (by decide) vaughanLift4_9WeightedLeaf1Offset vaughanLift4_9WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_9WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_9WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_9Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase9_seeds :
    rankFourRootFamily (rankFourOrbitCode 9)=vaughanLift4_9Seeds := by decide

theorem rankFourCase9_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 9),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_9Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_9Weights A) := by
  rw [rankFourCase9_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_9Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_9Seeds one A a
    rw [vaughanLift4_9_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_9Moves (maskWeightedIntrinsic vaughanLift4_9Weights)
      vaughanLift4_9_moves_bound vaughanLift4_9Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_9Moves (maskWeightedOrdinary vaughanLift4_9Weights)
      vaughanLift4_9_moves_bound vaughanLift4_9Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase9_law
end UnionClosedBoundary
