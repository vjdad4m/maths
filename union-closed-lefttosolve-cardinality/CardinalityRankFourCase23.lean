import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_23Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_23Moves : Finset ℕ := {0,29,30,31,39,
  43,46,47,51,54,
  55,57,59,61,62,
  63}
def vaughanLift4_23Seeds : Finset (Finset (Fin 6)) :=
  ({54,46,30,57,29,
  51,43,39}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_23_moves_generated :
    generatedFamily vaughanLift4_23Seeds=vaughanLift4_23Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_23_moves_bound : ∀ t∈vaughanLift4_23Moves,t<2^6 := by decide
theorem vaughanLift4_23_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_23_full_move : (63:ℕ)∈vaughanLift4_23Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_23OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_23Weights (decodeSubset 6 a)

private def vaughanLift4_23OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_23OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_23OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 39,2),
  (.stable 0 43,2),(.stable 0 46,2),(.stable 0 47,4),(.stable 0 51,2),
  (.stable 0 54,2),(.stable 0 55,4),(.stable 0 57,2),(.stable 0 59,4),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 1,4),(.upper 2,4),
  (.upper 4,2),(.upper 8,2),(.upper 16,2),(.upper 26,2),
  (.upper 32,4),(.upper 36,2),(.join 3 20,2),(.join 4 16,2),
  (.join 5 48,2),(.join 6 9,2),(.join 8 18,2),(.join 10 17,2),
  (.join 12 33,2),(.join 20 40,2),(.join 24 34,2),(.present 0,34),
  (.present 63,6)}

private theorem vaughanLift4_23OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_23OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_23Moves vaughanLift4_23OrdinaryLeaf0Yes vaughanLift4_23OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_23OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_23OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_23OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_23OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_23OrdinaryMaskScore a := by decide

private def vaughanLift4_23OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_23OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_23OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 43,2),(.stable 1 51,2),(.stable 2 57,4),(.stable 4 29,2),
  (.stable 4 30,2),(.stable 4 31,4),(.stable 4 39,2),(.stable 4 46,2),
  (.stable 4 47,4),(.stable 4 54,2),(.stable 4 55,4),(.stable 4 61,4),
  (.stable 4 62,4),(.upper 6,2),(.upper 8,2),(.upper 16,2),
  (.upper 32,2),(.upper 40,2),(.stable 48 57,2),(.join 3 12,2),
  (.join 4 32,2),(.join 5 18,2),(.join 8 16,2),(.join 9 36,2),
  (.join 10 17,2),(.join 20 33,2),(.join 24 34,2),(.join 24 36,2),
  (.present 4,28),(.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_23OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_23OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_23Moves vaughanLift4_23OrdinaryLeaf1Yes vaughanLift4_23OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_23OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_23OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_23OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_23OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_23OrdinaryMaskScore a := by decide

private def vaughanLift4_23OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_23OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_23OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,2),(.stable 1 61,2),(.stable 2 29,4),(.stable 3 39,2),
  (.stable 5 43,2),(.stable 6 54,2),(.stable 8 30,2),(.stable 8 39,2),
  (.stable 9 43,2),(.stable 10 51,2),(.stable 12 46,2),(.lower 15,2),
  (.stable 16 39,2),(.stable 16 43,2),(.stable 18 39,1),(.stable 18 51,1),
  (.stable 20 39,1),(.lower 23,2),(.lower 27,2),(.stable 32 30,4),
  (.stable 33 29,2),(.stable 40 57,1),(.lower 45,2),(.stable 48 51,1),
  (.stable 48 57,1),(.lower 60,1),(.join 17 36,2),(.join 20 40,1),
  (.join 24 34,2),(.present 63,6),(.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_23OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_23OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_23Moves vaughanLift4_23OrdinaryLeaf2Yes vaughanLift4_23OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_23OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_23OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_23OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_23OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_23OrdinaryMaskScore a := by decide

theorem vaughanLift4_23Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_23Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_23OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_23_full_move
    rw [vaughanLift4_23_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_23Moves vaughanLift4_23OrdinaryLeaf0Yes vaughanLift4_23OrdinaryLeaf0No
      vaughanLift4_23OrdinaryMaskScore vaughanLift4_23OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_23OrdinaryLeaf0Valid (by decide) vaughanLift4_23OrdinaryLeaf0Offset vaughanLift4_23OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_23OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_23OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_23Moves vaughanLift4_23OrdinaryLeaf1Yes vaughanLift4_23OrdinaryLeaf1No
        vaughanLift4_23OrdinaryMaskScore vaughanLift4_23OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_23OrdinaryLeaf1Valid (by decide) vaughanLift4_23OrdinaryLeaf1Offset vaughanLift4_23OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_23OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_23OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_23Moves vaughanLift4_23OrdinaryLeaf2Yes vaughanLift4_23OrdinaryLeaf2No
        vaughanLift4_23OrdinaryMaskScore vaughanLift4_23OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_23OrdinaryLeaf2Valid (by decide) vaughanLift4_23OrdinaryLeaf2Offset vaughanLift4_23OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_23OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_23OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_23Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_23WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_23Weights (decodeSubset 6 a)

private def vaughanLift4_23WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_23WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_23WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,2),(.stable 0 57,3),(.stable 0 59,1),(.upper 1,6),
  (.upper 2,9),(.stable 4 29,6),(.stable 4 30,6),(.stable 4 31,19),
  (.stable 4 39,6),(.stable 4 46,6),(.stable 4 47,19),(.stable 4 54,6),
  (.stable 4 55,19),(.stable 4 61,19),(.stable 4 62,19),(.upper 5,8),
  (.upper 6,8),(.upper 8,8),(.upper 10,2),(.upper 12,2),
  (.upper 13,3),(.upper 14,3),(.upper 16,9),(.upper 17,5),
  (.stable 18 51,6),(.stable 19 43,2),(.upper 20,5),(.upper 21,3),
  (.upper 24,2),(.upper 25,3),(.upper 32,6),(.upper 33,2),
  (.stable 34 57,8),(.upper 36,2),(.upper 38,3),(.upper 40,2),
  (.join 1 22,3),(.join 3 12,5),(.join 3 40,3),(.join 7 20,3),
  (.join 8 19,1),(.join 9 18,2),(.join 9 36,3),(.join 9 50,3),
  (.join 10 48,6),(.join 11 12,1),(.join 11 48,2),(.join 17 26,3),
  (.join 24 41,3),(.join 24 44,3),(.join 28 32,3),(.join 33 42,3),
  (.join 33 52,3),(.join 35 56,3),(.join 36 49,3),(.join 37 40,3),
  (.present 4,116),(.present 63,36)}

private theorem vaughanLift4_23WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_23WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_23Moves vaughanLift4_23WeightedLeaf0Yes vaughanLift4_23WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_23WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_23WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_23WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_23WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_23WeightedMaskScore a := by decide

private def vaughanLift4_23WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_23WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_23WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,6),(.stable 0 39,6),(.stable 1 30,6),(.stable 2 29,18),
  (.stable 3 46,4),(.stable 3 51,6),(.stable 3 57,2),(.stable 5 43,16),
  (.stable 6 43,10),(.stable 8 39,8),(.stable 8 57,4),(.stable 9 51,16),
  (.stable 10 51,14),(.stable 12 31,10),(.stable 13 57,6),(.stable 16 39,4),
  (.stable 16 46,6),(.stable 16 57,2),(.stable 17 39,14),(.stable 18 29,4),
  (.stable 18 54,9),(.stable 20 39,10),(.stable 24 29,12),(.stable 25 57,6),
  (.stable 26 43,6),(.stable 28 30,6),(.stable 32 29,15),(.stable 32 54,3),
  (.stable 33 54,4),(.stable 34 30,16),(.stable 35 54,6),(.stable 36 30,16),
  (.stable 38 39,6),(.stable 40 29,1),(.stable 40 43,3),(.stable 40 46,12),
  (.stable 41 43,6),(.stable 42 43,3),(.stable 48 29,16),(.stable 50 51,6),
  (.lower 58,9),(.lower 60,6),(.join 1 14,6),(.join 1 22,6),
  (.join 3 24,4),(.join 6 11,6),(.join 7 20,6),(.join 8 19,6),
  (.join 10 17,2),(.join 12 33,6),(.join 16 37,6),(.join 18 42,3),
  (.join 21 49,6),(.join 33 44,6),(.join 52 56,6),(.present 63,72),
  (.absent 4,18)}

private theorem vaughanLift4_23WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_23WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_23Moves vaughanLift4_23WeightedLeaf1Yes vaughanLift4_23WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_23WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_23WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_23WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_23WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_23WeightedMaskScore a := by decide

theorem vaughanLift4_23Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_23Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_23WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_23_full_move
    rw [vaughanLift4_23_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_23Moves vaughanLift4_23WeightedLeaf0Yes vaughanLift4_23WeightedLeaf0No
      vaughanLift4_23WeightedMaskScore vaughanLift4_23WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_23WeightedLeaf0Valid (by decide) vaughanLift4_23WeightedLeaf0Offset vaughanLift4_23WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_23WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_23WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_23Moves vaughanLift4_23WeightedLeaf1Yes vaughanLift4_23WeightedLeaf1No
      vaughanLift4_23WeightedMaskScore vaughanLift4_23WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_23WeightedLeaf1Valid (by decide) vaughanLift4_23WeightedLeaf1Offset vaughanLift4_23WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_23WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_23WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_23Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase23_seeds :
    rankFourRootFamily (rankFourOrbitCode 23)=vaughanLift4_23Seeds := by decide

theorem rankFourCase23_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 23),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_23Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_23Weights A) := by
  rw [rankFourCase23_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_23Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_23Seeds one A a
    rw [vaughanLift4_23_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_23Moves (maskWeightedIntrinsic vaughanLift4_23Weights)
      vaughanLift4_23_moves_bound vaughanLift4_23Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_23Moves (maskWeightedOrdinary vaughanLift4_23Weights)
      vaughanLift4_23_moves_bound vaughanLift4_23Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase23_law
end UnionClosedBoundary
