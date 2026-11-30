import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_15Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_15Moves : Finset ℕ := {0,30,43,45,46,
  47,51,53,54,55,
  57,59,61,62,63}
def vaughanLift4_15Seeds : Finset (Finset (Fin 6)) :=
  ({54,46,30,57,53,
  45,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_15_moves_generated :
    generatedFamily vaughanLift4_15Seeds=vaughanLift4_15Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_15_moves_bound : ∀ t∈vaughanLift4_15Moves,t<2^6 := by decide
theorem vaughanLift4_15_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_15_full_move : (63:ℕ)∈vaughanLift4_15Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_15OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_15Weights (decodeSubset 6 a)

private def vaughanLift4_15OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_15OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_15OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,2),(.stable 0 43,2),(.stable 0 45,2),(.stable 0 46,2),
  (.stable 0 47,4),(.stable 0 51,2),(.stable 0 53,2),(.stable 0 54,2),
  (.stable 0 55,4),(.stable 0 57,2),(.stable 0 59,4),(.stable 0 61,4),
  (.stable 0 62,4),(.stable 1 30,4),(.upper 2,4),(.upper 4,4),
  (.upper 8,4),(.upper 16,4),(.upper 32,4),(.join 3 24,2),
  (.join 5 18,2),(.join 6 9,2),(.join 10 48,2),(.join 12 17,2),
  (.join 20 40,2),(.join 33 38,2),(.join 34 36,2),(.present 0,30),
  (.present 63,6)}

private theorem vaughanLift4_15OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_15OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_15Moves vaughanLift4_15OrdinaryLeaf0Yes vaughanLift4_15OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_15OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_15OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_15OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_15OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_15OrdinaryMaskScore a := by decide

private def vaughanLift4_15OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_15OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_15OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,4),(.stable 2 51,1),(.stable 2 57,2),(.stable 4 30,2),
  (.stable 4 45,2),(.stable 4 46,2),(.stable 4 47,4),(.stable 4 53,2),
  (.stable 4 54,2),(.stable 4 55,4),(.stable 4 61,4),(.stable 4 62,4),
  (.upper 6,1),(.stable 16 57,2),(.stable 24 43,2),(.upper 32,3),
  (.stable 32 51,1),(.stable 40 43,2),(.join 2 8,1),(.join 3 8,1),
  (.join 3 20,1),(.join 4 11,1),(.join 4 35,2),(.join 5 18,1),
  (.join 5 20,1),(.join 6 9,1),(.join 8 52,2),(.join 9 18,1),
  (.join 10 17,1),(.join 10 48,2),(.join 12 17,1),(.join 12 21,1),
  (.join 16 36,2),(.join 33 34,2),(.present 4,25),(.present 63,6),
  (.absent 0,6)}

private theorem vaughanLift4_15OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_15OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_15Moves vaughanLift4_15OrdinaryLeaf1Yes vaughanLift4_15OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_15OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_15OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_15OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_15OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_15OrdinaryMaskScore a := by decide

private def vaughanLift4_15OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_15OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_15OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,4),(.stable 2 30,2),(.stable 2 43,2),(.stable 3 45,2),
  (.stable 5 43,2),(.stable 6 54,1),(.stable 8 45,2),(.stable 8 51,2),
  (.stable 9 53,2),(.stable 10 46,2),(.lower 15,2),(.stable 16 45,2),
  (.stable 16 51,2),(.stable 18 43,2),(.lower 23,2),(.stable 24 57,2),
  (.lower 27,2),(.stable 32 30,4),(.stable 33 53,1),(.stable 34 53,2),
  (.stable 36 51,2),(.lower 39,1),(.stable 48 53,1),(.stable 48 54,1),
  (.lower 58,2),(.join 6 33,1),(.join 12 17,2),(.join 20 40,2),
  (.present 63,6),(.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_15OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_15OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_15Moves vaughanLift4_15OrdinaryLeaf2Yes vaughanLift4_15OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_15OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_15OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_15OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_15OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_15OrdinaryMaskScore a := by decide

theorem vaughanLift4_15Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_15Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_15OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_15_full_move
    rw [vaughanLift4_15_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_15Moves vaughanLift4_15OrdinaryLeaf0Yes vaughanLift4_15OrdinaryLeaf0No
      vaughanLift4_15OrdinaryMaskScore vaughanLift4_15OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_15OrdinaryLeaf0Valid (by decide) vaughanLift4_15OrdinaryLeaf0Offset vaughanLift4_15OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_15OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_15OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_15Moves vaughanLift4_15OrdinaryLeaf1Yes vaughanLift4_15OrdinaryLeaf1No
        vaughanLift4_15OrdinaryMaskScore vaughanLift4_15OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_15OrdinaryLeaf1Valid (by decide) vaughanLift4_15OrdinaryLeaf1Offset vaughanLift4_15OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_15OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_15OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_15Moves vaughanLift4_15OrdinaryLeaf2Yes vaughanLift4_15OrdinaryLeaf2No
        vaughanLift4_15OrdinaryMaskScore vaughanLift4_15OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_15OrdinaryLeaf2Valid (by decide) vaughanLift4_15OrdinaryLeaf2Offset vaughanLift4_15OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_15OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_15OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_15Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_15WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_15Weights (decodeSubset 6 a)

private def vaughanLift4_15WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_15WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_15WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,6),(.stable 1 30,3),(.upper 2,9),(.stable 3 30,3),
  (.stable 4 30,6),(.stable 4 45,6),(.stable 4 46,6),(.stable 4 47,19),
  (.stable 4 53,6),(.stable 4 54,6),(.stable 4 55,19),(.stable 4 61,19),
  (.stable 4 62,19),(.upper 5,4),(.stable 5 30,1),(.upper 6,5),
  (.upper 8,2),(.stable 8 57,1),(.upper 12,2),(.upper 14,3),
  (.upper 16,3),(.stable 17 30,3),(.upper 18,5),(.upper 20,8),
  (.upper 24,1),(.upper 32,9),(.stable 33 59,8),(.upper 36,4),
  (.upper 37,1),(.stable 40 51,8),(.upper 52,3),(.stable 56 43,3),
  (.join 1 26,3),(.join 1 38,3),(.join 3 22,3),(.join 3 24,1),
  (.join 3 36,1),(.join 5 10,3),(.join 6 17,3),(.join 7 24,3),
  (.join 8 21,3),(.join 8 50,3),(.join 9 34,6),(.join 9 48,2),
  (.join 10 13,3),(.join 10 17,2),(.join 11 28,3),(.join 12 19,3),
  (.join 12 25,3),(.join 16 35,3),(.join 16 41,3),(.join 18 49,3),
  (.join 24 36,3),(.join 34 37,2),(.join 42 48,3),(.join 44 48,3),
  (.present 4,97),(.present 63,36)}

private theorem vaughanLift4_15WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_15WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_15Moves vaughanLift4_15WeightedLeaf0Yes vaughanLift4_15WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_15WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_15WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_15WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_15WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_15WeightedMaskScore a := by decide

private def vaughanLift4_15WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_15WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_15WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 53,4),(.stable 0 55,2),(.stable 0 57,6),(.stable 1 30,14),
  (.stable 1 61,4),(.stable 2 43,12),(.stable 2 45,6),(.stable 3 30,10),
  (.stable 5 30,14),(.stable 5 53,2),(.stable 6 51,16),(.stable 8 45,12),
  (.stable 9 46,16),(.stable 10 45,10),(.stable 11 51,6),(.stable 12 46,12),
  (.stable 12 53,4),(.stable 14 43,6),(.lower 15,6),(.stable 16 30,2),
  (.stable 16 43,2),(.stable 16 45,8),(.stable 17 51,4),(.stable 18 43,16),
  (.stable 24 30,10),(.stable 28 45,6),(.stable 32 54,18),(.stable 33 51,8),
  (.stable 33 59,2),(.stable 34 53,10),(.stable 35 57,6),(.stable 36 57,16),
  (.stable 37 53,6),(.lower 39,6),(.stable 40 30,16),(.stable 41 57,6),
  (.stable 48 30,6),(.stable 48 55,10),(.stable 49 43,6),(.stable 50 30,6),
  (.stable 52 30,3),(.stable 54 30,6),(.stable 56 30,1),(.lower 60,3),
  (.join 3 20,6),(.join 7 8,6),(.join 10 17,6),(.join 13 21,6),
  (.join 16 42,6),(.join 17 26,6),(.join 19 22,6),(.join 20 25,6),
  (.join 20 44,4),(.join 24 34,6),(.join 33 38,6),(.join 44 56,2),
  (.join 52 56,3),(.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_15WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_15WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_15Moves vaughanLift4_15WeightedLeaf1Yes vaughanLift4_15WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_15WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_15WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_15WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_15WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_15WeightedMaskScore a := by decide

theorem vaughanLift4_15Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_15Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_15WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_15_full_move
    rw [vaughanLift4_15_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_15Moves vaughanLift4_15WeightedLeaf0Yes vaughanLift4_15WeightedLeaf0No
      vaughanLift4_15WeightedMaskScore vaughanLift4_15WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_15WeightedLeaf0Valid (by decide) vaughanLift4_15WeightedLeaf0Offset vaughanLift4_15WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_15WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_15WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_15Moves vaughanLift4_15WeightedLeaf1Yes vaughanLift4_15WeightedLeaf1No
      vaughanLift4_15WeightedMaskScore vaughanLift4_15WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_15WeightedLeaf1Valid (by decide) vaughanLift4_15WeightedLeaf1Offset vaughanLift4_15WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_15WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_15WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_15Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase15_seeds :
    rankFourRootFamily (rankFourOrbitCode 15)=vaughanLift4_15Seeds := by decide

theorem rankFourCase15_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 15),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_15Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_15Weights A) := by
  rw [rankFourCase15_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_15Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_15Seeds one A a
    rw [vaughanLift4_15_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_15Moves (maskWeightedIntrinsic vaughanLift4_15Weights)
      vaughanLift4_15_moves_bound vaughanLift4_15Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_15Moves (maskWeightedOrdinary vaughanLift4_15Weights)
      vaughanLift4_15_moves_bound vaughanLift4_15Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase15_law
end UnionClosedBoundary
