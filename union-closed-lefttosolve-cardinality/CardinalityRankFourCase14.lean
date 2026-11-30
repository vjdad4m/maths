import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_14Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_14Moves : Finset ℕ := {0,30,43,45,47,
  51,53,54,55,57,
  59,60,61,62,63}
def vaughanLift4_14Seeds : Finset (Finset (Fin 6)) :=
  ({60,54,30,57,53,
  45,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_14_moves_generated :
    generatedFamily vaughanLift4_14Seeds=vaughanLift4_14Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_14_moves_bound : ∀ t∈vaughanLift4_14Moves,t<2^6 := by decide
theorem vaughanLift4_14_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_14_full_move : (63:ℕ)∈vaughanLift4_14Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_14OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_14Weights (decodeSubset 6 a)

private def vaughanLift4_14OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_14OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_14OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,2),(.stable 0 43,2),(.stable 0 45,2),(.stable 0 47,4),
  (.stable 0 51,2),(.stable 0 53,2),(.stable 0 54,2),(.stable 0 55,4),
  (.stable 0 57,2),(.stable 0 59,4),(.stable 0 60,2),(.stable 0 61,4),
  (.stable 0 62,4),(.stable 1 30,4),(.upper 2,2),(.upper 4,4),
  (.upper 8,2),(.upper 16,4),(.upper 32,4),(.upper 40,2),
  (.upper 48,2),(.join 2 25,2),(.join 3 12,2),(.join 5 18,2),
  (.join 6 33,2),(.join 8 17,2),(.join 9 20,2),(.join 10 36,2),
  (.join 24 34,2),(.present 0,30),(.present 63,6)}

private theorem vaughanLift4_14OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_14OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_14Moves vaughanLift4_14OrdinaryLeaf0Yes vaughanLift4_14OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_14OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_14OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_14OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_14OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_14OrdinaryMaskScore a := by decide

private def vaughanLift4_14OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_14OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_14OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,8),(.stable 2 51,4),(.stable 4 30,4),(.stable 4 45,4),
  (.stable 4 47,8),(.stable 4 53,4),(.stable 4 54,4),(.stable 4 55,8),
  (.stable 4 60,4),(.stable 4 61,8),(.stable 4 62,8),(.stable 8 51,2),
  (.stable 8 57,4),(.stable 16 43,5),(.upper 20,2),(.upper 32,3),
  (.stable 32 43,4),(.stable 32 59,1),(.upper 48,3),(.join 2 12,1),
  (.join 2 25,2),(.join 2 37,1),(.join 3 16,2),(.join 3 20,2),
  (.join 4 35,3),(.join 5 18,2),(.join 5 24,2),(.join 6 9,4),
  (.join 8 19,2),(.join 10 36,3),(.join 10 48,1),(.join 12 17,2),
  (.join 12 40,1),(.join 14 44,1),(.join 16 34,1),(.join 17 24,2),
  (.join 18 40,2),(.join 33 34,3),(.join 33 36,1),(.join 40 50,1),
  (.present 4,47),(.present 63,12),(.absent 0,12)}

private theorem vaughanLift4_14OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_14OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_14Moves vaughanLift4_14OrdinaryLeaf1Yes vaughanLift4_14OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_14OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_14OrdinaryLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_14OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_14OrdinaryLeaf1Rows a=(2:ℤ)*vaughanLift4_14OrdinaryMaskScore a := by decide

private def vaughanLift4_14OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_14OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_14OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,4),(.stable 2 30,2),(.stable 2 43,2),(.stable 3 45,2),
  (.stable 5 43,2),(.stable 6 54,1),(.stable 8 45,2),(.stable 8 51,2),
  (.stable 9 51,1),(.lower 15,1),(.stable 16 45,2),(.stable 16 53,2),
  (.stable 18 53,2),(.stable 20 45,2),(.lower 23,2),(.stable 24 60,2),
  (.lower 27,2),(.stable 32 30,4),(.stable 33 51,2),(.stable 34 53,2),
  (.lower 39,2),(.stable 40 57,2),(.stable 48 43,1),(.stable 48 54,1),
  (.lower 58,2),(.join 6 9,1),(.join 10 36,2),(.join 12 17,2),
  (.present 63,6),(.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_14OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_14OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_14Moves vaughanLift4_14OrdinaryLeaf2Yes vaughanLift4_14OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_14OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_14OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_14OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_14OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_14OrdinaryMaskScore a := by decide

theorem vaughanLift4_14Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_14Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_14OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_14_full_move
    rw [vaughanLift4_14_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_14Moves vaughanLift4_14OrdinaryLeaf0Yes vaughanLift4_14OrdinaryLeaf0No
      vaughanLift4_14OrdinaryMaskScore vaughanLift4_14OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_14OrdinaryLeaf0Valid (by decide) vaughanLift4_14OrdinaryLeaf0Offset vaughanLift4_14OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_14OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_14OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_14Moves vaughanLift4_14OrdinaryLeaf1Yes vaughanLift4_14OrdinaryLeaf1No
        vaughanLift4_14OrdinaryMaskScore vaughanLift4_14OrdinaryLeaf1Rows 2 sub cl stable ?_ ?_
        vaughanLift4_14OrdinaryLeaf1Valid (by decide) vaughanLift4_14OrdinaryLeaf1Offset vaughanLift4_14OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_14OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_14OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_14Moves vaughanLift4_14OrdinaryLeaf2Yes vaughanLift4_14OrdinaryLeaf2No
        vaughanLift4_14OrdinaryMaskScore vaughanLift4_14OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_14OrdinaryLeaf2Valid (by decide) vaughanLift4_14OrdinaryLeaf2Offset vaughanLift4_14OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_14OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_14OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_14Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_14WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_14Weights (decodeSubset 6 a)

private def vaughanLift4_14WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_14WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_14WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 57,6),(.stable 0 59,6),(.stable 1 30,6),(.stable 3 30,15),
  (.stable 4 30,12),(.stable 4 45,12),(.stable 4 47,38),(.stable 4 53,12),
  (.stable 4 54,12),(.stable 4 55,38),(.stable 4 60,12),(.stable 4 61,38),
  (.stable 4 62,38),(.stable 5 30,16),(.upper 6,9),(.upper 8,7),
  (.stable 9 51,15),(.upper 12,4),(.stable 13 30,1),(.upper 16,17),
  (.stable 16 43,1),(.upper 17,5),(.stable 18 43,16),(.upper 20,16),
  (.upper 24,9),(.upper 32,12),(.upper 33,4),(.upper 34,4),
  (.upper 36,16),(.upper 38,6),(.upper 40,16),(.upper 41,6),
  (.upper 42,6),(.upper 48,10),(.stable 48 51,6),(.upper 52,6),
  (.join 1 22,6),(.join 1 50,6),(.join 2 13,1),(.join 2 17,5),
  (.join 2 21,6),(.join 2 56,6),(.join 3 24,1),(.join 6 9,1),
  (.join 6 35,6),(.join 7 37,6),(.join 8 19,11),(.join 10 13,4),
  (.join 10 33,12),(.join 11 12,6),(.join 12 17,6),(.join 14 34,6),
  (.join 24 49,6),(.join 25 28,6),(.join 26 32,6),(.join 34 44,6),
  (.present 4,194),(.present 63,72)}

private theorem vaughanLift4_14WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_14WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_14Moves vaughanLift4_14WeightedLeaf0Yes vaughanLift4_14WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_14WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_14WeightedLeaf0Rows<(2:ℤ) := by decide
private theorem vaughanLift4_14WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_14WeightedLeaf0Rows a=(2:ℤ)*vaughanLift4_14WeightedMaskScore a := by decide

private def vaughanLift4_14WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_14WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_14WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 59,12),(.stable 1 30,12),(.stable 2 45,18),(.stable 3 30,10),
  (.stable 5 30,15),(.stable 5 43,1),(.stable 6 60,16),(.stable 7 51,3),
  (.stable 8 45,9),(.stable 9 45,3),(.stable 9 47,13),(.stable 10 51,10),
  (.stable 11 43,6),(.stable 12 53,16),(.stable 13 53,6),(.stable 14 43,6),
  (.lower 15,9),(.stable 16 43,6),(.stable 16 45,4),(.stable 16 60,8),
  (.stable 17 30,1),(.stable 17 53,9),(.stable 18 43,10),(.stable 20 60,4),
  (.stable 21 45,6),(.stable 24 30,12),(.stable 24 57,4),(.stable 28 54,6),
  (.lower 29,6),(.stable 32 54,5),(.stable 32 55,13),(.stable 33 51,8),
  (.stable 33 57,2),(.stable 34 43,6),(.stable 34 51,4),(.stable 35 53,6),
  (.stable 36 53,3),(.stable 36 54,7),(.stable 40 30,10),(.stable 41 53,6),
  (.stable 48 30,6),(.stable 48 55,10),(.stable 49 57,6),(.stable 52 51,6),
  (.join 1 26,6),(.join 3 20,6),(.join 7 8,3),(.join 8 19,6),
  (.join 10 44,6),(.join 17 22,6),(.join 18 40,6),(.join 20 25,6),
  (.join 33 38,6),(.join 34 37,6),(.join 36 42,6),(.join 50 56,6),
  (.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_14WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_14WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_14Moves vaughanLift4_14WeightedLeaf1Yes vaughanLift4_14WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_14WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_14WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_14WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_14WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_14WeightedMaskScore a := by decide

theorem vaughanLift4_14Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_14Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_14WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_14_full_move
    rw [vaughanLift4_14_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_14Moves vaughanLift4_14WeightedLeaf0Yes vaughanLift4_14WeightedLeaf0No
      vaughanLift4_14WeightedMaskScore vaughanLift4_14WeightedLeaf0Rows 2 sub cl stable ?_ ?_
      vaughanLift4_14WeightedLeaf0Valid (by decide) vaughanLift4_14WeightedLeaf0Offset vaughanLift4_14WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_14WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_14WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_14Moves vaughanLift4_14WeightedLeaf1Yes vaughanLift4_14WeightedLeaf1No
      vaughanLift4_14WeightedMaskScore vaughanLift4_14WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_14WeightedLeaf1Valid (by decide) vaughanLift4_14WeightedLeaf1Offset vaughanLift4_14WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_14WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_14WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_14Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase14_seeds :
    rankFourRootFamily (rankFourOrbitCode 14)=vaughanLift4_14Seeds := by decide

theorem rankFourCase14_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 14),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_14Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_14Weights A) := by
  rw [rankFourCase14_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_14Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_14Seeds one A a
    rw [vaughanLift4_14_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_14Moves (maskWeightedIntrinsic vaughanLift4_14Weights)
      vaughanLift4_14_moves_bound vaughanLift4_14Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_14Moves (maskWeightedOrdinary vaughanLift4_14Weights)
      vaughanLift4_14_moves_bound vaughanLift4_14Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase14_law
end UnionClosedBoundary
