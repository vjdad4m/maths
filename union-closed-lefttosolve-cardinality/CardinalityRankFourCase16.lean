import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_16Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_16Moves : Finset ℕ := {0,29,30,31,43,
  46,47,51,53,55,
  58,59,60,61,62,
  63}
def vaughanLift4_16Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,46,30,53,
  29,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_16_moves_generated :
    generatedFamily vaughanLift4_16Seeds=vaughanLift4_16Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_16_moves_bound : ∀ t∈vaughanLift4_16Moves,t<2^6 := by decide
theorem vaughanLift4_16_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_16_full_move : (63:ℕ)∈vaughanLift4_16Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_16OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_16Weights (decodeSubset 6 a)

private def vaughanLift4_16OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_16OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_16OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 43,2),
  (.stable 0 46,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 53,2),
  (.stable 0 55,4),(.stable 0 58,2),(.stable 0 59,4),(.stable 0 60,2),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 2,2),(.upper 4,2),
  (.upper 6,2),(.upper 8,4),(.upper 16,4),(.upper 32,4),
  (.upper 57,2),(.join 1 2,2),(.join 1 4,2),(.join 3 12,2),
  (.join 3 36,2),(.join 5 18,2),(.join 5 40,2),(.join 9 48,2),
  (.join 10 17,2),(.join 20 34,2),(.join 24 33,2),(.present 0,34),
  (.present 63,6)}

private theorem vaughanLift4_16OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_16OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_16Moves vaughanLift4_16OrdinaryLeaf0Yes vaughanLift4_16OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_16OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_16OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_16OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_16OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_16OrdinaryMaskScore a := by decide

private def vaughanLift4_16OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_16OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_16OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 43,6),(.stable 2 59,12),(.stable 4 29,6),(.stable 4 30,6),
  (.stable 4 31,12),(.stable 4 46,6),(.stable 4 47,12),(.stable 4 53,6),
  (.stable 4 55,12),(.stable 4 60,6),(.stable 4 61,12),(.stable 4 62,12),
  (.upper 8,12),(.upper 16,8),(.upper 32,4),(.stable 32 51,6),
  (.upper 36,2),(.stable 48 58,6),(.join 1 22,4),(.join 1 40,2),
  (.join 3 24,2),(.join 3 36,4),(.join 4 17,2),(.join 5 10,6),
  (.join 6 16,4),(.join 6 33,2),(.join 9 18,4),(.join 9 24,2),
  (.join 12 33,4),(.join 12 41,2),(.join 17 40,4),(.join 18 21,2),
  (.join 20 34,6),(.join 24 32,2),(.join 25 56,2),(.present 4,80),
  (.present 63,18),(.absent 0,18)}

private theorem vaughanLift4_16OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_16OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_16Moves vaughanLift4_16OrdinaryLeaf1Yes vaughanLift4_16OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_16OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_16OrdinaryLeaf1Rows<(3:ℤ) := by decide
private theorem vaughanLift4_16OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_16OrdinaryLeaf1Rows a=(3:ℤ)*vaughanLift4_16OrdinaryMaskScore a := by decide

private def vaughanLift4_16OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_16OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_16OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,2),(.stable 1 43,2),(.stable 2 29,4),(.stable 5 43,2),
  (.stable 6 51,1),(.stable 8 30,2),(.stable 8 58,2),(.stable 9 51,2),
  (.stable 10 46,2),(.stable 16 43,2),(.stable 16 46,2),(.stable 17 53,2),
  (.stable 18 51,2),(.stable 20 46,2),(.lower 23,2),(.lower 27,2),
  (.stable 32 29,4),(.stable 34 53,2),(.stable 36 43,2),(.lower 39,2),
  (.stable 40 60,2),(.lower 45,2),(.stable 48 55,1),(.lower 54,1),
  (.join 3 12,2),(.join 6 48,1),(.join 24 33,2),(.present 63,6),
  (.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_16OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_16OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_16Moves vaughanLift4_16OrdinaryLeaf2Yes vaughanLift4_16OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_16OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_16OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_16OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_16OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_16OrdinaryMaskScore a := by decide

theorem vaughanLift4_16Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_16Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_16OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_16_full_move
    rw [vaughanLift4_16_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_16Moves vaughanLift4_16OrdinaryLeaf0Yes vaughanLift4_16OrdinaryLeaf0No
      vaughanLift4_16OrdinaryMaskScore vaughanLift4_16OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_16OrdinaryLeaf0Valid (by decide) vaughanLift4_16OrdinaryLeaf0Offset vaughanLift4_16OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_16OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_16OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_16Moves vaughanLift4_16OrdinaryLeaf1Yes vaughanLift4_16OrdinaryLeaf1No
        vaughanLift4_16OrdinaryMaskScore vaughanLift4_16OrdinaryLeaf1Rows 3 sub cl stable ?_ ?_
        vaughanLift4_16OrdinaryLeaf1Valid (by decide) vaughanLift4_16OrdinaryLeaf1Offset vaughanLift4_16OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_16OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_16OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_16Moves vaughanLift4_16OrdinaryLeaf2Yes vaughanLift4_16OrdinaryLeaf2No
        vaughanLift4_16OrdinaryMaskScore vaughanLift4_16OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_16OrdinaryLeaf2Valid (by decide) vaughanLift4_16OrdinaryLeaf2Offset vaughanLift4_16OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_16OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_16OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_16Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_16WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_16Weights (decodeSubset 6 a)

private def vaughanLift4_16WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_16WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_16WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,3),(.stable 0 43,3),(.upper 1,4),(.upper 2,6),
  (.stable 4 29,6),(.stable 4 30,6),(.stable 4 31,19),(.stable 4 46,6),
  (.stable 4 47,19),(.stable 4 53,6),(.stable 4 55,19),(.stable 4 60,6),
  (.stable 4 61,19),(.stable 4 62,19),(.upper 5,8),(.upper 6,6),
  (.upper 8,3),(.upper 9,2),(.upper 10,8),(.upper 12,8),
  (.upper 16,7),(.upper 17,5),(.stable 18 43,2),(.stable 18 58,6),
  (.upper 20,6),(.upper 24,1),(.upper 28,3),(.upper 32,6),
  (.upper 36,3),(.stable 40 51,5),(.upper 44,3),(.upper 48,1),
  (.upper 56,3),(.join 1 26,3),(.join 1 36,2),(.join 2 21,3),
  (.join 3 20,2),(.join 3 25,3),(.join 3 48,3),(.join 6 17,1),
  (.join 6 48,1),(.join 7 8,3),(.join 8 35,3),(.join 9 14,3),
  (.join 9 50,3),(.join 11 48,3),(.join 13 32,3),(.join 16 38,2),
  (.join 17 42,2),(.join 19 40,3),(.join 22 52,3),(.join 24 33,7),
  (.join 33 38,1),(.join 34 37,5),(.join 34 49,3),(.join 36 41,3),
  (.join 42 57,1),(.present 4,116),(.present 63,36)}

private theorem vaughanLift4_16WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_16WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_16Moves vaughanLift4_16WeightedLeaf0Yes vaughanLift4_16WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_16WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_16WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_16WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_16WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_16WeightedMaskScore a := by decide

private def vaughanLift4_16WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_16WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_16WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 43,12),(.stable 1 30,6),(.stable 2 29,18),(.stable 5 30,6),
  (.stable 5 43,4),(.stable 6 43,10),(.stable 8 46,6),(.stable 8 47,8),
  (.stable 8 58,4),(.stable 9 46,16),(.stable 10 51,8),(.stable 12 30,10),
  (.stable 13 53,6),(.stable 16 43,6),(.stable 16 51,6),(.stable 17 43,8),
  (.stable 18 53,16),(.stable 19 51,6),(.stable 20 31,8),(.stable 20 60,2),
  (.stable 21 53,6),(.stable 24 29,12),(.stable 25 53,3),(.stable 26 46,6),
  (.stable 28 30,2),(.stable 28 60,4),(.stable 32 30,12),(.stable 32 55,1),
  (.stable 32 58,2),(.stable 33 29,1),(.stable 33 55,9),(.stable 34 30,16),
  (.stable 35 53,6),(.stable 36 30,4),(.stable 37 29,6),(.stable 40 51,16),
  (.stable 42 46,6),(.stable 44 29,6),(.stable 48 29,16),(.stable 49 55,6),
  (.stable 50 58,6),(.stable 52 53,6),(.lower 54,6),(.stable 56 60,6),
  (.lower 57,9),(.join 1 14,6),(.join 1 22,6),(.join 3 24,4),
  (.join 3 36,12),(.join 5 41,6),(.join 6 11,6),(.join 7 20,6),
  (.join 10 17,8),(.join 12 33,6),(.join 16 38,6),(.join 25 32,3),
  (.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_16WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_16WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_16Moves vaughanLift4_16WeightedLeaf1Yes vaughanLift4_16WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_16WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_16WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_16WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_16WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_16WeightedMaskScore a := by decide

theorem vaughanLift4_16Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_16Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_16WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_16_full_move
    rw [vaughanLift4_16_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_16Moves vaughanLift4_16WeightedLeaf0Yes vaughanLift4_16WeightedLeaf0No
      vaughanLift4_16WeightedMaskScore vaughanLift4_16WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_16WeightedLeaf0Valid (by decide) vaughanLift4_16WeightedLeaf0Offset vaughanLift4_16WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_16WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_16WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_16Moves vaughanLift4_16WeightedLeaf1Yes vaughanLift4_16WeightedLeaf1No
      vaughanLift4_16WeightedMaskScore vaughanLift4_16WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_16WeightedLeaf1Valid (by decide) vaughanLift4_16WeightedLeaf1Offset vaughanLift4_16WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_16WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_16WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_16Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase16_seeds :
    rankFourRootFamily (rankFourOrbitCode 16)=vaughanLift4_16Seeds := by decide

theorem rankFourCase16_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 16),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_16Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_16Weights A) := by
  rw [rankFourCase16_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_16Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_16Seeds one A a
    rw [vaughanLift4_16_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_16Moves (maskWeightedIntrinsic vaughanLift4_16Weights)
      vaughanLift4_16_moves_bound vaughanLift4_16Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_16Moves (maskWeightedOrdinary vaughanLift4_16Weights)
      vaughanLift4_16_moves_bound vaughanLift4_16Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase16_law
end UnionClosedBoundary
