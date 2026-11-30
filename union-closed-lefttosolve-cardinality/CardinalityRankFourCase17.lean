import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_17Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_17Moves : Finset ℕ := {0,29,30,31,43,
  46,47,51,53,54,
  55,59,60,61,62,
  63}
def vaughanLift4_17Seeds : Finset (Finset (Fin 6)) :=
  ({60,54,46,30,53,
  29,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_17_moves_generated :
    generatedFamily vaughanLift4_17Seeds=vaughanLift4_17Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_17_moves_bound : ∀ t∈vaughanLift4_17Moves,t<2^6 := by decide
theorem vaughanLift4_17_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_17_full_move : (63:ℕ)∈vaughanLift4_17Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_17OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_17Weights (decodeSubset 6 a)

private def vaughanLift4_17OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_17OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_17OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 43,2),
  (.stable 0 46,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 53,2),
  (.stable 0 54,2),(.stable 0 55,4),(.stable 0 59,4),(.stable 0 60,2),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 1,2),(.upper 2,2),
  (.upper 4,2),(.upper 8,2),(.upper 10,2),(.upper 16,4),
  (.upper 20,2),(.upper 32,4),(.upper 36,2),(.join 1 18,2),
  (.join 2 37,2),(.join 3 12,2),(.join 4 33,2),(.join 5 40,2),
  (.join 6 17,2),(.join 8 19,2),(.join 9 48,2),(.join 24 34,2),
  (.present 0,34),(.present 63,6)}

private theorem vaughanLift4_17OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_17OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_17Moves vaughanLift4_17OrdinaryLeaf0Yes vaughanLift4_17OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_17OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_17OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_17OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_17OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_17OrdinaryMaskScore a := by decide

private def vaughanLift4_17OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_17OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_17OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 43,2),(.stable 2 59,2),(.stable 4 29,2),(.stable 4 30,2),
  (.stable 4 31,4),(.stable 4 46,2),(.stable 4 47,4),(.stable 4 53,2),
  (.stable 4 54,2),(.stable 4 55,4),(.stable 4 60,2),(.stable 4 61,4),
  (.stable 4 62,4),(.upper 8,2),(.upper 16,4),(.upper 18,2),
  (.stable 32 51,2),(.upper 36,2),(.stable 40 51,2),(.join 1 14,2),
  (.join 2 37,2),(.join 3 20,2),(.join 5 32,2),(.join 6 8,2),
  (.join 9 48,2),(.join 10 17,2),(.join 12 33,2),(.join 24 34,2),
  (.present 4,28),(.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_17OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_17OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_17Moves vaughanLift4_17OrdinaryLeaf1Yes vaughanLift4_17OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_17OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_17OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_17OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_17OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_17OrdinaryMaskScore a := by decide

private def vaughanLift4_17OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_17OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_17OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 54,4),(.stable 2 29,4),(.stable 3 43,2),(.stable 5 43,2),
  (.stable 6 54,1),(.stable 8 53,4),(.stable 9 46,2),(.stable 10 30,2),
  (.stable 12 46,2),(.lower 15,2),(.stable 16 46,2),(.stable 16 51,1),
  (.stable 16 60,1),(.stable 17 53,1),(.stable 20 29,2),(.lower 23,1),
  (.lower 27,2),(.stable 32 59,4),(.stable 34 30,2),(.stable 36 53,1),
  (.stable 36 60,1),(.lower 39,2),(.lower 45,2),(.stable 48 51,1),
  (.stable 48 54,1),(.join 6 17,1),(.join 18 40,2),(.join 24 33,2),
  (.present 63,6),(.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_17OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_17OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_17Moves vaughanLift4_17OrdinaryLeaf2Yes vaughanLift4_17OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_17OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_17OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_17OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_17OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_17OrdinaryMaskScore a := by decide

theorem vaughanLift4_17Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_17Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_17OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_17_full_move
    rw [vaughanLift4_17_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_17Moves vaughanLift4_17OrdinaryLeaf0Yes vaughanLift4_17OrdinaryLeaf0No
      vaughanLift4_17OrdinaryMaskScore vaughanLift4_17OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_17OrdinaryLeaf0Valid (by decide) vaughanLift4_17OrdinaryLeaf0Offset vaughanLift4_17OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_17OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_17OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_17Moves vaughanLift4_17OrdinaryLeaf1Yes vaughanLift4_17OrdinaryLeaf1No
        vaughanLift4_17OrdinaryMaskScore vaughanLift4_17OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_17OrdinaryLeaf1Valid (by decide) vaughanLift4_17OrdinaryLeaf1Offset vaughanLift4_17OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_17OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_17OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_17Moves vaughanLift4_17OrdinaryLeaf2Yes vaughanLift4_17OrdinaryLeaf2No
        vaughanLift4_17OrdinaryMaskScore vaughanLift4_17OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_17OrdinaryLeaf2Valid (by decide) vaughanLift4_17OrdinaryLeaf2Offset vaughanLift4_17OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_17OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_17OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_17Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_17WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_17Weights (decodeSubset 6 a)

private def vaughanLift4_17WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_17WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_17WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 43,4),(.stable 0 51,2),(.stable 1 51,1),(.stable 1 59,8),
  (.stable 2 59,9),(.upper 3,2),(.stable 4 29,6),(.stable 4 30,6),
  (.stable 4 31,19),(.stable 4 46,6),(.stable 4 47,19),(.stable 4 53,6),
  (.stable 4 54,6),(.stable 4 55,19),(.stable 4 60,6),(.stable 4 61,19),
  (.stable 4 62,19),(.upper 5,5),(.upper 6,5),(.upper 8,5),
  (.upper 9,8),(.upper 10,8),(.upper 11,3),(.upper 12,2),
  (.upper 13,3),(.upper 16,5),(.upper 17,7),(.upper 18,5),
  (.upper 20,5),(.upper 22,3),(.upper 28,3),(.upper 32,9),
  (.upper 34,1),(.stable 34 59,1),(.upper 36,8),(.upper 40,5),
  (.upper 44,3),(.upper 48,8),(.upper 52,3),(.upper 56,3),
  (.join 3 12,3),(.join 3 20,3),(.join 5 40,3),(.join 6 35,3),
  (.join 7 14,3),(.join 8 16,1),(.join 8 19,3),(.join 12 37,3),
  (.join 16 41,3),(.join 17 42,1),(.join 18 21,3),(.join 24 33,3),
  (.join 24 34,6),(.join 25 26,3),(.join 33 38,3),(.join 33 42,2),
  (.join 49 50,3),(.present 4,122),(.present 63,36)}

private theorem vaughanLift4_17WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_17WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_17Moves vaughanLift4_17WeightedLeaf0Yes vaughanLift4_17WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_17WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_17WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_17WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_17WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_17WeightedMaskScore a := by decide

private def vaughanLift4_17WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_17WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_17WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 46,6),(.stable 0 55,6),(.stable 1 30,18),(.stable 2 29,18),
  (.stable 3 46,8),(.stable 5 43,6),(.stable 6 43,4),(.stable 8 47,9),
  (.stable 8 51,9),(.stable 9 51,16),(.stable 10 54,10),(.stable 11 43,6),
  (.stable 12 53,4),(.stable 14 29,2),(.stable 14 43,4),(.stable 16 30,2),
  (.stable 16 51,4),(.stable 16 54,12),(.stable 17 53,10),(.stable 18 43,13),
  (.stable 19 53,6),(.stable 20 30,10),(.stable 21 51,6),(.stable 22 51,6),
  (.stable 24 29,12),(.stable 24 46,4),(.lower 27,6),(.stable 28 46,6),
  (.stable 32 29,12),(.stable 32 30,6),(.stable 33 51,8),(.stable 33 54,8),
  (.stable 35 43,6),(.stable 36 51,6),(.stable 36 53,8),(.stable 38 30,6),
  (.stable 40 47,7),(.stable 42 46,6),(.stable 48 29,16),(.stable 50 30,6),
  (.stable 52 60,6),(.stable 53 29,6),(.stable 56 60,6),(.lower 57,6),
  (.lower 58,3),(.join 3 12,6),(.join 3 36,2),(.join 5 34,10),
  (.join 6 13,6),(.join 6 17,6),(.join 7 20,6),(.join 10 25,6),
  (.join 12 37,6),(.join 18 40,3),(.join 26 34,6),(.join 40 49,6),
  (.join 41 44,6),(.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_17WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_17WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_17Moves vaughanLift4_17WeightedLeaf1Yes vaughanLift4_17WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_17WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_17WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_17WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_17WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_17WeightedMaskScore a := by decide

theorem vaughanLift4_17Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_17Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_17WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_17_full_move
    rw [vaughanLift4_17_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_17Moves vaughanLift4_17WeightedLeaf0Yes vaughanLift4_17WeightedLeaf0No
      vaughanLift4_17WeightedMaskScore vaughanLift4_17WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_17WeightedLeaf0Valid (by decide) vaughanLift4_17WeightedLeaf0Offset vaughanLift4_17WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_17WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_17WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_17Moves vaughanLift4_17WeightedLeaf1Yes vaughanLift4_17WeightedLeaf1No
      vaughanLift4_17WeightedMaskScore vaughanLift4_17WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_17WeightedLeaf1Valid (by decide) vaughanLift4_17WeightedLeaf1Offset vaughanLift4_17WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_17WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_17WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_17Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase17_seeds :
    rankFourRootFamily (rankFourOrbitCode 17)=vaughanLift4_17Seeds := by decide

theorem rankFourCase17_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 17),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_17Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_17Weights A) := by
  rw [rankFourCase17_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_17Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_17Seeds one A a
    rw [vaughanLift4_17_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_17Moves (maskWeightedIntrinsic vaughanLift4_17Weights)
      vaughanLift4_17_moves_bound vaughanLift4_17Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_17Moves (maskWeightedOrdinary vaughanLift4_17Weights)
      vaughanLift4_17_moves_bound vaughanLift4_17Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase17_law
end UnionClosedBoundary
