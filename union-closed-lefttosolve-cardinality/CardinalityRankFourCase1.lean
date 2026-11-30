import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_1Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_1Moves : Finset ℕ := {0,29,30,31,45,
  46,47,53,54,55,
  57,58,59,61,62,
  63}
def vaughanLift4_1Seeds : Finset (Finset (Fin 6)) :=
  ({58,54,46,30,57,
  53,45,29}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_1_moves_generated :
    generatedFamily vaughanLift4_1Seeds=vaughanLift4_1Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_1_moves_bound : ∀ t∈vaughanLift4_1Moves,t<2^6 := by decide
theorem vaughanLift4_1_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_1_full_move : (63:ℕ)∈vaughanLift4_1Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_1OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_1Weights (decodeSubset 6 a)

private def vaughanLift4_1OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_1OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_1OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 45,2),
  (.stable 0 46,2),(.stable 0 47,4),(.stable 0 53,2),(.stable 0 54,2),
  (.stable 0 55,4),(.stable 0 57,2),(.stable 0 58,2),(.stable 0 59,4),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 1,2),(.upper 2,2),
  (.upper 4,2),(.upper 8,2),(.upper 12,2),(.upper 16,4),
  (.upper 24,2),(.upper 32,4),(.upper 36,2),(.join 1 4,2),
  (.join 2 41,2),(.join 3 48,2),(.join 5 10,2),(.join 5 34,2),
  (.join 6 17,2),(.join 8 33,2),(.join 9 18,2),(.join 20 40,2),
  (.present 0,34),(.present 63,6)}

private theorem vaughanLift4_1OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_1OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_1Moves vaughanLift4_1OrdinaryLeaf0Yes vaughanLift4_1OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_1OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_1OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_1OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_1OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_1OrdinaryMaskScore a := by decide

private def vaughanLift4_1OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_1OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_1OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 57,2),(.stable 4 29,2),(.stable 4 30,2),(.stable 4 31,4),
  (.stable 4 45,2),(.stable 4 46,2),(.stable 4 47,4),(.stable 4 53,2),
  (.stable 4 54,2),(.stable 4 55,4),(.stable 4 61,4),(.stable 4 62,4),
  (.stable 8 59,2),(.stable 10 58,2),(.upper 16,4),(.upper 20,2),
  (.upper 32,2),(.upper 36,2),(.stable 40 59,2),(.join 1 8,2),
  (.join 2 4,2),(.join 2 9,2),(.join 3 24,2),(.join 5 18,2),
  (.join 6 9,2),(.join 6 33,2),(.join 11 32,2),(.join 12 48,2),
  (.join 17 34,2),(.present 4,30),(.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_1OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_1OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_1Moves vaughanLift4_1OrdinaryLeaf1Yes vaughanLift4_1OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_1OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_1OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_1OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_1OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_1OrdinaryMaskScore a := by decide

private def vaughanLift4_1OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_1OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_1OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,2),(.stable 1 57,2),(.stable 2 29,4),(.stable 3 45,2),
  (.stable 5 45,2),(.stable 6 54,1),(.stable 8 59,4),(.stable 9 46,1),
  (.stable 10 45,1),(.stable 10 46,1),(.stable 12 46,1),(.stable 12 54,1),
  (.lower 15,1),(.stable 16 46,3),(.stable 16 53,1),(.stable 18 53,2),
  (.stable 20 30,2),(.lower 23,2),(.lower 27,2),(.stable 32 29,2),
  (.stable 32 58,2),(.stable 33 53,1),(.stable 33 54,1),(.lower 39,2),
  (.stable 40 29,2),(.lower 43,2),(.stable 48 54,1),(.stable 48 55,1),
  (.join 6 9,1),(.join 17 34,2),(.join 24 36,2),(.present 63,6),
  (.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_1OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_1OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_1Moves vaughanLift4_1OrdinaryLeaf2Yes vaughanLift4_1OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_1OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_1OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_1OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_1OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_1OrdinaryMaskScore a := by decide

theorem vaughanLift4_1Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_1Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_1OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_1_full_move
    rw [vaughanLift4_1_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_1Moves vaughanLift4_1OrdinaryLeaf0Yes vaughanLift4_1OrdinaryLeaf0No
      vaughanLift4_1OrdinaryMaskScore vaughanLift4_1OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_1OrdinaryLeaf0Valid (by decide) vaughanLift4_1OrdinaryLeaf0Offset vaughanLift4_1OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_1OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_1OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_1Moves vaughanLift4_1OrdinaryLeaf1Yes vaughanLift4_1OrdinaryLeaf1No
        vaughanLift4_1OrdinaryMaskScore vaughanLift4_1OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_1OrdinaryLeaf1Valid (by decide) vaughanLift4_1OrdinaryLeaf1Offset vaughanLift4_1OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_1OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_1OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_1Moves vaughanLift4_1OrdinaryLeaf2Yes vaughanLift4_1OrdinaryLeaf2No
        vaughanLift4_1OrdinaryMaskScore vaughanLift4_1OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_1OrdinaryLeaf2Valid (by decide) vaughanLift4_1OrdinaryLeaf2Offset vaughanLift4_1OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_1OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_1OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_1Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_1WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_1Weights (decodeSubset 6 a)

private def vaughanLift4_1WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_1WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_1WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 59,6),(.upper 1,4),(.stable 1 58,3),(.upper 2,4),
  (.stable 4 29,6),(.stable 4 30,6),(.stable 4 31,19),(.stable 4 45,6),
  (.stable 4 46,6),(.stable 4 47,19),(.stable 4 53,6),(.stable 4 54,6),
  (.stable 4 55,19),(.stable 4 61,19),(.stable 4 62,19),(.upper 5,5),
  (.upper 6,8),(.upper 8,7),(.upper 10,8),(.upper 13,3),
  (.upper 14,3),(.upper 16,2),(.stable 16 58,6),(.upper 20,4),
  (.upper 21,3),(.upper 22,3),(.upper 24,6),(.stable 24 57,2),
  (.upper 28,3),(.upper 32,6),(.upper 33,8),(.upper 36,8),
  (.upper 38,3),(.upper 43,1),(.upper 44,3),(.upper 48,5),
  (.upper 52,3),(.upper 56,3),(.join 1 50,2),(.join 2 37,3),
  (.join 2 41,1),(.join 2 48,1),(.join 3 12,6),(.join 3 50,2),
  (.join 4 19,3),(.join 5 18,3),(.join 7 32,3),(.join 8 35,2),
  (.join 9 18,4),(.join 9 34,4),(.join 11 16,1),(.join 11 49,2),
  (.join 12 48,2),(.join 17 26,1),(.join 17 40,4),(.join 17 42,3),
  (.join 18 35,1),(.join 20 40,4),(.join 25 34,3),(.join 26 41,2),
  (.join 34 49,1),(.present 4,125),(.present 63,36)}

private theorem vaughanLift4_1WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_1WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_1Moves vaughanLift4_1WeightedLeaf0Yes vaughanLift4_1WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_1WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_1WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_1WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_1WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_1WeightedMaskScore a := by decide

private def vaughanLift4_1WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_1WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_1WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 31,4),(.stable 0 45,8),(.stable 1 30,12),(.stable 2 29,12),
  (.stable 5 46,16),(.stable 6 45,10),(.stable 7 53,4),(.stable 8 46,7),
  (.stable 8 47,8),(.stable 8 53,3),(.stable 9 53,16),(.stable 11 45,4),
  (.stable 12 30,6),(.stable 12 31,6),(.stable 14 30,6),(.lower 15,2),
  (.stable 16 46,18),(.stable 17 53,2),(.stable 17 54,2),(.stable 17 57,8),
  (.stable 18 57,11),(.stable 19 53,6),(.stable 20 54,12),(.stable 20 55,4),
  (.stable 21 30,4),(.stable 22 53,4),(.lower 23,8),(.stable 24 29,12),
  (.stable 25 58,6),(.stable 32 30,12),(.stable 33 29,3),(.stable 34 30,5),
  (.stable 34 57,11),(.stable 35 53,6),(.stable 36 45,4),(.stable 37 53,6),
  (.stable 38 53,6),(.stable 40 57,4),(.stable 40 58,12),(.stable 41 58,6),
  (.stable 42 30,3),(.stable 42 46,3),(.stable 44 46,2),(.stable 48 29,16),
  (.stable 50 53,6),(.lower 51,5),(.stable 52 53,4),(.stable 56 59,4),
  (.join 1 26,6),(.join 2 49,6),(.join 3 12,4),(.join 3 36,12),
  (.join 6 13,6),(.join 7 22,2),(.join 10 17,4),(.join 10 33,12),
  (.join 11 18,2),(.join 18 21,2),(.join 18 33,1),(.join 24 44,4),
  (.join 28 32,6),(.join 52 56,2),(.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_1WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_1WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_1Moves vaughanLift4_1WeightedLeaf1Yes vaughanLift4_1WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_1WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_1WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_1WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_1WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_1WeightedMaskScore a := by decide

theorem vaughanLift4_1Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_1Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_1WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_1_full_move
    rw [vaughanLift4_1_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_1Moves vaughanLift4_1WeightedLeaf0Yes vaughanLift4_1WeightedLeaf0No
      vaughanLift4_1WeightedMaskScore vaughanLift4_1WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_1WeightedLeaf0Valid (by decide) vaughanLift4_1WeightedLeaf0Offset vaughanLift4_1WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_1WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_1WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_1Moves vaughanLift4_1WeightedLeaf1Yes vaughanLift4_1WeightedLeaf1No
      vaughanLift4_1WeightedMaskScore vaughanLift4_1WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_1WeightedLeaf1Valid (by decide) vaughanLift4_1WeightedLeaf1Offset vaughanLift4_1WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_1WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_1WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_1Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase1_seeds :
    rankFourRootFamily (rankFourOrbitCode 1)=vaughanLift4_1Seeds := by decide

theorem rankFourCase1_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 1),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_1Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_1Weights A) := by
  rw [rankFourCase1_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_1Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_1Seeds one A a
    rw [vaughanLift4_1_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_1Moves (maskWeightedIntrinsic vaughanLift4_1Weights)
      vaughanLift4_1_moves_bound vaughanLift4_1Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_1Moves (maskWeightedOrdinary vaughanLift4_1Weights)
      vaughanLift4_1_moves_bound vaughanLift4_1Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase1_law
end UnionClosedBoundary
