import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_21Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_21Moves : Finset ℕ := {0,29,30,31,39,
  43,47,51,54,55,
  58,59,60,61,62,
  63}
def vaughanLift4_21Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,30,29,
  51,43,39}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_21_moves_generated :
    generatedFamily vaughanLift4_21Seeds=vaughanLift4_21Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_21_moves_bound : ∀ t∈vaughanLift4_21Moves,t<2^6 := by decide
theorem vaughanLift4_21_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_21_full_move : (63:ℕ)∈vaughanLift4_21Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_21OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_21Weights (decodeSubset 6 a)

private def vaughanLift4_21OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_21OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_21OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 39,2),
  (.stable 0 43,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 54,2),
  (.stable 0 55,4),(.stable 0 58,2),(.stable 0 59,4),(.stable 0 60,2),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 2,4),(.upper 4,2),
  (.upper 8,2),(.upper 16,4),(.upper 18,2),(.upper 32,4),
  (.upper 37,2),(.join 1 10,2),(.join 1 36,2),(.join 3 20,2),
  (.join 4 8,2),(.join 5 48,2),(.join 6 9,2),(.join 11 24,2),
  (.join 12 33,2),(.join 12 34,2),(.join 17 40,2),(.present 0,34),
  (.present 63,6)}

private theorem vaughanLift4_21OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_21OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_21Moves vaughanLift4_21OrdinaryLeaf0Yes vaughanLift4_21OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_21OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_21OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_21OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_21OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_21OrdinaryMaskScore a := by decide

private def vaughanLift4_21OrdinaryLeaf1Yes : Finset ℕ := {63,1}
private def vaughanLift4_21OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_21OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,10),(.stable 1 31,20),(.stable 1 39,10),(.stable 1 43,10),
  (.stable 1 47,20),(.stable 1 51,10),(.stable 1 55,20),(.stable 1 59,20),
  (.stable 1 61,20),(.upper 2,6),(.stable 2 54,2),(.stable 2 58,10),
  (.stable 4 60,10),(.stable 10 54,4),(.stable 12 30,10),(.upper 16,16),
  (.stable 18 60,2),(.stable 32 54,8),(.upper 34,6),(.stable 40 30,4),
  (.stable 48 30,10),(.upper 57,2),(.join 1 26,8),(.join 1 36,4),
  (.join 2 25,2),(.join 3 20,10),(.join 4 17,6),(.join 4 42,4),
  (.join 5 16,4),(.join 5 40,6),(.join 6 9,10),(.join 8 17,4),
  (.join 8 18,8),(.join 8 34,4),(.join 8 37,4),(.join 10 36,6),
  (.join 21 32,10),(.join 24 33,10),(.join 25 32,2),(.present 1,132),
  (.present 63,30),(.absent 0,30)}

private theorem vaughanLift4_21OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_21OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_21Moves vaughanLift4_21OrdinaryLeaf1Yes vaughanLift4_21OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_21OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_21OrdinaryLeaf1Rows<(5:ℤ) := by decide
private theorem vaughanLift4_21OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_21OrdinaryLeaf1Rows a=(5:ℤ)*vaughanLift4_21OrdinaryMaskScore a := by decide

private def vaughanLift4_21OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_21OrdinaryLeaf2No : Finset ℕ := {0,1}
private def vaughanLift4_21OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 2 29,4),(.stable 3 39,2),(.stable 4 29,2),(.stable 4 43,2),
  (.stable 5 43,2),(.stable 6 51,2),(.stable 8 43,2),(.stable 8 51,2),
  (.stable 9 51,2),(.stable 10 58,1),(.lower 15,2),(.stable 16 39,2),
  (.stable 16 51,1),(.stable 16 54,1),(.stable 17 51,1),(.stable 18 30,2),
  (.stable 20 54,1),(.stable 20 60,1),(.lower 23,2),(.lower 27,1),
  (.stable 32 29,4),(.stable 36 30,2),(.stable 40 58,1),(.stable 40 60,1),
  (.lower 45,2),(.stable 48 30,2),(.lower 53,2),(.join 10 17,1),
  (.join 12 34,2),(.join 24 33,2),(.present 63,6),(.absent 0,6),
  (.absent 1,4)}

private theorem vaughanLift4_21OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_21OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_21Moves vaughanLift4_21OrdinaryLeaf2Yes vaughanLift4_21OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_21OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_21OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_21OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_21OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_21OrdinaryMaskScore a := by decide

theorem vaughanLift4_21Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_21Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_21OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_21_full_move
    rw [vaughanLift4_21_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_21Moves vaughanLift4_21OrdinaryLeaf0Yes vaughanLift4_21OrdinaryLeaf0No
      vaughanLift4_21OrdinaryMaskScore vaughanLift4_21OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_21OrdinaryLeaf0Valid (by decide) vaughanLift4_21OrdinaryLeaf0Offset vaughanLift4_21OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_21OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_21OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 1∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_21Moves vaughanLift4_21OrdinaryLeaf1Yes vaughanLift4_21OrdinaryLeaf1No
        vaughanLift4_21OrdinaryMaskScore vaughanLift4_21OrdinaryLeaf1Rows 5 sub cl stable ?_ ?_
        vaughanLift4_21OrdinaryLeaf1Valid (by decide) vaughanLift4_21OrdinaryLeaf1Offset vaughanLift4_21OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_21OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_21OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_21Moves vaughanLift4_21OrdinaryLeaf2Yes vaughanLift4_21OrdinaryLeaf2No
        vaughanLift4_21OrdinaryMaskScore vaughanLift4_21OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_21OrdinaryLeaf2Valid (by decide) vaughanLift4_21OrdinaryLeaf2Offset vaughanLift4_21OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_21OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_21OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_21Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_21WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_21Weights (decodeSubset 6 a)

private def vaughanLift4_21WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_21WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_21WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 51,4),(.stable 0 59,2),(.upper 1,3),(.stable 1 58,3),
  (.upper 2,9),(.stable 4 29,6),(.stable 4 30,6),(.stable 4 31,19),
  (.stable 4 39,6),(.stable 4 47,19),(.stable 4 54,6),(.stable 4 55,19),
  (.stable 4 60,6),(.stable 4 61,19),(.stable 4 62,19),(.upper 5,6),
  (.upper 6,8),(.upper 8,6),(.upper 9,2),(.upper 12,3),
  (.upper 13,2),(.upper 14,3),(.upper 16,6),(.upper 17,6),
  (.stable 18 43,1),(.stable 18 58,6),(.upper 20,8),(.upper 24,8),
  (.upper 25,3),(.upper 28,3),(.upper 32,9),(.stable 34 59,8),
  (.upper 38,3),(.upper 40,2),(.upper 41,3),(.upper 48,1),
  (.upper 56,3),(.join 1 22,3),(.join 3 12,5),(.join 3 26,3),
  (.join 5 18,1),(.join 5 48,1),(.join 7 11,1),(.join 7 16,2),
  (.join 8 49,3),(.join 9 36,2),(.join 9 48,3),(.join 9 50,1),
  (.join 10 17,2),(.join 10 36,6),(.join 11 16,1),(.join 11 48,1),
  (.join 13 37,1),(.join 19 40,3),(.join 21 52,3),(.join 33 42,3),
  (.join 33 44,3),(.join 33 50,2),(.join 35 40,3),(.join 37 48,2),
  (.present 4,116),(.present 63,36)}

private theorem vaughanLift4_21WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_21WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_21Moves vaughanLift4_21WeightedLeaf0Yes vaughanLift4_21WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_21WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_21WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_21WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_21WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_21WeightedMaskScore a := by decide

private def vaughanLift4_21WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_21WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_21WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 39,48),(.stable 1 30,37),(.stable 2 29,72),(.stable 3 43,3),
  (.stable 3 47,46),(.stable 3 54,15),(.stable 5 43,64),(.stable 6 43,37),
  (.stable 8 43,21),(.stable 8 54,24),(.stable 9 51,64),(.stable 10 51,30),
  (.stable 12 30,35),(.stable 13 29,14),(.stable 14 30,13),(.stable 16 39,24),
  (.stable 16 60,24),(.stable 17 39,25),(.stable 18 60,64),(.stable 20 31,43),
  (.stable 21 60,24),(.stable 24 29,34),(.stable 24 43,30),(.stable 26 58,24),
  (.stable 28 60,24),(.stable 32 29,24),(.stable 32 30,16),(.stable 32 51,24),
  (.stable 32 54,8),(.stable 33 29,16),(.stable 34 55,64),(.stable 35 43,24),
  (.stable 36 54,40),(.stable 38 51,24),(.stable 40 51,28),(.stable 41 29,24),
  (.stable 42 30,24),(.stable 44 39,5),(.lower 46,48),(.stable 48 29,64),
  (.stable 50 51,24),(.stable 52 30,24),(.stable 56 58,24),(.lower 57,12),
  (.join 1 14,11),(.join 1 22,24),(.join 6 11,24),(.join 6 17,3),
  (.join 7 8,3),(.join 7 20,21),(.join 8 19,24),(.join 10 13,10),
  (.join 10 17,24),(.join 12 33,29),(.join 16 37,24),(.join 17 40,12),
  (.join 25 40,24),(.join 33 44,19),(.join 36 49,24),(.present 63,288),
  (.absent 4,72)}

private theorem vaughanLift4_21WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_21WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_21Moves vaughanLift4_21WeightedLeaf1Yes vaughanLift4_21WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_21WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_21WeightedLeaf1Rows<(8:ℤ) := by decide
private theorem vaughanLift4_21WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_21WeightedLeaf1Rows a=(8:ℤ)*vaughanLift4_21WeightedMaskScore a := by decide

theorem vaughanLift4_21Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_21Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_21WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_21_full_move
    rw [vaughanLift4_21_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_21Moves vaughanLift4_21WeightedLeaf0Yes vaughanLift4_21WeightedLeaf0No
      vaughanLift4_21WeightedMaskScore vaughanLift4_21WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_21WeightedLeaf0Valid (by decide) vaughanLift4_21WeightedLeaf0Offset vaughanLift4_21WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_21WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_21WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_21Moves vaughanLift4_21WeightedLeaf1Yes vaughanLift4_21WeightedLeaf1No
      vaughanLift4_21WeightedMaskScore vaughanLift4_21WeightedLeaf1Rows 8 sub cl stable ?_ ?_
      vaughanLift4_21WeightedLeaf1Valid (by decide) vaughanLift4_21WeightedLeaf1Offset vaughanLift4_21WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_21WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_21WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_21Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase21_seeds :
    rankFourRootFamily (rankFourOrbitCode 21)=vaughanLift4_21Seeds := by decide

theorem rankFourCase21_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 21),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_21Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_21Weights A) := by
  rw [rankFourCase21_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_21Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_21Seeds one A a
    rw [vaughanLift4_21_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_21Moves (maskWeightedIntrinsic vaughanLift4_21Weights)
      vaughanLift4_21_moves_bound vaughanLift4_21Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_21Moves (maskWeightedOrdinary vaughanLift4_21Weights)
      vaughanLift4_21_moves_bound vaughanLift4_21Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase21_law
end UnionClosedBoundary
