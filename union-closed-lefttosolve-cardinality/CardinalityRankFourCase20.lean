import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_20Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_20Moves : Finset ℕ := {0,30,39,43,45,
  47,51,53,55,57,
  59,60,61,62,63}
def vaughanLift4_20Seeds : Finset (Finset (Fin 6)) :=
  ({60,30,57,53,45,
  51,43,39}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_20_moves_generated :
    generatedFamily vaughanLift4_20Seeds=vaughanLift4_20Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_20_moves_bound : ∀ t∈vaughanLift4_20Moves,t<2^6 := by decide
theorem vaughanLift4_20_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_20_full_move : (63:ℕ)∈vaughanLift4_20Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_20OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_20Weights (decodeSubset 6 a)

private def vaughanLift4_20OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_20OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_20OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,2),(.stable 0 39,2),(.stable 0 43,2),(.stable 0 45,2),
  (.stable 0 47,4),(.stable 0 51,2),(.stable 0 53,2),(.stable 0 55,4),
  (.stable 0 57,2),(.stable 0 59,4),(.stable 0 60,2),(.stable 0 61,4),
  (.stable 0 62,4),(.stable 1 30,3),(.upper 2,1),(.upper 4,2),
  (.upper 8,1),(.upper 16,3),(.upper 32,4),(.upper 33,2),
  (.upper 40,2),(.join 1 2,1),(.join 2 5,1),(.join 2 8,1),
  (.join 3 20,1),(.join 3 24,2),(.join 4 34,2),(.join 5 10,1),
  (.join 6 9,2),(.join 7 16,1),(.join 8 38,2),(.join 10 48,2),
  (.join 12 17,2),(.join 15 20,1),(.join 18 36,2),(.present 0,30),
  (.present 63,6)}

private theorem vaughanLift4_20OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_20OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_20Moves vaughanLift4_20OrdinaryLeaf0Yes vaughanLift4_20OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_20OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_20OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_20OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_20OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_20OrdinaryMaskScore a := by decide

private def vaughanLift4_20OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_20OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_20OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,4),(.stable 2 43,2),(.stable 4 30,2),(.stable 4 39,2),
  (.stable 4 45,2),(.stable 4 47,4),(.stable 4 53,2),(.stable 4 55,4),
  (.stable 4 60,2),(.stable 4 61,4),(.stable 4 62,4),(.stable 8 51,2),
  (.stable 16 43,2),(.upper 32,2),(.stable 32 51,2),(.join 2 48,2),
  (.join 3 12,2),(.join 4 34,2),(.join 5 22,2),(.join 6 16,2),
  (.join 8 50,2),(.join 9 20,2),(.join 10 17,2),(.join 18 36,2),
  (.join 24 33,2),(.join 38 40,2),(.present 4,24),(.present 63,6),
  (.absent 0,6)}

private theorem vaughanLift4_20OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_20OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_20Moves vaughanLift4_20OrdinaryLeaf1Yes vaughanLift4_20OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_20OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_20OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_20OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_20OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_20OrdinaryMaskScore a := by decide

private def vaughanLift4_20OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_20OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_20OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,4),(.stable 2 30,2),(.stable 2 39,2),(.stable 3 43,2),
  (.stable 5 43,2),(.stable 8 39,2),(.stable 8 45,2),(.stable 9 51,2),
  (.stable 10 60,1),(.lower 15,2),(.stable 16 39,2),(.stable 16 43,2),
  (.stable 18 39,2),(.stable 20 60,2),(.lower 23,2),(.stable 24 45,2),
  (.lower 27,2),(.stable 32 30,3),(.stable 32 53,1),(.stable 33 57,2),
  (.stable 34 51,2),(.stable 36 53,1),(.stable 40 53,2),(.lower 46,1),
  (.lower 58,2),(.join 6 48,2),(.join 10 36,1),(.join 12 17,2),
  (.present 63,6),(.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_20OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_20OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_20Moves vaughanLift4_20OrdinaryLeaf2Yes vaughanLift4_20OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_20OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_20OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_20OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_20OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_20OrdinaryMaskScore a := by decide

theorem vaughanLift4_20Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_20Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_20OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_20_full_move
    rw [vaughanLift4_20_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_20Moves vaughanLift4_20OrdinaryLeaf0Yes vaughanLift4_20OrdinaryLeaf0No
      vaughanLift4_20OrdinaryMaskScore vaughanLift4_20OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_20OrdinaryLeaf0Valid (by decide) vaughanLift4_20OrdinaryLeaf0Offset vaughanLift4_20OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_20OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_20OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_20Moves vaughanLift4_20OrdinaryLeaf1Yes vaughanLift4_20OrdinaryLeaf1No
        vaughanLift4_20OrdinaryMaskScore vaughanLift4_20OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_20OrdinaryLeaf1Valid (by decide) vaughanLift4_20OrdinaryLeaf1Offset vaughanLift4_20OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_20OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_20OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_20Moves vaughanLift4_20OrdinaryLeaf2Yes vaughanLift4_20OrdinaryLeaf2No
        vaughanLift4_20OrdinaryMaskScore vaughanLift4_20OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_20OrdinaryLeaf2Valid (by decide) vaughanLift4_20OrdinaryLeaf2Offset vaughanLift4_20OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_20OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_20OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_20Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_20WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_20Weights (decodeSubset 6 a)

private def vaughanLift4_20WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_20WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_20WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 43,3),(.stable 0 57,3),(.stable 1 30,6),(.upper 2,9),
  (.stable 3 30,2),(.stable 4 30,6),(.stable 4 39,6),(.stable 4 45,6),
  (.stable 4 47,19),(.stable 4 53,6),(.stable 4 55,19),(.stable 4 60,6),
  (.stable 4 61,19),(.stable 4 62,19),(.stable 5 30,8),(.upper 6,5),
  (.upper 8,9),(.stable 9 51,5),(.upper 12,2),(.stable 16 43,3),
  (.upper 17,1),(.stable 17 30,1),(.stable 18 43,8),(.upper 20,2),
  (.upper 21,1),(.upper 22,3),(.upper 24,5),(.upper 32,6),
  (.upper 33,5),(.upper 34,2),(.upper 36,8),(.upper 37,3),
  (.upper 40,5),(.upper 41,3),(.upper 48,2),(.upper 56,3),
  (.join 1 50,3),(.join 3 20,6),(.join 6 48,3),(.join 7 13,3),
  (.join 9 14,3),(.join 10 17,3),(.join 10 21,2),(.join 10 48,3),
  (.join 11 16,3),(.join 12 17,3),(.join 12 38,3),(.join 16 35,3),
  (.join 19 40,3),(.join 24 49,3),(.join 25 28,3),(.join 26 32,3),
  (.join 33 42,3),(.join 34 44,3),(.join 34 52,3),(.present 4,97),
  (.present 63,36)}

private theorem vaughanLift4_20WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_20WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_20Moves vaughanLift4_20WeightedLeaf0Yes vaughanLift4_20WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_20WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_20WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_20WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_20WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_20WeightedMaskScore a := by decide

private def vaughanLift4_20WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_20WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_20WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 59,24),(.stable 1 30,27),(.stable 2 45,36),(.stable 3 30,20),
  (.stable 5 30,29),(.stable 5 51,3),(.stable 6 39,16),(.stable 8 39,24),
  (.stable 9 39,16),(.stable 9 51,4),(.stable 10 51,29),(.stable 11 51,12),
  (.stable 12 53,32),(.stable 16 57,23),(.stable 17 51,24),(.stable 18 39,32),
  (.stable 20 39,8),(.stable 21 53,12),(.stable 22 39,12),(.stable 24 30,24),
  (.stable 28 60,7),(.lower 29,7),(.stable 32 30,24),(.stable 32 53,12),
  (.stable 33 39,8),(.stable 33 45,24),(.stable 34 43,12),(.stable 35 53,12),
  (.stable 36 57,21),(.stable 36 60,11),(.stable 37 57,12),(.stable 40 30,32),
  (.stable 41 43,12),(.stable 42 51,7),(.stable 44 60,3),(.lower 46,11),
  (.stable 48 30,20),(.stable 49 45,11),(.stable 49 57,1),(.stable 52 39,9),
  (.stable 52 60,3),(.lower 54,12),(.join 1 26,9),(.join 3 20,12),
  (.join 6 9,12),(.join 6 42,4),(.join 7 16,12),(.join 8 19,12),
  (.join 10 17,3),(.join 13 14,12),(.join 16 42,1),(.join 17 28,5),
  (.join 20 25,12),(.join 24 34,8),(.join 26 34,3),(.join 34 44,9),
  (.join 38 48,12),(.join 50 56,12),(.present 63,144),(.absent 4,36)}

private theorem vaughanLift4_20WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_20WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_20Moves vaughanLift4_20WeightedLeaf1Yes vaughanLift4_20WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_20WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_20WeightedLeaf1Rows<(4:ℤ) := by decide
private theorem vaughanLift4_20WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_20WeightedLeaf1Rows a=(4:ℤ)*vaughanLift4_20WeightedMaskScore a := by decide

theorem vaughanLift4_20Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_20Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_20WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_20_full_move
    rw [vaughanLift4_20_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_20Moves vaughanLift4_20WeightedLeaf0Yes vaughanLift4_20WeightedLeaf0No
      vaughanLift4_20WeightedMaskScore vaughanLift4_20WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_20WeightedLeaf0Valid (by decide) vaughanLift4_20WeightedLeaf0Offset vaughanLift4_20WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_20WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_20WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_20Moves vaughanLift4_20WeightedLeaf1Yes vaughanLift4_20WeightedLeaf1No
      vaughanLift4_20WeightedMaskScore vaughanLift4_20WeightedLeaf1Rows 4 sub cl stable ?_ ?_
      vaughanLift4_20WeightedLeaf1Valid (by decide) vaughanLift4_20WeightedLeaf1Offset vaughanLift4_20WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_20WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_20WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_20Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase20_seeds :
    rankFourRootFamily (rankFourOrbitCode 20)=vaughanLift4_20Seeds := by decide

theorem rankFourCase20_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 20),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_20Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_20Weights A) := by
  rw [rankFourCase20_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_20Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_20Seeds one A a
    rw [vaughanLift4_20_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_20Moves (maskWeightedIntrinsic vaughanLift4_20Weights)
      vaughanLift4_20_moves_bound vaughanLift4_20Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_20Moves (maskWeightedOrdinary vaughanLift4_20Weights)
      vaughanLift4_20_moves_bound vaughanLift4_20Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase20_law
end UnionClosedBoundary
