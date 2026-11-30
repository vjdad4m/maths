import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_19Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_19Moves : Finset ℕ := {0,29,30,31,43,
  45,46,47,51,53,
  54,55,59,61,62,
  63}
def vaughanLift4_19Seeds : Finset (Finset (Fin 6)) :=
  ({54,46,30,53,45,
  29,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_19_moves_generated :
    generatedFamily vaughanLift4_19Seeds=vaughanLift4_19Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_19_moves_bound : ∀ t∈vaughanLift4_19Moves,t<2^6 := by decide
theorem vaughanLift4_19_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_19_full_move : (63:ℕ)∈vaughanLift4_19Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_19OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_19Weights (decodeSubset 6 a)

private def vaughanLift4_19OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_19OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_19OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 43,2),
  (.stable 0 45,2),(.stable 0 46,2),(.stable 0 47,4),(.stable 0 51,2),
  (.stable 0 53,2),(.stable 0 54,2),(.stable 0 55,4),(.stable 0 59,4),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 1,3),(.upper 2,3),
  (.upper 4,4),(.upper 8,3),(.upper 16,1),(.upper 20,2),
  (.upper 32,4),(.upper 33,1),(.upper 50,1),(.join 1 2,1),
  (.join 3 24,1),(.join 3 36,2),(.join 5 18,2),(.join 6 9,2),
  (.join 8 16,1),(.join 10 16,1),(.join 10 17,1),(.join 12 48,2),
  (.join 16 34,1),(.join 17 40,1),(.join 24 33,1),(.join 24 34,1),
  (.join 26 40,1),(.present 0,34),(.present 63,6)}

private theorem vaughanLift4_19OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_19OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_19Moves vaughanLift4_19OrdinaryLeaf0Yes vaughanLift4_19OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_19OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_19OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_19OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_19OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_19OrdinaryMaskScore a := by decide

private def vaughanLift4_19OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_19OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_19OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 43,2),(.stable 1 51,1),(.upper 2,3),(.stable 2 51,1),
  (.stable 4 29,2),(.stable 4 30,2),(.stable 4 31,4),(.stable 4 45,2),
  (.stable 4 46,2),(.stable 4 47,4),(.stable 4 53,2),(.stable 4 54,2),
  (.stable 4 55,4),(.stable 4 61,4),(.stable 4 62,4),(.stable 8 51,2),
  (.upper 16,3),(.upper 20,1),(.upper 32,3),(.upper 36,1),
  (.stable 40 51,2),(.join 1 8,1),(.join 3 20,1),(.join 3 36,1),
  (.join 5 10,2),(.join 6 17,1),(.join 6 33,1),(.join 8 33,1),
  (.join 9 16,1),(.join 9 18,2),(.join 12 48,2),(.join 17 41,1),
  (.join 24 34,2),(.join 25 32,1),(.present 4,28),(.present 63,6),
  (.absent 0,6)}

private theorem vaughanLift4_19OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_19OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_19Moves vaughanLift4_19OrdinaryLeaf1Yes vaughanLift4_19OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_19OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_19OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_19OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_19OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_19OrdinaryMaskScore a := by decide

private def vaughanLift4_19OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_19OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_19OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,2),(.stable 1 53,2),(.stable 2 29,2),(.stable 2 30,2),
  (.stable 3 43,2),(.stable 5 43,2),(.stable 6 51,1),(.stable 6 54,1),
  (.stable 8 45,2),(.stable 8 46,2),(.stable 9 46,2),(.stable 10 51,2),
  (.stable 12 54,1),(.lower 15,2),(.stable 16 43,2),(.stable 16 46,2),
  (.stable 18 46,1),(.stable 18 51,1),(.stable 20 29,2),(.lower 23,2),
  (.lower 27,2),(.stable 32 51,1),(.stable 32 55,3),(.stable 33 29,2),
  (.stable 36 29,2),(.lower 39,2),(.stable 48 54,1),(.lower 60,1),
  (.join 12 48,1),(.join 17 40,2),(.join 24 34,2),(.present 63,6),
  (.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_19OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_19OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_19Moves vaughanLift4_19OrdinaryLeaf2Yes vaughanLift4_19OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_19OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_19OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_19OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_19OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_19OrdinaryMaskScore a := by decide

theorem vaughanLift4_19Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_19Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_19OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_19_full_move
    rw [vaughanLift4_19_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_19Moves vaughanLift4_19OrdinaryLeaf0Yes vaughanLift4_19OrdinaryLeaf0No
      vaughanLift4_19OrdinaryMaskScore vaughanLift4_19OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_19OrdinaryLeaf0Valid (by decide) vaughanLift4_19OrdinaryLeaf0Offset vaughanLift4_19OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_19OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_19OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_19Moves vaughanLift4_19OrdinaryLeaf1Yes vaughanLift4_19OrdinaryLeaf1No
        vaughanLift4_19OrdinaryMaskScore vaughanLift4_19OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_19OrdinaryLeaf1Valid (by decide) vaughanLift4_19OrdinaryLeaf1Offset vaughanLift4_19OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_19OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_19OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_19Moves vaughanLift4_19OrdinaryLeaf2Yes vaughanLift4_19OrdinaryLeaf2No
        vaughanLift4_19OrdinaryMaskScore vaughanLift4_19OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_19OrdinaryLeaf2Valid (by decide) vaughanLift4_19OrdinaryLeaf2Offset vaughanLift4_19OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_19OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_19OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_19Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_19WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_19Weights (decodeSubset 6 a)

private def vaughanLift4_19WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_19WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_19WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 43,6),(.upper 1,7),(.upper 2,5),(.stable 4 29,6),
  (.stable 4 30,6),(.stable 4 31,19),(.stable 4 45,6),(.stable 4 46,6),
  (.stable 4 47,19),(.stable 4 53,6),(.stable 4 54,6),(.stable 4 55,19),
  (.stable 4 61,19),(.stable 4 62,19),(.upper 5,5),(.upper 6,8),
  (.upper 8,6),(.upper 9,3),(.stable 10 51,8),(.upper 13,3),
  (.upper 14,3),(.upper 16,3),(.stable 17 51,4),(.upper 20,4),
  (.upper 21,3),(.upper 22,3),(.upper 24,8),(.upper 28,3),
  (.upper 32,6),(.upper 33,8),(.upper 34,3),(.upper 36,8),
  (.upper 38,3),(.stable 40 51,3),(.upper 44,3),(.upper 48,6),
  (.upper 50,1),(.upper 52,3),(.upper 56,1),(.join 1 56,2),
  (.join 2 25,1),(.join 2 37,3),(.join 3 12,6),(.join 3 50,2),
  (.join 4 19,3),(.join 5 18,3),(.join 7 32,3),(.join 8 34,3),
  (.join 9 18,5),(.join 11 49,3),(.join 12 48,2),(.join 16 42,6),
  (.join 17 40,1),(.join 17 41,3),(.join 20 40,4),(.join 25 34,2),
  (.join 26 35,3),(.present 4,125),(.present 63,36)}

private theorem vaughanLift4_19WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_19WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_19Moves vaughanLift4_19WeightedLeaf0Yes vaughanLift4_19WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_19WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_19WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_19WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_19WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_19WeightedMaskScore a := by decide

private def vaughanLift4_19WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_19WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_19WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 45,12),(.stable 1 30,15),(.stable 2 29,18),(.stable 3 53,2),
  (.stable 5 43,12),(.stable 6 43,10),(.stable 7 51,6),(.stable 8 46,2),
  (.stable 8 47,10),(.stable 9 51,16),(.stable 10 43,12),(.stable 11 45,6),
  (.stable 12 30,10),(.stable 14 29,5),(.stable 14 54,1),(.stable 16 43,8),
  (.stable 17 43,12),(.stable 18 46,12),(.stable 18 53,4),(.stable 20 51,10),
  (.stable 21 45,6),(.stable 22 30,2),(.stable 22 46,3),(.lower 23,11),
  (.stable 24 29,6),(.stable 24 45,10),(.stable 28 29,6),(.stable 32 54,12),
  (.stable 33 51,6),(.stable 33 53,10),(.stable 34 30,8),(.stable 35 51,6),
  (.stable 36 30,8),(.stable 37 53,6),(.stable 38 51,6),(.stable 40 46,10),
  (.stable 41 51,2),(.stable 44 29,6),(.stable 48 29,16),(.stable 49 53,6),
  (.stable 50 30,6),(.stable 53 51,10),(.lower 57,2),(.lower 58,2),
  (.join 1 22,1),(.join 1 26,2),(.join 3 12,6),(.join 3 36,8),
  (.join 5 34,4),(.join 6 13,6),(.join 8 19,6),(.join 10 17,4),
  (.join 16 41,4),(.join 16 42,6),(.join 20 40,6),(.join 25 32,6),
  (.join 26 34,4),(.join 52 56,6),(.present 63,72),(.absent 4,18)}

private theorem vaughanLift4_19WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_19WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_19Moves vaughanLift4_19WeightedLeaf1Yes vaughanLift4_19WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_19WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_19WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_19WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_19WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_19WeightedMaskScore a := by decide

theorem vaughanLift4_19Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_19Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_19WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_19_full_move
    rw [vaughanLift4_19_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_19Moves vaughanLift4_19WeightedLeaf0Yes vaughanLift4_19WeightedLeaf0No
      vaughanLift4_19WeightedMaskScore vaughanLift4_19WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_19WeightedLeaf0Valid (by decide) vaughanLift4_19WeightedLeaf0Offset vaughanLift4_19WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_19WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_19WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_19Moves vaughanLift4_19WeightedLeaf1Yes vaughanLift4_19WeightedLeaf1No
      vaughanLift4_19WeightedMaskScore vaughanLift4_19WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_19WeightedLeaf1Valid (by decide) vaughanLift4_19WeightedLeaf1Offset vaughanLift4_19WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_19WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_19WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_19Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase19_seeds :
    rankFourRootFamily (rankFourOrbitCode 19)=vaughanLift4_19Seeds := by decide

theorem rankFourCase19_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 19),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_19Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_19Weights A) := by
  rw [rankFourCase19_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_19Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_19Seeds one A a
    rw [vaughanLift4_19_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_19Moves (maskWeightedIntrinsic vaughanLift4_19Weights)
      vaughanLift4_19_moves_bound vaughanLift4_19Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_19Moves (maskWeightedOrdinary vaughanLift4_19Weights)
      vaughanLift4_19_moves_bound vaughanLift4_19Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase19_law
end UnionClosedBoundary
