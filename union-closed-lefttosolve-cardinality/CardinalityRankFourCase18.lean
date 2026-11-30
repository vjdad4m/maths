import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_18Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_18Moves : Finset ℕ := {0,29,30,31,43,
  46,47,51,53,54,
  55,57,59,61,62,
  63}
def vaughanLift4_18Seeds : Finset (Finset (Fin 6)) :=
  ({54,46,30,57,53,
  29,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_18_moves_generated :
    generatedFamily vaughanLift4_18Seeds=vaughanLift4_18Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_18_moves_bound : ∀ t∈vaughanLift4_18Moves,t<2^6 := by decide
theorem vaughanLift4_18_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_18_full_move : (63:ℕ)∈vaughanLift4_18Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_18OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_18Weights (decodeSubset 6 a)

private def vaughanLift4_18OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_18OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_18OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,6),(.stable 0 30,6),(.stable 0 31,12),(.stable 0 43,6),
  (.stable 0 46,6),(.stable 0 47,12),(.stable 0 51,6),(.stable 0 53,6),
  (.stable 0 54,6),(.stable 0 55,12),(.stable 0 57,6),(.stable 0 59,12),
  (.stable 0 61,12),(.stable 0 62,12),(.upper 1,10),(.upper 2,8),
  (.upper 4,8),(.upper 8,10),(.upper 16,8),(.upper 32,10),
  (.upper 36,2),(.upper 42,2),(.upper 48,4),(.join 1 6,2),
  (.join 2 20,2),(.join 2 40,2),(.join 3 20,2),(.join 3 36,4),
  (.join 4 16,4),(.join 5 10,4),(.join 5 32,2),(.join 6 8,2),
  (.join 6 33,2),(.join 7 14,2),(.join 9 18,4),(.join 9 37,2),
  (.join 10 17,2),(.join 12 33,4),(.join 12 48,2),(.join 17 22,4),
  (.join 18 20,2),(.join 20 40,4),(.join 24 34,6),(.present 0,102),
  (.present 63,18)}

private theorem vaughanLift4_18OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_18OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_18Moves vaughanLift4_18OrdinaryLeaf0Yes vaughanLift4_18OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_18OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_18OrdinaryLeaf0Rows<(3:ℤ) := by decide
private theorem vaughanLift4_18OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_18OrdinaryLeaf0Rows a=(3:ℤ)*vaughanLift4_18OrdinaryMaskScore a := by decide

private def vaughanLift4_18OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_18OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_18OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 43,2),(.stable 1 51,2),(.stable 2 57,2),(.stable 4 29,2),
  (.stable 4 30,2),(.stable 4 31,4),(.stable 4 46,2),(.stable 4 47,4),
  (.stable 4 53,2),(.stable 4 54,2),(.stable 4 55,4),(.stable 4 61,4),
  (.stable 4 62,4),(.stable 8 57,2),(.upper 16,2),(.stable 24 43,2),
  (.upper 32,4),(.upper 34,2),(.join 2 16,2),(.join 3 36,2),
  (.join 5 18,2),(.join 6 9,2),(.join 8 48,2),(.join 10 17,2),
  (.join 12 33,2),(.join 18 40,2),(.join 20 56,2),(.present 4,26),
  (.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_18OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_18OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_18Moves vaughanLift4_18OrdinaryLeaf1Yes vaughanLift4_18OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_18OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_18OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_18OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_18OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_18OrdinaryMaskScore a := by decide

private def vaughanLift4_18OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_18OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_18OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,2),(.stable 1 61,2),(.stable 2 29,3),(.stable 2 30,1),
  (.stable 3 43,2),(.stable 5 51,1),(.stable 6 51,2),(.stable 8 47,4),
  (.stable 9 51,2),(.stable 10 46,1),(.stable 12 30,1),(.stable 12 46,1),
  (.lower 15,2),(.stable 16 43,1),(.stable 16 51,1),(.stable 16 53,2),
  (.stable 17 30,1),(.stable 20 51,1),(.lower 23,1),(.stable 24 43,1),
  (.lower 27,1),(.stable 32 29,2),(.stable 32 30,2),(.stable 33 57,2),
  (.stable 34 54,1),(.stable 36 30,2),(.lower 39,2),(.lower 45,2),
  (.stable 48 51,1),(.stable 48 54,1),(.lower 60,1),(.join 5 18,1),
  (.join 10 17,1),(.join 18 40,1),(.join 20 40,1),(.join 24 34,1),
  (.present 63,6),(.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_18OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_18OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_18Moves vaughanLift4_18OrdinaryLeaf2Yes vaughanLift4_18OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_18OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_18OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_18OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_18OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_18OrdinaryMaskScore a := by decide

theorem vaughanLift4_18Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_18Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_18OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_18_full_move
    rw [vaughanLift4_18_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_18Moves vaughanLift4_18OrdinaryLeaf0Yes vaughanLift4_18OrdinaryLeaf0No
      vaughanLift4_18OrdinaryMaskScore vaughanLift4_18OrdinaryLeaf0Rows 3 sub cl stable ?_ ?_
      vaughanLift4_18OrdinaryLeaf0Valid (by decide) vaughanLift4_18OrdinaryLeaf0Offset vaughanLift4_18OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_18OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_18OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_18Moves vaughanLift4_18OrdinaryLeaf1Yes vaughanLift4_18OrdinaryLeaf1No
        vaughanLift4_18OrdinaryMaskScore vaughanLift4_18OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_18OrdinaryLeaf1Valid (by decide) vaughanLift4_18OrdinaryLeaf1Offset vaughanLift4_18OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_18OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_18OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_18Moves vaughanLift4_18OrdinaryLeaf2Yes vaughanLift4_18OrdinaryLeaf2No
        vaughanLift4_18OrdinaryMaskScore vaughanLift4_18OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_18OrdinaryLeaf2Valid (by decide) vaughanLift4_18OrdinaryLeaf2Offset vaughanLift4_18OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_18OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_18OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_18Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_18WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_18Weights (decodeSubset 6 a)

private def vaughanLift4_18WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_18WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_18WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 51,6),(.stable 1 43,6),(.upper 2,6),(.upper 3,6),
  (.stable 4 29,6),(.stable 4 30,6),(.stable 4 31,19),(.stable 4 46,6),
  (.stable 4 47,19),(.stable 4 53,6),(.stable 4 54,6),(.stable 4 55,19),
  (.stable 4 61,19),(.stable 4 62,19),(.upper 5,7),(.upper 6,2),
  (.upper 8,5),(.upper 9,5),(.upper 10,8),(.upper 12,8),
  (.upper 13,3),(.stable 16 43,6),(.upper 17,8),(.upper 18,4),
  (.upper 24,5),(.upper 25,3),(.upper 28,3),(.upper 32,3),
  (.stable 32 57,6),(.upper 34,1),(.stable 34 57,7),(.upper 36,8),
  (.upper 37,2),(.upper 38,3),(.upper 40,2),(.upper 44,1),
  (.upper 48,8),(.upper 50,3),(.upper 52,3),(.join 1 14,3),
  (.join 2 56,3),(.join 3 20,2),(.join 4 41,3),(.join 5 18,1),
  (.join 6 33,6),(.join 7 11,3),(.join 8 19,3),(.join 8 37,1),
  (.join 9 18,3),(.join 16 42,3),(.join 20 40,6),(.join 21 22,3),
  (.join 24 35,3),(.join 26 49,3),(.join 33 44,2),(.present 4,119),
  (.present 63,36)}

private theorem vaughanLift4_18WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_18WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_18Moves vaughanLift4_18WeightedLeaf0Yes vaughanLift4_18WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_18WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_18WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_18WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_18WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_18WeightedMaskScore a := by decide

private def vaughanLift4_18WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_18WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_18WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 43,12),(.stable 1 30,7),(.stable 1 57,8),(.stable 2 29,18),
  (.stable 5 43,10),(.stable 6 43,10),(.stable 8 47,12),(.stable 9 46,6),
  (.stable 9 51,10),(.stable 10 51,14),(.stable 12 30,10),(.stable 13 53,6),
  (.stable 14 29,3),(.lower 15,3),(.stable 16 43,4),(.stable 16 51,8),
  (.stable 17 43,10),(.stable 17 54,6),(.stable 18 53,16),(.stable 20 30,2),
  (.stable 20 31,10),(.stable 21 51,6),(.stable 22 51,6),(.lower 23,2),
  (.stable 24 29,12),(.stable 25 57,4),(.stable 26 46,6),(.stable 32 54,12),
  (.stable 33 29,10),(.stable 34 30,16),(.stable 36 30,6),(.stable 36 51,4),
  (.stable 37 53,6),(.stable 40 30,4),(.stable 40 46,12),(.stable 42 30,6),
  (.stable 44 29,6),(.stable 48 29,16),(.stable 49 53,6),(.stable 50 51,4),
  (.lower 58,10),(.join 1 14,3),(.join 3 20,4),(.join 3 24,4),
  (.join 3 25,2),(.join 3 36,6),(.join 5 41,6),(.join 6 11,6),
  (.join 7 16,6),(.join 8 19,6),(.join 10 50,2),(.join 12 33,6),
  (.join 28 32,6),(.join 35 38,6),(.join 52 56,6),(.present 63,72),
  (.absent 4,18)}

private theorem vaughanLift4_18WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_18WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_18Moves vaughanLift4_18WeightedLeaf1Yes vaughanLift4_18WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_18WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_18WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_18WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_18WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_18WeightedMaskScore a := by decide

theorem vaughanLift4_18Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_18Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_18WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_18_full_move
    rw [vaughanLift4_18_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_18Moves vaughanLift4_18WeightedLeaf0Yes vaughanLift4_18WeightedLeaf0No
      vaughanLift4_18WeightedMaskScore vaughanLift4_18WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_18WeightedLeaf0Valid (by decide) vaughanLift4_18WeightedLeaf0Offset vaughanLift4_18WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_18WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_18WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_18Moves vaughanLift4_18WeightedLeaf1Yes vaughanLift4_18WeightedLeaf1No
      vaughanLift4_18WeightedMaskScore vaughanLift4_18WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_18WeightedLeaf1Valid (by decide) vaughanLift4_18WeightedLeaf1Offset vaughanLift4_18WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_18WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_18WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_18Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase18_seeds :
    rankFourRootFamily (rankFourOrbitCode 18)=vaughanLift4_18Seeds := by decide

theorem rankFourCase18_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 18),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_18Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_18Weights A) := by
  rw [rankFourCase18_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_18Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_18Seeds one A a
    rw [vaughanLift4_18_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_18Moves (maskWeightedIntrinsic vaughanLift4_18Weights)
      vaughanLift4_18_moves_bound vaughanLift4_18Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_18Moves (maskWeightedOrdinary vaughanLift4_18Weights)
      vaughanLift4_18_moves_bound vaughanLift4_18Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase18_law
end UnionClosedBoundary
