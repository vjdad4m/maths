import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_22Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_22Moves : Finset ℕ := {0,29,30,31,39,
  43,47,51,54,55,
  57,59,60,61,62,
  63}
def vaughanLift4_22Seeds : Finset (Finset (Fin 6)) :=
  ({60,54,30,57,29,
  51,43,39}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_22_moves_generated :
    generatedFamily vaughanLift4_22Seeds=vaughanLift4_22Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_22_moves_bound : ∀ t∈vaughanLift4_22Moves,t<2^6 := by decide
theorem vaughanLift4_22_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_22_full_move : (63:ℕ)∈vaughanLift4_22Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_22OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_22Weights (decodeSubset 6 a)

private def vaughanLift4_22OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_22OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_22OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 39,2),
  (.stable 0 43,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 54,2),
  (.stable 0 55,4),(.stable 0 57,2),(.stable 0 59,4),(.stable 0 60,2),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 1,3),(.upper 2,3),
  (.upper 4,3),(.upper 8,3),(.upper 16,4),(.upper 32,3),
  (.upper 53,1),(.upper 58,1),(.join 1 2,1),(.join 3 8,1),
  (.join 3 24,2),(.join 4 11,1),(.join 5 18,1),(.join 5 40,1),
  (.join 6 9,1),(.join 6 17,1),(.join 9 36,1),(.join 10 48,2),
  (.join 12 34,2),(.join 17 36,1),(.join 18 32,1),(.join 20 33,2),
  (.join 40 50,1),(.present 0,34),(.present 63,6)}

private theorem vaughanLift4_22OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_22OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_22Moves vaughanLift4_22OrdinaryLeaf0Yes vaughanLift4_22OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_22OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_22OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_22OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_22OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_22OrdinaryMaskScore a := by decide

private def vaughanLift4_22OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_22OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_22OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 43,2),(.stable 1 51,2),(.stable 2 57,4),(.stable 4 29,2),
  (.stable 4 30,2),(.stable 4 31,4),(.stable 4 39,2),(.stable 4 47,4),
  (.stable 4 54,2),(.stable 4 55,4),(.stable 4 60,2),(.stable 4 61,4),
  (.stable 4 62,4),(.upper 8,4),(.upper 16,4),(.upper 32,4),
  (.stable 48 57,2),(.join 3 20,2),(.join 5 10,2),(.join 6 40,2),
  (.join 9 18,2),(.join 12 33,2),(.join 17 36,2),(.join 24 34,2),
  (.present 4,26),(.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_22OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_22OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_22Moves vaughanLift4_22OrdinaryLeaf1Yes vaughanLift4_22OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_22OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_22OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_22OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_22OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_22OrdinaryMaskScore a := by decide

private def vaughanLift4_22OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_22OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_22OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,2),(.stable 1 60,2),(.stable 2 29,2),(.stable 2 30,2),
  (.stable 3 39,2),(.stable 5 51,2),(.stable 6 51,2),(.stable 8 39,4),
  (.stable 9 43,2),(.stable 12 54,1),(.lower 15,2),(.stable 16 43,2),
  (.stable 16 51,2),(.stable 17 30,2),(.stable 20 60,2),(.lower 23,2),
  (.stable 24 54,2),(.lower 27,2),(.stable 32 29,2),(.stable 32 30,1),
  (.stable 32 57,1),(.stable 33 57,1),(.stable 34 54,2),(.lower 45,1),
  (.stable 48 43,2),(.lower 53,2),(.join 10 36,2),(.join 12 33,1),
  (.join 18 40,2),(.present 63,6),(.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_22OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_22OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_22Moves vaughanLift4_22OrdinaryLeaf2Yes vaughanLift4_22OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_22OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_22OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_22OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_22OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_22OrdinaryMaskScore a := by decide

theorem vaughanLift4_22Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_22Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_22OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_22_full_move
    rw [vaughanLift4_22_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_22Moves vaughanLift4_22OrdinaryLeaf0Yes vaughanLift4_22OrdinaryLeaf0No
      vaughanLift4_22OrdinaryMaskScore vaughanLift4_22OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_22OrdinaryLeaf0Valid (by decide) vaughanLift4_22OrdinaryLeaf0Offset vaughanLift4_22OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_22OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_22OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_22Moves vaughanLift4_22OrdinaryLeaf1Yes vaughanLift4_22OrdinaryLeaf1No
        vaughanLift4_22OrdinaryMaskScore vaughanLift4_22OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_22OrdinaryLeaf1Valid (by decide) vaughanLift4_22OrdinaryLeaf1Offset vaughanLift4_22OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_22OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_22OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_22Moves vaughanLift4_22OrdinaryLeaf2Yes vaughanLift4_22OrdinaryLeaf2No
        vaughanLift4_22OrdinaryMaskScore vaughanLift4_22OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_22OrdinaryLeaf2Valid (by decide) vaughanLift4_22OrdinaryLeaf2Offset vaughanLift4_22OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_22OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_22OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_22Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_22WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_22Weights (decodeSubset 6 a)

private def vaughanLift4_22WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_22WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_22WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 57,3),(.stable 0 59,3),(.stable 1 59,6),(.upper 2,9),
  (.stable 4 29,6),(.stable 4 30,6),(.stable 4 31,19),(.stable 4 39,6),
  (.stable 4 47,19),(.stable 4 54,6),(.stable 4 55,19),(.stable 4 60,6),
  (.stable 4 61,19),(.stable 4 62,19),(.upper 5,7),(.upper 6,8),
  (.upper 8,3),(.upper 9,6),(.upper 12,3),(.upper 13,2),
  (.upper 14,3),(.upper 16,6),(.upper 17,6),(.stable 18 43,1),
  (.stable 18 51,6),(.upper 20,7),(.upper 24,8),(.upper 28,3),
  (.upper 32,9),(.upper 33,1),(.stable 34 57,2),(.upper 38,3),
  (.upper 40,5),(.upper 48,5),(.join 1 22,3),(.join 3 12,5),
  (.join 3 26,3),(.join 5 18,1),(.join 7 11,1),(.join 7 16,2),
  (.join 8 49,3),(.join 8 50,3),(.join 9 36,2),(.join 10 17,2),
  (.join 10 36,6),(.join 11 16,1),(.join 11 48,1),(.join 13 37,1),
  (.join 19 40,3),(.join 20 33,1),(.join 21 52,3),(.join 25 35,3),
  (.join 33 42,3),(.join 33 44,3),(.join 34 41,3),(.join 34 56,3),
  (.join 37 48,2),(.present 4,116),(.present 63,36)}

private theorem vaughanLift4_22WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_22WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_22Moves vaughanLift4_22WeightedLeaf0Yes vaughanLift4_22WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_22WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_22WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_22WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_22WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_22WeightedMaskScore a := by decide

private def vaughanLift4_22WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_22WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_22WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,6),(.stable 0 39,6),(.stable 1 30,6),(.stable 2 29,18),
  (.stable 3 47,10),(.stable 5 43,16),(.stable 6 43,10),(.stable 7 51,3),
  (.stable 8 54,12),(.stable 9 51,16),(.stable 10 43,10),(.stable 12 54,2),
  (.stable 12 60,8),(.stable 13 57,6),(.stable 16 39,13),(.stable 17 39,14),
  (.stable 17 51,2),(.stable 18 51,4),(.stable 18 54,12),(.stable 20 31,14),
  (.stable 21 29,2),(.stable 21 39,2),(.lower 23,3),(.stable 24 29,10),
  (.stable 25 43,6),(.stable 26 43,6),(.stable 28 30,6),(.stable 32 29,12),
  (.stable 32 60,4),(.stable 33 29,4),(.stable 34 30,6),(.stable 34 57,10),
  (.stable 35 51,6),(.stable 36 39,4),(.stable 37 39,2),(.stable 40 39,2),
  (.stable 40 43,2),(.stable 40 57,6),(.stable 41 57,6),(.stable 42 30,6),
  (.stable 48 29,16),(.stable 50 39,6),(.stable 52 30,6),(.stable 56 30,6),
  (.lower 58,12),(.join 1 14,6),(.join 1 22,6),(.join 3 24,6),
  (.join 6 11,6),(.join 7 16,1),(.join 7 20,2),(.join 8 19,6),
  (.join 10 36,6),(.join 12 33,6),(.join 16 37,4),(.join 21 32,2),
  (.join 33 44,6),(.join 36 49,6),(.join 38 40,6),(.present 63,72),
  (.absent 4,18)}

private theorem vaughanLift4_22WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_22WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_22Moves vaughanLift4_22WeightedLeaf1Yes vaughanLift4_22WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_22WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_22WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_22WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_22WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_22WeightedMaskScore a := by decide

theorem vaughanLift4_22Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_22Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_22WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_22_full_move
    rw [vaughanLift4_22_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_22Moves vaughanLift4_22WeightedLeaf0Yes vaughanLift4_22WeightedLeaf0No
      vaughanLift4_22WeightedMaskScore vaughanLift4_22WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_22WeightedLeaf0Valid (by decide) vaughanLift4_22WeightedLeaf0Offset vaughanLift4_22WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_22WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_22WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_22Moves vaughanLift4_22WeightedLeaf1Yes vaughanLift4_22WeightedLeaf1No
      vaughanLift4_22WeightedMaskScore vaughanLift4_22WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_22WeightedLeaf1Valid (by decide) vaughanLift4_22WeightedLeaf1Offset vaughanLift4_22WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_22WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_22WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_22Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase22_seeds :
    rankFourRootFamily (rankFourOrbitCode 22)=vaughanLift4_22Seeds := by decide

theorem rankFourCase22_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 22),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_22Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_22Weights A) := by
  rw [rankFourCase22_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_22Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_22Seeds one A a
    rw [vaughanLift4_22_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_22Moves (maskWeightedIntrinsic vaughanLift4_22Weights)
      vaughanLift4_22_moves_bound vaughanLift4_22Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_22Moves (maskWeightedOrdinary vaughanLift4_22Weights)
      vaughanLift4_22_moves_bound vaughanLift4_22Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase22_law
end UnionClosedBoundary
