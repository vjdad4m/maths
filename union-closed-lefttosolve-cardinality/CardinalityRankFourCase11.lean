import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_11Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def vaughanLift4_11Moves : Finset ℕ := {0,29,30,31,45,
  46,47,51,54,55,
  57,58,59,61,62,
  63}
def vaughanLift4_11Seeds : Finset (Finset (Fin 6)) :=
  ({58,54,46,30,57,
  45,29,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_11_moves_generated :
    generatedFamily vaughanLift4_11Seeds=vaughanLift4_11Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_11_moves_bound : ∀ t∈vaughanLift4_11Moves,t<2^6 := by decide
theorem vaughanLift4_11_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_11_full_move : (63:ℕ)∈vaughanLift4_11Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_11OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_11Weights (decodeSubset 6 a)

private def vaughanLift4_11OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_11OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_11OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 29,2),(.stable 0 30,2),(.stable 0 31,4),(.stable 0 45,2),
  (.stable 0 46,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 54,2),
  (.stable 0 55,4),(.stable 0 57,2),(.stable 0 58,2),(.stable 0 59,4),
  (.stable 0 61,4),(.stable 0 62,4),(.upper 1,2),(.upper 2,2),
  (.upper 4,4),(.upper 8,4),(.upper 16,4),(.upper 18,2),
  (.upper 32,4),(.upper 40,2),(.join 1 2,2),(.join 3 24,2),
  (.join 3 36,2),(.join 5 10,2),(.join 6 17,2),(.join 9 34,2),
  (.join 12 48,2),(.join 20 33,2),(.present 0,34),(.present 63,6)}

private theorem vaughanLift4_11OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_11OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_11Moves vaughanLift4_11OrdinaryLeaf0Yes vaughanLift4_11OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_11OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_11OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_11OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_11OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_11OrdinaryMaskScore a := by decide

private def vaughanLift4_11OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_11OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_11OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 51,2),(.upper 2,1),(.stable 2 58,2),(.stable 4 29,2),
  (.stable 4 30,2),(.stable 4 31,4),(.stable 4 45,2),(.stable 4 46,2),
  (.stable 4 47,4),(.stable 4 54,2),(.stable 4 55,4),(.stable 4 61,4),
  (.stable 4 62,4),(.stable 8 57,2),(.upper 16,3),(.upper 20,1),
  (.stable 24 51,2),(.upper 32,4),(.stable 40 51,2),(.join 1 4,1),
  (.join 1 22,1),(.join 2 13,1),(.join 3 14,1),(.join 3 20,1),
  (.join 5 8,1),(.join 5 34,2),(.join 6 8,1),(.join 6 16,1),
  (.join 9 18,2),(.join 10 33,2),(.join 12 48,2),(.join 17 36,2),
  (.present 4,27),(.present 63,6),(.absent 0,6)}

private theorem vaughanLift4_11OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_11OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_11Moves vaughanLift4_11OrdinaryLeaf1Yes vaughanLift4_11OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_11OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_11OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_11OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_11OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_11OrdinaryMaskScore a := by decide

private def vaughanLift4_11OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_11OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_11OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 29,2),(.stable 1 45,2),(.stable 2 29,4),(.stable 3 45,2),
  (.stable 6 51,1),(.stable 8 54,4),(.stable 9 46,2),(.stable 10 30,1),
  (.stable 12 30,1),(.stable 12 46,1),(.lower 15,1),(.stable 16 51,2),
  (.stable 16 58,2),(.stable 17 54,2),(.stable 18 54,2),(.lower 23,2),
  (.stable 24 51,2),(.lower 27,2),(.stable 32 29,4),(.stable 33 57,1),
  (.stable 34 57,2),(.stable 36 46,1),(.stable 36 51,1),(.lower 39,1),
  (.lower 43,2),(.stable 48 57,1),(.lower 53,1),(.join 5 10,1),
  (.join 5 48,1),(.join 6 33,1),(.join 20 40,2),(.present 63,6),
  (.absent 0,6),(.absent 4,4)}

private theorem vaughanLift4_11OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_11OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_11Moves vaughanLift4_11OrdinaryLeaf2Yes vaughanLift4_11OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_11OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_11OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_11OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_11OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_11OrdinaryMaskScore a := by decide

theorem vaughanLift4_11Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_11Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_11OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_11_full_move
    rw [vaughanLift4_11_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_11Moves vaughanLift4_11OrdinaryLeaf0Yes vaughanLift4_11OrdinaryLeaf0No
      vaughanLift4_11OrdinaryMaskScore vaughanLift4_11OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_11OrdinaryLeaf0Valid (by decide) vaughanLift4_11OrdinaryLeaf0Offset vaughanLift4_11OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_11OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_11OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_11Moves vaughanLift4_11OrdinaryLeaf1Yes vaughanLift4_11OrdinaryLeaf1No
        vaughanLift4_11OrdinaryMaskScore vaughanLift4_11OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_11OrdinaryLeaf1Valid (by decide) vaughanLift4_11OrdinaryLeaf1Offset vaughanLift4_11OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_11OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_11OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_11Moves vaughanLift4_11OrdinaryLeaf2Yes vaughanLift4_11OrdinaryLeaf2No
        vaughanLift4_11OrdinaryMaskScore vaughanLift4_11OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_11OrdinaryLeaf2Valid (by decide) vaughanLift4_11OrdinaryLeaf2Offset vaughanLift4_11OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_11OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_11OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_11Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_11WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_11Weights (decodeSubset 6 a)

private def vaughanLift4_11WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_11WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_11WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.upper 0,2),(.stable 0 57,4),(.stable 1 51,6),(.upper 2,6),
  (.upper 3,2),(.stable 4 29,6),(.stable 4 30,6),(.stable 4 31,19),
  (.stable 4 45,6),(.stable 4 46,6),(.stable 4 47,19),(.stable 4 54,6),
  (.stable 4 55,19),(.stable 4 61,19),(.stable 4 62,19),(.upper 5,8),
  (.upper 6,2),(.upper 8,3),(.upper 9,5),(.upper 10,8),
  (.upper 12,8),(.upper 13,3),(.stable 16 59,9),(.upper 17,5),
  (.upper 18,5),(.upper 22,2),(.upper 24,3),(.upper 25,3),
  (.upper 32,2),(.stable 32 59,7),(.upper 34,8),(.upper 36,5),
  (.upper 38,3),(.upper 40,8),(.upper 48,5),(.upper 52,3),
  (.join 1 14,3),(.join 2 41,3),(.join 3 20,5),(.join 3 22,1),
  (.join 6 33,6),(.join 7 11,3),(.join 8 19,3),(.join 8 35,3),
  (.join 9 18,3),(.join 17 37,3),(.join 20 56,3),(.join 21 36,3),
  (.join 24 33,2),(.join 24 50,3),(.join 26 49,3),(.join 28 44,3),
  (.join 42 48,3),(.present 4,116),(.present 63,36)}

private theorem vaughanLift4_11WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_11WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_11Moves vaughanLift4_11WeightedLeaf0Yes vaughanLift4_11WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_11WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_11WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_11WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_11WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_11WeightedMaskScore a := by decide

private def vaughanLift4_11WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_11WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_11WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 45,48),(.stable 1 30,48),(.stable 2 29,72),(.stable 3 45,35),
  (.stable 5 46,64),(.stable 6 45,5),(.stable 6 46,48),(.stable 8 51,48),
  (.stable 9 51,64),(.stable 10 58,38),(.stable 11 29,13),(.stable 12 54,50),
  (.stable 13 46,24),(.stable 14 30,24),(.lower 15,37),(.stable 16 45,48),
  (.stable 17 51,5),(.stable 17 54,59),(.stable 18 55,64),(.stable 20 31,19),
  (.stable 20 46,21),(.stable 21 51,24),(.stable 24 29,48),(.stable 24 45,5),
  (.stable 28 30,24),(.stable 32 29,33),(.stable 32 30,39),(.stable 33 51,19),
  (.stable 34 30,42),(.stable 35 51,24),(.stable 38 54,5),(.stable 40 51,40),
  (.stable 40 57,24),(.stable 41 57,2),(.stable 42 45,24),(.stable 44 29,24),
  (.stable 48 29,42),(.stable 48 57,22),(.stable 50 54,24),(.stable 52 51,5),
  (.stable 52 54,19),(.stable 56 58,10),(.lower 60,23),(.join 1 22,24),
  (.join 3 36,29),(.join 6 11,11),(.join 7 20,24),(.join 8 19,24),
  (.join 10 33,26),(.join 12 56,14),(.join 16 37,24),(.join 24 36,11),
  (.join 25 26,24),(.join 33 38,19),(.join 34 41,22),(.join 36 49,24),
  (.present 63,288),(.absent 4,72)}

private theorem vaughanLift4_11WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_11WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_11Moves vaughanLift4_11WeightedLeaf1Yes vaughanLift4_11WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_11WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_11WeightedLeaf1Rows<(8:ℤ) := by decide
private theorem vaughanLift4_11WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_11WeightedLeaf1Rows a=(8:ℤ)*vaughanLift4_11WeightedMaskScore a := by decide

theorem vaughanLift4_11Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_11Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_11WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_11_full_move
    rw [vaughanLift4_11_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_11Moves vaughanLift4_11WeightedLeaf0Yes vaughanLift4_11WeightedLeaf0No
      vaughanLift4_11WeightedMaskScore vaughanLift4_11WeightedLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_11WeightedLeaf0Valid (by decide) vaughanLift4_11WeightedLeaf0Offset vaughanLift4_11WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_11WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_11WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_11Moves vaughanLift4_11WeightedLeaf1Yes vaughanLift4_11WeightedLeaf1No
      vaughanLift4_11WeightedMaskScore vaughanLift4_11WeightedLeaf1Rows 8 sub cl stable ?_ ?_
      vaughanLift4_11WeightedLeaf1Valid (by decide) vaughanLift4_11WeightedLeaf1Offset vaughanLift4_11WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_11WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_11WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_11Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase11_seeds :
    rankFourRootFamily (rankFourOrbitCode 11)=vaughanLift4_11Seeds := by decide

theorem rankFourCase11_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 11),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_11Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_11Weights A) := by
  rw [rankFourCase11_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_11Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_11Seeds one A a
    rw [vaughanLift4_11_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_11Moves (maskWeightedIntrinsic vaughanLift4_11Weights)
      vaughanLift4_11_moves_bound vaughanLift4_11Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_11Moves (maskWeightedOrdinary vaughanLift4_11Weights)
      vaughanLift4_11_moves_bound vaughanLift4_11Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase11_law
end UnionClosedBoundary
