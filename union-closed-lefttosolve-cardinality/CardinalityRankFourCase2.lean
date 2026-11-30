import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_2Weights (i : Fin 6) : ℕ := if i.val=0 then 49 else if i.val=1 then 49 else if i.val=2 then 49 else if i.val=3 then 49 else if i.val=4 then 81 else 73
def vaughanLift4_2Moves : Finset ℕ := {0,30,46,51,53,
  54,55,57,58,59,
  60,61,62,63}
def vaughanLift4_2Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,46,30,
  57,53,51}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_2_moves_generated :
    generatedFamily vaughanLift4_2Seeds=vaughanLift4_2Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_2_moves_bound : ∀ t∈vaughanLift4_2Moves,t<2^6 := by decide
theorem vaughanLift4_2_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_2_full_move : (63:ℕ)∈vaughanLift4_2Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_2OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_2Weights (decodeSubset 6 a)

private def vaughanLift4_2OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_2OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_2OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,106),(.stable 0 46,90),(.stable 0 51,154),(.stable 0 53,154),
  (.stable 0 54,154),(.stable 0 55,252),(.stable 0 57,154),(.stable 0 58,154),
  (.stable 0 59,252),(.stable 0 60,154),(.stable 0 61,252),(.stable 0 62,252),
  (.stable 1 30,188),(.upper 2,190),(.stable 3 46,154),(.upper 4,228),
  (.stable 5 30,16),(.upper 6,52),(.upper 8,228),(.upper 10,46),
  (.upper 12,146),(.upper 14,38),(.upper 32,88),(.upper 34,48),
  (.upper 40,46),(.upper 42,8),(.join 1 8,8),(.join 1 22,48),
  (.join 1 44,8),(.join 2 17,8),(.join 2 20,12),(.join 2 48,42),
  (.join 4 17,8),(.join 4 35,8),(.join 4 41,8),(.join 5 24,34),
  (.join 5 34,44),(.join 5 40,60),(.join 6 16,44),(.join 6 17,58),
  (.join 7 36,56),(.join 8 17,8),(.join 8 18,8),(.join 9 18,82),
  (.join 9 20,72),(.join 9 38,8),(.join 10 13,42),(.join 10 33,58),
  (.join 10 37,8),(.join 11 16,24),(.join 11 32,32),(.join 12 16,8),
  (.join 13 32,14),(.join 14 39,18),(.join 16 33,48),(.join 16 34,14),
  (.join 16 36,50),(.join 17 32,8),(.join 20 32,6),(.join 24 32,56),
  (.present 0,1778),(.present 63,350)}

private theorem vaughanLift4_2OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_2OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_2Moves vaughanLift4_2OrdinaryLeaf0Yes vaughanLift4_2OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_2OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_2OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_2OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_2OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_2OrdinaryMaskScore a := by decide

private def vaughanLift4_2OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_2OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_2OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,204),(.stable 1 46,40),(.stable 2 57,252),(.stable 4 30,106),
  (.stable 4 46,90),(.stable 4 53,154),(.stable 4 54,154),(.stable 4 55,252),
  (.stable 4 60,154),(.stable 4 61,252),(.stable 4 62,252),(.stable 5 46,22),
  (.upper 6,142),(.stable 8 57,152),(.stable 8 58,50),(.stable 10 58,36),
  (.stable 11 46,56),(.upper 12,56),(.stable 13 46,56),(.stable 15 46,14),
  (.stable 32 51,154),(.stable 32 57,2),(.stable 40 58,68),(.join 1 24,8),
  (.join 3 16,8),(.join 3 20,80),(.join 3 24,66),(.join 4 18,4),
  (.join 4 32,32),(.join 5 16,8),(.join 5 18,26),(.join 5 24,16),
  (.join 5 34,50),(.join 5 40,24),(.join 5 44,8),(.join 6 16,4),
  (.join 6 37,8),(.join 7 14,24),(.join 7 36,24),(.join 7 38,8),
  (.join 8 35,8),(.join 8 48,42),(.join 9 14,32),(.join 9 18,4),
  (.join 9 26,36),(.join 9 36,58),(.join 9 42,24),(.join 10 16,44),
  (.join 10 32,16),(.join 10 33,50),(.join 10 41,8),(.join 12 16,8),
  (.join 12 17,90),(.join 16 33,56),(.join 16 36,46),(.join 16 40,14),
  (.join 18 34,56),(.join 20 36,10),(.present 4,1198),(.present 63,350),
  (.absent 0,350)}

private theorem vaughanLift4_2OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_2OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_2Moves vaughanLift4_2OrdinaryLeaf1Yes vaughanLift4_2OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_2OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_2OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_2OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_2OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_2OrdinaryMaskScore a := by decide

private def vaughanLift4_2OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_2OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_2OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,204),(.stable 1 46,48),(.stable 2 30,16),(.stable 2 51,154),
  (.stable 2 58,74),(.stable 3 46,64),(.stable 5 46,76),(.stable 5 51,78),
  (.stable 6 51,84),(.stable 8 51,17),(.stable 8 53,39),(.stable 8 54,196),
  (.stable 9 51,81),(.stable 10 51,154),(.stable 12 46,90),(.stable 12 53,64),
  (.stable 13 53,56),(.stable 14 54,56),(.stable 16 53,62),(.stable 16 54,40),
  (.stable 16 58,72),(.stable 17 53,82),(.stable 18 53,90),(.stable 20 53,1),
  (.stable 20 60,89),(.lower 21,8),(.lower 22,8),(.lower 23,106),
  (.stable 24 30,90),(.lower 25,8),(.lower 26,8),(.lower 27,92),
  (.lower 28,8),(.lower 29,106),(.stable 32 57,154),(.stable 32 60,50),
  (.stable 33 53,36),(.stable 34 54,106),(.stable 36 60,7),(.stable 37 57,8),
  (.stable 38 54,8),(.stable 40 53,16),(.stable 42 58,8),(.stable 44 60,8),
  (.lower 45,9),(.stable 48 53,42),(.lower 49,56),(.lower 50,56),
  (.lower 52,56),(.stable 53 57,69),(.lower 56,56),(.join 2 17,8),
  (.join 3 40,90),(.join 6 33,70),(.join 7 11,42),(.join 7 35,2),
  (.join 7 36,12),(.join 9 36,73),(.join 11 16,14),(.join 35 36,6),
  (.join 36 41,8),(.present 63,350),(.absent 0,350),(.absent 4,252)}

private theorem vaughanLift4_2OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_2OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_2Moves vaughanLift4_2OrdinaryLeaf2Yes vaughanLift4_2OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_2OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_2OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_2OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_2OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_2OrdinaryMaskScore a := by decide

theorem vaughanLift4_2Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_2Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_2OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_2_full_move
    rw [vaughanLift4_2_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_2Moves vaughanLift4_2OrdinaryLeaf0Yes vaughanLift4_2OrdinaryLeaf0No
      vaughanLift4_2OrdinaryMaskScore vaughanLift4_2OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_2OrdinaryLeaf0Valid (by decide) vaughanLift4_2OrdinaryLeaf0Offset vaughanLift4_2OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_2OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_2OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_2Moves vaughanLift4_2OrdinaryLeaf1Yes vaughanLift4_2OrdinaryLeaf1No
        vaughanLift4_2OrdinaryMaskScore vaughanLift4_2OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_2OrdinaryLeaf1Valid (by decide) vaughanLift4_2OrdinaryLeaf1Offset vaughanLift4_2OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_2OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_2OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_2Moves vaughanLift4_2OrdinaryLeaf2Yes vaughanLift4_2OrdinaryLeaf2No
        vaughanLift4_2OrdinaryMaskScore vaughanLift4_2OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_2OrdinaryLeaf2Valid (by decide) vaughanLift4_2OrdinaryLeaf2Offset vaughanLift4_2OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_2OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_2OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_2Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_2WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_2Weights (decodeSubset 6 a)

private def vaughanLift4_2WeightedLeaf0Yes : Finset ℕ := {63}
private def vaughanLift4_2WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_2WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,169),(.stable 0 51,181),(.stable 1 30,553),(.stable 2 51,337),
  (.stable 2 53,216),(.stable 3 30,394),(.stable 3 46,138),(.stable 4 51,532),
  (.stable 5 46,204),(.stable 6 51,169),(.stable 6 54,118),(.stable 6 58,273),
  (.stable 7 46,371),(.stable 8 51,428),(.stable 8 53,125),(.stable 9 51,560),
  (.stable 10 54,260),(.stable 10 58,153),(.stable 12 53,330),(.stable 13 53,69),
  (.stable 16 46,350),(.stable 16 53,107),(.stable 17 53,357),(.stable 19 57,147),
  (.stable 20 54,400),(.stable 21 51,147),(.stable 22 51,147),(.stable 24 60,77),
  (.stable 26 30,84),(.stable 28 46,98),(.stable 32 30,230),(.stable 33 60,392),
  (.stable 34 58,365),(.stable 35 57,76),(.stable 36 53,46),(.stable 36 57,92),
  (.stable 36 60,302),(.stable 37 46,19),(.stable 37 53,8),(.stable 40 57,301),
  (.stable 40 60,139),(.stable 44 53,203),(.stable 48 57,217),(.join 3 14,14),
  (.join 3 26,14),(.join 4 48,21),(.join 5 18,302),(.join 5 34,54),
  (.join 10 25,147),(.join 11 17,43),(.join 11 18,98),(.join 11 32,230),
  (.join 12 33,27),(.join 12 41,203),(.join 13 24,302),(.join 14 35,127),
  (.join 14 38,27),(.join 14 42,203),(.join 24 32,21),(.join 26 28,49),
  (.join 33 48,21),(.join 34 48,21),(.join 37 38,176),(.present 63,2100)}

private theorem vaughanLift4_2WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_2WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_2Moves vaughanLift4_2WeightedLeaf0Yes vaughanLift4_2WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_2WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_2WeightedLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_2WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_2WeightedLeaf0Rows a=(1:ℤ)*vaughanLift4_2WeightedMaskScore a := by decide

theorem vaughanLift4_2Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_2Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_2WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_2_full_move
    rw [vaughanLift4_2_top_mask a (sub h)] at m
    exact m
  refine linear_mask_certificate (range 64) S vaughanLift4_2Moves vaughanLift4_2WeightedLeaf0Yes vaughanLift4_2WeightedLeaf0No
    vaughanLift4_2WeightedMaskScore vaughanLift4_2WeightedLeaf0Rows 1 sub cl stable ?_ ?_
    vaughanLift4_2WeightedLeaf0Valid (by decide) vaughanLift4_2WeightedLeaf0Offset vaughanLift4_2WeightedLeaf0Coeff
  · intro a ha
    simp only [vaughanLift4_2WeightedLeaf0Yes,mem_singleton] at ha
    subst a
    exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [vaughanLift4_2WeightedLeaf0No,notMem_empty] at ha

#print axioms vaughanLift4_2Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase2_seeds :
    rankFourRootFamily (rankFourOrbitCode 2)=vaughanLift4_2Seeds := by decide

theorem rankFourCase2_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 2),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_2Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_2Weights A) := by
  rw [rankFourCase2_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_2Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_2Seeds one A a
    rw [vaughanLift4_2_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_2Moves (maskWeightedIntrinsic vaughanLift4_2Weights)
      vaughanLift4_2_moves_bound vaughanLift4_2Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_2Moves (maskWeightedOrdinary vaughanLift4_2Weights)
      vaughanLift4_2_moves_bound vaughanLift4_2Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase2_law
end UnionClosedBoundary
