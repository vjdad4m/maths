import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace


namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_13Weights (i : Fin 6) : ℕ := if i.val=0 then 9 else if i.val=1 then 9 else if i.val=2 then 9 else if i.val=3 then 9 else if i.val=4 then 9 else 11
def vaughanLift4_13Moves : Finset ℕ := {0,30,43,45,47,
  51,53,54,55,58,
  59,60,61,62,63}
def vaughanLift4_13Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,54,30,53,
  45,51,43}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLift4_13_moves_generated :
    generatedFamily vaughanLift4_13Seeds=vaughanLift4_13Moves.image (decodeSubset 6) := by decide
theorem vaughanLift4_13_moves_bound : ∀ t∈vaughanLift4_13Moves,t<2^6 := by decide
theorem vaughanLift4_13_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLift4_13_full_move : (63:ℕ)∈vaughanLift4_13Moves := by decide
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_13OrdinaryMaskScore (a : ℕ) : ℤ := maskWeightedOrdinary vaughanLift4_13Weights (decodeSubset 6 a)

private def vaughanLift4_13OrdinaryLeaf0Yes : Finset ℕ := {63,0}
private def vaughanLift4_13OrdinaryLeaf0No : Finset ℕ := ∅
private def vaughanLift4_13OrdinaryLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 30,16),(.stable 0 43,20),(.stable 0 45,20),(.stable 0 47,38),
  (.stable 0 51,20),(.stable 0 53,20),(.stable 0 54,20),(.stable 0 55,38),
  (.stable 0 58,20),(.stable 0 59,38),(.stable 0 60,20),(.stable 0 61,38),
  (.stable 0 62,38),(.stable 1 30,26),(.upper 2,22),(.upper 4,30),
  (.upper 6,8),(.upper 8,38),(.upper 16,36),(.upper 18,10),
  (.stable 21 30,2),(.upper 24,2),(.upper 32,10),(.upper 36,4),
  (.upper 40,2),(.upper 48,10),(.join 1 24,2),(.join 1 34,8),
  (.join 1 40,2),(.join 2 32,16),(.join 3 12,14),(.join 3 20,4),
  (.join 3 28,2),(.join 4 35,6),(.join 4 40,2),(.join 5 18,4),
  (.join 5 32,2),(.join 5 34,14),(.join 6 17,6),(.join 6 40,6),
  (.join 7 16,2),(.join 9 14,2),(.join 9 20,16),(.join 9 22,2),
  (.join 10 17,12),(.join 10 36,8),(.join 11 18,2),(.join 12 34,6),
  (.join 13 18,2),(.join 17 32,2),(.join 18 48,2),(.join 19 26,2),
  (.join 24 33,16),(.join 25 32,4),(.join 34 36,2),(.join 34 40,2),
  (.join 36 48,2),(.join 40 48,2),(.present 0,290),(.present 63,56)}

private theorem vaughanLift4_13OrdinaryLeaf0Valid :
    ∀ e∈vaughanLift4_13OrdinaryLeaf0Rows,validMaskRow (range 64) vaughanLift4_13Moves vaughanLift4_13OrdinaryLeaf0Yes vaughanLift4_13OrdinaryLeaf0No e.1=true := by decide
private theorem vaughanLift4_13OrdinaryLeaf0Offset : maskCertificateOffset vaughanLift4_13OrdinaryLeaf0Rows<(1:ℤ) := by decide
private theorem vaughanLift4_13OrdinaryLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_13OrdinaryLeaf0Rows a=(1:ℤ)*vaughanLift4_13OrdinaryMaskScore a := by decide

private def vaughanLift4_13OrdinaryLeaf1Yes : Finset ℕ := {63,4}
private def vaughanLift4_13OrdinaryLeaf1No : Finset ℕ := {0}
private def vaughanLift4_13OrdinaryLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,26),(.stable 2 43,8),(.stable 2 59,21),(.stable 4 30,16),
  (.stable 4 45,20),(.stable 4 47,38),(.stable 4 53,20),(.stable 4 54,20),
  (.stable 4 55,38),(.stable 4 60,20),(.stable 4 61,38),(.stable 4 62,38),
  (.upper 8,12),(.stable 8 51,17),(.stable 9 30,6),(.stable 16 51,14),
  (.stable 16 58,20),(.upper 18,11),(.stable 18 51,6),(.upper 20,12),
  (.upper 32,16),(.stable 40 43,12),(.join 1 4,1),(.join 1 6,9),
  (.join 1 22,2),(.join 2 13,2),(.join 2 21,2),(.join 2 32,1),
  (.join 2 36,2),(.join 2 40,2),(.join 3 12,5),(.join 3 20,8),
  (.join 3 36,7),(.join 4 11,2),(.join 4 32,4),(.join 5 10,7),
  (.join 5 24,14),(.join 6 17,4),(.join 6 33,2),(.join 6 44,5),
  (.join 7 32,11),(.join 8 33,2),(.join 8 36,7),(.join 9 48,14),
  (.join 10 17,13),(.join 12 34,15),(.join 14 17,2),(.join 16 33,2),
  (.join 16 40,2),(.join 17 28,1),(.join 18 25,1),(.join 18 32,2),
  (.join 19 26,2),(.join 24 33,6),(.join 25 28,1),(.join 33 34,2),
  (.join 33 36,2),(.join 36 48,2),(.present 4,217),(.present 63,56),
  (.absent 0,56)}

private theorem vaughanLift4_13OrdinaryLeaf1Valid :
    ∀ e∈vaughanLift4_13OrdinaryLeaf1Rows,validMaskRow (range 64) vaughanLift4_13Moves vaughanLift4_13OrdinaryLeaf1Yes vaughanLift4_13OrdinaryLeaf1No e.1=true := by decide
private theorem vaughanLift4_13OrdinaryLeaf1Offset : maskCertificateOffset vaughanLift4_13OrdinaryLeaf1Rows<(1:ℤ) := by decide
private theorem vaughanLift4_13OrdinaryLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_13OrdinaryLeaf1Rows a=(1:ℤ)*vaughanLift4_13OrdinaryMaskScore a := by decide

private def vaughanLift4_13OrdinaryLeaf2Yes : Finset ℕ := {63}
private def vaughanLift4_13OrdinaryLeaf2No : Finset ℕ := {0,4}
private def vaughanLift4_13OrdinaryLeaf2Rows : Finset (LocalMaskRow×ℕ) := {(.stable 1 30,34),(.stable 1 43,4),(.stable 2 30,14),(.stable 2 43,16),
  (.stable 2 45,8),(.stable 3 45,20),(.stable 5 43,10),(.stable 5 45,10),
  (.stable 6 51,5),(.stable 8 45,8),(.stable 8 51,28),(.stable 9 51,10),
  (.stable 10 54,8),(.stable 12 53,20),(.stable 13 45,2),(.stable 14 54,2),
  (.lower 15,4),(.stable 16 45,16),(.stable 16 51,6),(.stable 16 53,6),
  (.stable 16 55,4),(.stable 17 54,3),(.stable 18 58,20),(.stable 20 51,20),
  (.stable 22 30,2),(.lower 23,11),(.stable 24 54,20),(.stable 25 45,2),
  (.lower 27,14),(.lower 29,14),(.stable 32 30,8),(.stable 32 55,6),
  (.stable 32 60,20),(.stable 33 53,14),(.stable 34 51,14),(.lower 35,2),
  (.stable 36 54,4),(.lower 37,2),(.lower 38,2),(.lower 39,20),
  (.lower 41,2),(.lower 42,2),(.lower 44,2),(.lower 46,8),
  (.stable 48 54,16),(.lower 52,2),(.lower 57,6),(.join 6 9,10),
  (.join 6 17,1),(.join 6 19,2),(.join 6 21,2),(.join 7 8,2),
  (.join 10 36,12),(.join 11 26,2),(.join 16 33,2),(.join 16 34,2),
  (.join 16 40,2),(.join 17 28,2),(.join 17 40,14),(.present 63,56),
  (.absent 0,56),(.absent 4,38)}

private theorem vaughanLift4_13OrdinaryLeaf2Valid :
    ∀ e∈vaughanLift4_13OrdinaryLeaf2Rows,validMaskRow (range 64) vaughanLift4_13Moves vaughanLift4_13OrdinaryLeaf2Yes vaughanLift4_13OrdinaryLeaf2No e.1=true := by decide
private theorem vaughanLift4_13OrdinaryLeaf2Offset : maskCertificateOffset vaughanLift4_13OrdinaryLeaf2Rows<(1:ℤ) := by decide
private theorem vaughanLift4_13OrdinaryLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_13OrdinaryLeaf2Rows a=(1:ℤ)*vaughanLift4_13OrdinaryMaskScore a := by decide

theorem vaughanLift4_13Ordinary_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_13Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_13OrdinaryMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_13_full_move
    rw [vaughanLift4_13_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 0∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_13Moves vaughanLift4_13OrdinaryLeaf0Yes vaughanLift4_13OrdinaryLeaf0No
      vaughanLift4_13OrdinaryMaskScore vaughanLift4_13OrdinaryLeaf0Rows 1 sub cl stable ?_ ?_
      vaughanLift4_13OrdinaryLeaf0Valid (by decide) vaughanLift4_13OrdinaryLeaf0Offset vaughanLift4_13OrdinaryLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_13OrdinaryLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_13OrdinaryLeaf0No,notMem_empty] at ha
  · by_cases h1 : 4∈S
    · refine linear_mask_certificate (range 64) S vaughanLift4_13Moves vaughanLift4_13OrdinaryLeaf1Yes vaughanLift4_13OrdinaryLeaf1No
        vaughanLift4_13OrdinaryMaskScore vaughanLift4_13OrdinaryLeaf1Rows 1 sub cl stable ?_ ?_
        vaughanLift4_13OrdinaryLeaf1Valid (by decide) vaughanLift4_13OrdinaryLeaf1Offset vaughanLift4_13OrdinaryLeaf1Coeff
      · intro a ha
        simp only [vaughanLift4_13OrdinaryLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact top
        · exact h1
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_13OrdinaryLeaf1No,mem_singleton] at ha
        subst a
        exact h0 aS
    · refine linear_mask_certificate (range 64) S vaughanLift4_13Moves vaughanLift4_13OrdinaryLeaf2Yes vaughanLift4_13OrdinaryLeaf2No
        vaughanLift4_13OrdinaryMaskScore vaughanLift4_13OrdinaryLeaf2Rows 1 sub cl stable ?_ ?_
        vaughanLift4_13OrdinaryLeaf2Valid (by decide) vaughanLift4_13OrdinaryLeaf2Offset vaughanLift4_13OrdinaryLeaf2Coeff
      · intro a ha
        simp only [vaughanLift4_13OrdinaryLeaf2Yes,mem_singleton] at ha
        subst a
        exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [vaughanLift4_13OrdinaryLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h0 aS
        · exact h1 aS

#print axioms vaughanLift4_13Ordinary_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLift4_13WeightedMaskScore (a : ℕ) : ℤ := maskWeightedIntrinsic vaughanLift4_13Weights (decodeSubset 6 a)

private def vaughanLift4_13WeightedLeaf0Yes : Finset ℕ := {63,4}
private def vaughanLift4_13WeightedLeaf0No : Finset ℕ := ∅
private def vaughanLift4_13WeightedLeaf0Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 58,81),(.stable 0 59,87),(.stable 1 30,94),(.upper 2,255),
  (.stable 4 30,132),(.stable 4 45,186),(.stable 4 47,543),(.stable 4 53,186),
  (.stable 4 54,186),(.stable 4 55,543),(.stable 4 60,186),(.stable 4 61,543),
  (.stable 4 62,543),(.upper 5,198),(.upper 6,171),(.upper 7,37),
  (.upper 8,182),(.stable 9 51,234),(.upper 11,21),(.upper 12,102),
  (.upper 16,102),(.stable 17 30,186),(.stable 18 43,222),(.upper 20,229),
  (.upper 24,171),(.upper 32,132),(.upper 34,36),(.upper 36,186),
  (.upper 38,3),(.upper 40,204),(.upper 42,45),(.stable 48 51,186),
  (.upper 50,63),(.upper 52,63),(.upper 56,3),(.join 1 22,59),
  (.join 1 38,42),(.join 1 56,60),(.join 3 12,132),(.join 3 21,56),
  (.join 3 28,46),(.join 5 16,24),(.join 5 18,12),(.join 6 35,63),
  (.join 7 20,5),(.join 7 37,63),(.join 8 21,73),(.join 10 17,48),
  (.join 10 33,186),(.join 11 16,84),(.join 13 19,105),(.join 14 34,105),
  (.join 16 41,45),(.join 22 25,46),(.join 24 49,63),(.join 25 28,59),
  (.join 26 32,105),(.join 33 38,18),(.join 34 44,63),(.join 36 42,18),
  (.join 41 48,18),(.present 4,2793),(.present 63,1008)}

private theorem vaughanLift4_13WeightedLeaf0Valid :
    ∀ e∈vaughanLift4_13WeightedLeaf0Rows,validMaskRow (range 64) vaughanLift4_13Moves vaughanLift4_13WeightedLeaf0Yes vaughanLift4_13WeightedLeaf0No e.1=true := by decide
private theorem vaughanLift4_13WeightedLeaf0Offset : maskCertificateOffset vaughanLift4_13WeightedLeaf0Rows<(3:ℤ) := by decide
private theorem vaughanLift4_13WeightedLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_13WeightedLeaf0Rows a=(3:ℤ)*vaughanLift4_13WeightedMaskScore a := by decide

private def vaughanLift4_13WeightedLeaf1Yes : Finset ℕ := {63}
private def vaughanLift4_13WeightedLeaf1No : Finset ℕ := {4}
private def vaughanLift4_13WeightedLeaf1Rows : Finset (LocalMaskRow×ℕ) := {(.stable 0 59,112),(.stable 1 30,170),(.stable 2 43,24),(.stable 2 45,146),
  (.stable 3 30,68),(.stable 5 43,136),(.stable 6 58,98),(.stable 8 43,30),
  (.stable 9 30,50),(.stable 9 45,106),(.stable 10 45,23),(.stable 10 51,115),
  (.stable 11 43,70),(.stable 12 53,156),(.stable 13 30,30),(.stable 13 53,22),
  (.stable 14 43,57),(.stable 16 43,128),(.stable 17 45,110),(.stable 17 53,28),
  (.stable 18 51,8),(.stable 18 53,148),(.stable 21 51,70),(.stable 22 54,70),
  (.stable 24 30,58),(.stable 26 30,30),(.stable 26 58,40),(.stable 28 54,70),
  (.stable 32 53,56),(.stable 32 54,20),(.stable 32 60,82),(.stable 33 45,18),
  (.stable 34 51,81),(.stable 36 51,136),(.stable 40 30,60),(.stable 40 53,74),
  (.stable 42 58,42),(.stable 44 60,42),(.lower 46,111),(.stable 48 30,134),
  (.stable 49 53,40),(.stable 50 43,7),(.stable 50 51,35),(.stable 52 51,8),
  (.stable 52 54,34),(.stable 56 58,42),(.join 3 20,88),(.join 5 24,20),
  (.join 6 13,18),(.join 6 35,40),(.join 7 8,70),(.join 8 19,70),
  (.join 10 17,18),(.join 14 34,13),(.join 16 41,42),(.join 20 25,68),
  (.join 24 33,78),(.join 25 48,2),(.join 33 38,40),(.join 34 37,42),
  (.join 35 38,2),(.join 40 49,2),(.present 63,672),(.absent 4,170)}

private theorem vaughanLift4_13WeightedLeaf1Valid :
    ∀ e∈vaughanLift4_13WeightedLeaf1Rows,validMaskRow (range 64) vaughanLift4_13Moves vaughanLift4_13WeightedLeaf1Yes vaughanLift4_13WeightedLeaf1No e.1=true := by decide
private theorem vaughanLift4_13WeightedLeaf1Offset : maskCertificateOffset vaughanLift4_13WeightedLeaf1Rows<(2:ℤ) := by decide
private theorem vaughanLift4_13WeightedLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff vaughanLift4_13WeightedLeaf1Rows a=(2:ℤ)*vaughanLift4_13WeightedMaskScore a := by decide

theorem vaughanLift4_13Weighted_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈vaughanLift4_13Moves,a|||b∈S) :
    0≤∑ a∈S,vaughanLift4_13WeightedMaskScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 vaughanLift4_13_full_move
    rw [vaughanLift4_13_top_mask a (sub h)] at m
    exact m
  by_cases h0 : 4∈S
  · refine linear_mask_certificate (range 64) S vaughanLift4_13Moves vaughanLift4_13WeightedLeaf0Yes vaughanLift4_13WeightedLeaf0No
      vaughanLift4_13WeightedMaskScore vaughanLift4_13WeightedLeaf0Rows 3 sub cl stable ?_ ?_
      vaughanLift4_13WeightedLeaf0Valid (by decide) vaughanLift4_13WeightedLeaf0Offset vaughanLift4_13WeightedLeaf0Coeff
    · intro a ha
      simp only [vaughanLift4_13WeightedLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact top
      · exact h0
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_13WeightedLeaf0No,notMem_empty] at ha
  · refine linear_mask_certificate (range 64) S vaughanLift4_13Moves vaughanLift4_13WeightedLeaf1Yes vaughanLift4_13WeightedLeaf1No
      vaughanLift4_13WeightedMaskScore vaughanLift4_13WeightedLeaf1Rows 2 sub cl stable ?_ ?_
      vaughanLift4_13WeightedLeaf1Valid (by decide) vaughanLift4_13WeightedLeaf1Offset vaughanLift4_13WeightedLeaf1Coeff
    · intro a ha
      simp only [vaughanLift4_13WeightedLeaf1Yes,mem_singleton] at ha
      subst a
      exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [vaughanLift4_13WeightedLeaf1No,mem_singleton] at ha
      subst a
      exact h0 aS

#print axioms vaughanLift4_13Weighted_mask_law
end UnionClosedBoundary

namespace UnionClosedBoundary
open Finset

private theorem rankFourCase13_seeds :
    rankFourRootFamily (rankFourOrbitCode 13)=vaughanLift4_13Seeds := by decide

theorem rankFourCase13_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (rankFourOrbitCode 13),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLift4_13Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLift4_13Weights A) := by
  rw [rankFourCase13_seeds] at one
  have stable : ∀ A∈J,∀ b∈vaughanLift4_13Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLift4_13Seeds one A a
    rw [vaughanLift4_13_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLift4_13Moves (maskWeightedIntrinsic vaughanLift4_13Weights)
      vaughanLift4_13_moves_bound vaughanLift4_13Weighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLift4_13Moves (maskWeightedOrdinary vaughanLift4_13Weights)
      vaughanLift4_13_moves_bound vaughanLift4_13Ordinary_mask_law J cl stable⟩

#print axioms rankFourCase13_law
end UnionClosedBoundary
