import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace
import CardinalitySevenOnSixCases0

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def sevenSix12Weights (i : Fin 6) : ℕ := if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 2 else if i.val=3 then 2 else if i.val=4 then 2 else 1
private def sevenSix12Moves : Finset ℕ := {0,15,23,27,29,30,31,39,47,55,57,59,61,63}
private def sevenSix12Seeds : Finset (Finset (Fin 6)) :=
  ({30,57,29,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix12_moves_generated :
    generatedFamily sevenSix12Seeds=sevenSix12Moves.image (decodeSubset 6) := by decide
private theorem sevenSix12_moves_bound : ∀ t∈sevenSix12Moves,t<2^6 := by decide
private theorem sevenSix12_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix12_full_move : (63:ℕ)∈sevenSix12Moves := by decide
private theorem sevenSix12_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 12)=sevenSix12Seeds := by decide

private def sevenSix12OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix12Weights (decodeSubset 6 a)
private def sevenSix12OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix12OrdLeaf0No : Finset ℕ := ∅
private def sevenSix12OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,5),(.stable 0 23,5),(.stable 0 27,5),(.stable 0 29,5),(.stable 0 30,5),
  (.stable 0 31,9),(.stable 0 39,3),(.stable 0 47,7),(.stable 0 55,7),(.stable 0 57,3),
  (.stable 0 59,7),(.stable 0 61,7),(.stable 32 30,1),(.stable 36 30,5),(.stable 56 30,1),
  (.join 1 24,1),(.join 1 42,1),(.join 2 9,1),(.join 2 49,1),(.join 3 5,1),
  (.join 3 17,1),(.join 3 40,1),(.join 4 9,1),(.join 4 10,3),(.join 4 16,1),
  (.join 4 48,2),(.join 5 48,2),(.join 6 8,2),(.join 6 16,1),(.join 8 18,1),
  (.join 12 16,1),(.join 12 33,2),(.join 14 32,4),(.join 16 35,1),(.join 16 38,1),
  (.join 17 20,1),(.join 17 34,1),(.join 18 40,1),(.join 20 34,2),(.join 20 37,1),
  (.join 24 34,1),(.join 24 50,1),(.join 33 44,1),(.join 34 41,1),(.join 40 52,3),
  (.present 0,57),(.upper 1,5),(.upper 2,5),(.upper 8,4),(.upper 9,1),
  (.upper 16,2),(.upper 18,1),(.upper 32,4),(.upper 33,2),(.upper 46,1),
  (.upper 48,1),(.present 63,11)
}
private theorem sevenSix12OrdLeaf0Valid :
    ∀ e∈sevenSix12OrdLeaf0Rows,validMaskRow (range 64) sevenSix12Moves sevenSix12OrdLeaf0Yes sevenSix12OrdLeaf0No e.1=true := by decide
private theorem sevenSix12OrdLeaf0Offset : maskCertificateOffset sevenSix12OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix12OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix12OrdLeaf0Rows a=(1:ℤ)*sevenSix12OrdScore a := by decide
private def sevenSix12OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix12OrdLeaf1No : Finset ℕ := {0}
private def sevenSix12OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,5),(.stable 1 23,5),(.stable 1 27,5),(.stable 1 29,5),(.stable 1 30,9),
  (.stable 1 39,3),(.stable 1 47,7),(.stable 1 55,7),(.stable 1 57,3),(.stable 1 59,7),
  (.stable 1 61,7),(.stable 2 30,5),(.stable 32 30,2),(.stable 48 30,5),(.join 1 10,2),
  (.join 1 12,1),(.join 1 18,1),(.join 2 4,1),(.join 2 9,1),(.join 3 4,1),
  (.join 3 40,1),(.join 3 49,1),(.join 4 42,1),(.join 5 40,2),(.join 6 8,1),
  (.join 6 16,1),(.join 6 40,1),(.join 6 50,1),(.join 8 38,1),(.join 9 16,1),
  (.join 9 34,1),(.join 10 16,1),(.join 11 32,2),(.join 12 16,2),(.join 16 35,1),
  (.join 16 37,1),(.join 17 20,1),(.join 17 34,1),(.join 18 36,2),(.join 20 33,2),
  (.join 24 34,3),(.join 28 32,1),(.join 36 41,1),(.join 40 52,1),(.join 44 56,1),
  (.absent 0,11),(.present 1,60),(.upper 4,4),(.upper 5,1),(.upper 8,5),
  (.upper 17,1),(.upper 32,4),(.upper 33,3),(.upper 36,2),(.upper 43,1),
  (.present 63,11)
}
private theorem sevenSix12OrdLeaf1Valid :
    ∀ e∈sevenSix12OrdLeaf1Rows,validMaskRow (range 64) sevenSix12Moves sevenSix12OrdLeaf1Yes sevenSix12OrdLeaf1No e.1=true := by decide
private theorem sevenSix12OrdLeaf1Offset : maskCertificateOffset sevenSix12OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix12OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix12OrdLeaf1Rows a=(1:ℤ)*sevenSix12OrdScore a := by decide
private def sevenSix12OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix12OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix12OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,5),(.stable 2 23,5),(.stable 2 27,5),(.stable 2 29,9),(.stable 2 30,5),
  (.stable 2 39,3),(.stable 2 47,7),(.stable 2 55,7),(.stable 2 57,7),(.stable 8 61,7),
  (.stable 16 29,2),(.stable 17 29,3),(.stable 32 30,7),(.stable 32 57,2),(.stable 48 57,1),
  (.join 2 9,1),(.join 2 12,1),(.join 2 20,1),(.join 3 16,1),(.join 3 40,1),
  (.join 4 9,1),(.join 5 20,1),(.join 5 48,1),(.join 6 40,2),(.join 6 48,2),
  (.join 9 16,1),(.join 10 18,1),(.join 10 33,2),(.join 12 16,1),(.join 12 33,1),
  (.join 16 35,1),(.join 16 37,1),(.join 18 36,2),(.join 20 44,1),(.join 24 34,2),
  (.join 24 36,1),(.join 33 50,1),(.join 34 56,1),(.join 36 41,1),(.join 36 49,1),
  (.join 38 40,1),(.join 40 52,1),(.absent 0,11),(.absent 1,7),(.present 2,49),
  (.upper 3,1),(.upper 4,6),(.upper 5,1),(.lower 6,1),(.lower 7,1),
  (.upper 33,1),(.upper 34,2),(.upper 42,1),(.lower 45,1),(.upper 48,1),
  (.lower 51,1),(.upper 54,1),(.present 63,11)
}
private theorem sevenSix12OrdLeaf2Valid :
    ∀ e∈sevenSix12OrdLeaf2Rows,validMaskRow (range 64) sevenSix12Moves sevenSix12OrdLeaf2Yes sevenSix12OrdLeaf2No e.1=true := by decide
private theorem sevenSix12OrdLeaf2Offset : maskCertificateOffset sevenSix12OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix12OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix12OrdLeaf2Rows a=(1:ℤ)*sevenSix12OrdScore a := by decide
private def sevenSix12OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix12OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix12OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 23,6),(.stable 4 23,4),(.stable 4 29,6),(.stable 4 30,2),(.stable 5 39,4),
  (.stable 5 55,2),(.stable 6 27,6),(.stable 8 15,10),(.stable 8 23,2),(.stable 9 29,4),
  (.stable 10 23,6),(.stable 12 30,4),(.stable 12 57,1),(.stable 16 15,4),(.stable 16 27,6),
  (.stable 16 61,3),(.stable 18 27,4),(.stable 20 30,4),(.stable 24 57,3),(.stable 32 15,14),
  (.stable 32 23,4),(.stable 33 29,10),(.stable 34 30,3),(.stable 35 27,2),(.stable 36 23,8),
  (.stable 37 39,2),(.stable 38 30,2),(.stable 40 27,8),(.stable 42 30,2),(.stable 44 30,2),
  (.stable 48 27,4),(.stable 48 30,3),(.stable 48 57,3),(.stable 56 30,2),(.join 4 9,2),
  (.join 8 17,2),(.join 12 16,1),(.join 17 34,4),(.join 18 20,2),(.join 24 34,1),
  (.join 24 36,2),(.join 34 41,2),(.join 40 52,2),(.join 49 50,2),(.absent 0,22),
  (.absent 1,14),(.absent 2,14),(.lower 7,2),(.lower 11,2),(.lower 14,2),
  (.lower 19,2),(.lower 21,2),(.lower 26,2),(.lower 28,1),(.lower 43,4),
  (.lower 45,6),(.lower 46,6),(.lower 53,6),(.lower 54,6),(.lower 58,5),
  (.lower 60,2),(.present 63,22)
}
private theorem sevenSix12OrdLeaf3Valid :
    ∀ e∈sevenSix12OrdLeaf3Rows,validMaskRow (range 64) sevenSix12Moves sevenSix12OrdLeaf3Yes sevenSix12OrdLeaf3No e.1=true := by decide
private theorem sevenSix12OrdLeaf3Offset : maskCertificateOffset sevenSix12OrdLeaf3Rows<(2:ℤ) := by decide
private theorem sevenSix12OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix12OrdLeaf3Rows a=(2:ℤ)*sevenSix12OrdScore a := by decide
private theorem sevenSix12_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix12Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix12OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix12_full_move
    rw [sevenSix12_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix12Moves sevenSix12OrdLeaf0Yes sevenSix12OrdLeaf0No
      sevenSix12OrdScore sevenSix12OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix12OrdLeaf0Valid (by decide) sevenSix12OrdLeaf0Offset sevenSix12OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix12OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix12OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix12Moves sevenSix12OrdLeaf1Yes sevenSix12OrdLeaf1No
        sevenSix12OrdScore sevenSix12OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix12OrdLeaf1Valid (by decide) sevenSix12OrdLeaf1Offset sevenSix12OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix12OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix12OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix12Moves sevenSix12OrdLeaf2Yes sevenSix12OrdLeaf2No
          sevenSix12OrdScore sevenSix12OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix12OrdLeaf2Valid (by decide) sevenSix12OrdLeaf2Offset sevenSix12OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix12OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix12OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix12Moves sevenSix12OrdLeaf3Yes sevenSix12OrdLeaf3No
          sevenSix12OrdScore sevenSix12OrdLeaf3Rows 2 sub cl stable ?_ ?_
          sevenSix12OrdLeaf3Valid (by decide) sevenSix12OrdLeaf3Offset sevenSix12OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix12OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix12OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix12IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix12Weights (decodeSubset 6 a)
private def sevenSix12IntLeaf0Yes : Finset ℕ := {63}
private def sevenSix12IntLeaf0No : Finset ℕ := ∅
private def sevenSix12IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 29,11),(.stable 1 30,16),(.stable 2 29,15),(.stable 2 30,1),(.stable 3 47,13),
  (.stable 4 29,2),(.stable 4 30,14),(.stable 5 15,2),(.stable 5 23,2),(.stable 5 47,5),
  (.stable 6 55,13),(.stable 7 15,2),(.stable 8 59,10),(.stable 9 57,8),(.stable 9 59,5),
  (.stable 10 15,8),(.stable 12 15,5),(.stable 14 30,2),(.stable 16 27,16),(.stable 17 23,13),
  (.stable 18 23,2),(.stable 18 27,1),(.stable 18 39,9),(.stable 19 57,2),(.stable 20 39,2),
  (.stable 24 15,13),(.stable 25 29,2),(.stable 32 15,15),(.stable 33 27,13),(.stable 34 27,3),
  (.stable 34 30,7),(.stable 35 39,8),(.stable 36 30,16),(.stable 38 30,1),(.stable 40 29,18),
  (.stable 41 29,6),(.stable 42 30,4),(.stable 44 29,9),(.stable 48 23,9),(.stable 48 30,4),
  (.stable 50 30,1),(.join 5 28,2),(.join 5 52,2),(.join 8 37,6),(.join 10 48,5),
  (.join 11 41,2),(.join 12 38,8),(.join 13 36,2),(.join 18 56,1),(.join 20 37,3),
  (.join 20 56,8),(.join 21 32,2),(.join 22 34,2),(.join 26 32,2),(.join 33 42,5),
  (.join 34 52,6),(.join 35 41,1),(.join 49 50,8),(.join 49 52,1),(.present 63,66)
}
private theorem sevenSix12IntLeaf0Valid :
    ∀ e∈sevenSix12IntLeaf0Rows,validMaskRow (range 64) sevenSix12Moves sevenSix12IntLeaf0Yes sevenSix12IntLeaf0No e.1=true := by decide
private theorem sevenSix12IntLeaf0Offset : maskCertificateOffset sevenSix12IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix12IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix12IntLeaf0Rows a=(1:ℤ)*sevenSix12IntScore a := by decide
private theorem sevenSix12_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix12Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix12IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix12_full_move
    rw [sevenSix12_top_mask a (sub h)] at m; exact m
  refine linear_mask_certificate (range 64) S sevenSix12Moves sevenSix12IntLeaf0Yes sevenSix12IntLeaf0No
    sevenSix12IntScore sevenSix12IntLeaf0Rows 1 sub cl stable ?_ ?_
    sevenSix12IntLeaf0Valid (by decide) sevenSix12IntLeaf0Offset sevenSix12IntLeaf0Coeff
  · intro a ha
    simp only [sevenSix12IntLeaf0Yes,mem_singleton] at ha
    subst a; exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [sevenSix12IntLeaf0No,notMem_empty] at ha

theorem sevenOnSixCase12_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 12),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix12Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix12Weights A) := by
  rw [sevenSix12_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix12Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix12Seeds one A a
    rw [sevenSix12_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix12Moves (maskWeightedIntrinsic sevenSix12Weights)
      sevenSix12_moves_bound sevenSix12_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix12Moves (maskWeightedOrdinary sevenSix12Weights)
      sevenSix12_moves_bound sevenSix12_ord_mask_law J cl stable⟩

def sevenSix13Weights (i : Fin 6) : ℕ := if i.val=0 then 4 else if i.val=1 then 4 else if i.val=2 then 4 else if i.val=3 then 3 else if i.val=4 then 3 else 3
private def sevenSix13Moves : Finset ℕ := {0,15,23,27,29,31,39,46,47,55,57,59,61,63}
private def sevenSix13Seeds : Finset (Finset (Fin 6)) :=
  ({46,57,29,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix13_moves_generated :
    generatedFamily sevenSix13Seeds=sevenSix13Moves.image (decodeSubset 6) := by decide
private theorem sevenSix13_moves_bound : ∀ t∈sevenSix13Moves,t<2^6 := by decide
private theorem sevenSix13_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix13_full_move : (63:ℕ)∈sevenSix13Moves := by decide
private theorem sevenSix13_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 13)=sevenSix13Seeds := by decide

private def sevenSix13OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix13Weights (decodeSubset 6 a)
private def sevenSix13OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix13OrdLeaf0No : Finset ℕ := ∅
private def sevenSix13OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,9),(.stable 0 23,9),(.stable 0 27,7),(.stable 0 29,7),(.stable 0 31,15),
  (.stable 0 39,9),(.stable 0 46,7),(.stable 0 47,15),(.stable 0 55,15),(.stable 0 57,5),
  (.stable 0 59,13),(.stable 0 61,13),(.stable 16 46,13),(.join 1 4,3),(.join 1 6,3),
  (.join 1 18,1),(.join 1 42,1),(.join 2 4,1),(.join 2 24,1),(.join 2 33,1),
  (.join 2 41,1),(.join 2 49,4),(.join 3 40,2),(.join 3 48,3),(.join 4 17,4),
  (.join 5 32,1),(.join 5 40,4),(.join 5 48,3),(.join 6 8,1),(.join 6 16,1),
  (.join 6 32,1),(.join 9 10,1),(.join 9 12,1),(.join 9 36,3),(.join 10 33,3),
  (.join 10 56,3),(.join 12 18,6),(.join 16 33,1),(.join 17 48,3),(.join 20 34,7),
  (.join 21 32,3),(.join 24 36,4),(.join 24 44,1),(.join 26 28,1),(.join 26 32,1),
  (.join 40 50,1),(.join 49 52,1),(.present 0,103),(.upper 1,5),(.upper 2,5),
  (.upper 4,5),(.upper 8,14),(.upper 9,2),(.upper 24,3),(.upper 25,1),
  (.upper 32,9),(.upper 33,2),(.upper 40,2),(.present 63,21)
}
private theorem sevenSix13OrdLeaf0Valid :
    ∀ e∈sevenSix13OrdLeaf0Rows,validMaskRow (range 64) sevenSix13Moves sevenSix13OrdLeaf0Yes sevenSix13OrdLeaf0No e.1=true := by decide
private theorem sevenSix13OrdLeaf0Offset : maskCertificateOffset sevenSix13OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix13OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix13OrdLeaf0Rows a=(1:ℤ)*sevenSix13OrdScore a := by decide
private def sevenSix13OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix13OrdLeaf1No : Finset ℕ := {0}
private def sevenSix13OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,9),(.stable 1 23,9),(.stable 1 27,7),(.stable 1 29,7),(.stable 1 31,15),
  (.stable 1 39,9),(.stable 1 46,15),(.stable 1 55,15),(.stable 1 57,5),(.stable 1 59,13),
  (.stable 1 61,13),(.stable 2 46,4),(.stable 8 46,2),(.stable 12 46,1),(.stable 16 46,9),
  (.stable 20 46,4),(.join 1 4,4),(.join 1 10,1),(.join 1 12,1),(.join 2 33,1),
  (.join 2 36,1),(.join 2 48,7),(.join 3 4,3),(.join 3 48,2),(.join 4 18,3),
  (.join 4 50,3),(.join 5 17,1),(.join 5 40,2),(.join 5 48,6),(.join 6 24,5),
  (.join 8 52,1),(.join 9 34,7),(.join 10 12,1),(.join 10 20,1),(.join 10 28,1),
  (.join 10 56,3),(.join 12 33,4),(.join 16 32,6),(.join 17 18,1),(.join 17 50,5),
  (.join 18 20,2),(.join 18 40,1),(.join 22 32,4),(.join 24 36,4),(.join 26 42,1),
  (.join 33 36,1),(.join 33 44,1),(.join 36 49,1),(.absent 0,21),(.present 1,110),
  (.upper 8,12),(.upper 25,1),(.upper 32,5),(.upper 40,6),(.upper 41,1),
  (.present 63,21)
}
private theorem sevenSix13OrdLeaf1Valid :
    ∀ e∈sevenSix13OrdLeaf1Rows,validMaskRow (range 64) sevenSix13Moves sevenSix13OrdLeaf1Yes sevenSix13OrdLeaf1No e.1=true := by decide
private theorem sevenSix13OrdLeaf1Offset : maskCertificateOffset sevenSix13OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix13OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix13OrdLeaf1Rows a=(1:ℤ)*sevenSix13OrdScore a := by decide
private def sevenSix13OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix13OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix13OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,9),(.stable 2 23,9),(.stable 2 27,7),(.stable 2 29,15),(.stable 2 39,9),
  (.stable 2 46,7),(.stable 2 47,15),(.stable 2 55,15),(.stable 2 57,13),(.stable 4 29,6),
  (.stable 8 57,5),(.stable 8 61,10),(.stable 12 57,3),(.stable 24 46,9),(.stable 25 29,1),
  (.stable 48 46,4),(.join 2 5,3),(.join 2 9,1),(.join 2 12,1),(.join 2 17,5),
  (.join 2 36,1),(.join 3 40,5),(.join 4 9,1),(.join 4 16,1),(.join 4 18,1),
  (.join 4 49,4),(.join 5 16,1),(.join 5 40,1),(.join 6 48,5),(.join 9 34,2),
  (.join 9 36,2),(.join 10 20,7),(.join 12 16,2),(.join 12 41,1),(.join 16 32,2),
  (.join 16 33,2),(.join 16 42,1),(.join 16 44,1),(.join 17 48,2),(.join 18 33,3),
  (.join 18 40,3),(.join 19 32,4),(.join 20 34,1),(.join 26 56,1),(.join 28 32,2),
  (.join 33 34,1),(.join 33 36,1),(.join 36 50,1),(.join 36 56,2),(.join 49 52,1),
  (.absent 0,21),(.absent 1,13),(.present 2,97),(.upper 9,1),(.upper 16,5),
  (.upper 28,1),(.upper 32,7),(.upper 34,3),(.lower 45,3),(.lower 53,2),
  (.present 63,21)
}
private theorem sevenSix13OrdLeaf2Valid :
    ∀ e∈sevenSix13OrdLeaf2Rows,validMaskRow (range 64) sevenSix13Moves sevenSix13OrdLeaf2Yes sevenSix13OrdLeaf2No e.1=true := by decide
private theorem sevenSix13OrdLeaf2Offset : maskCertificateOffset sevenSix13OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix13OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix13OrdLeaf2Rows a=(1:ℤ)*sevenSix13OrdScore a := by decide
private def sevenSix13OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix13OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix13OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 23,5),(.stable 4 23,4),(.stable 4 29,1),(.stable 4 39,7),(.stable 5 39,2),
  (.stable 5 46,3),(.stable 6 27,5),(.stable 8 15,9),(.stable 8 23,3),(.stable 8 27,3),
  (.stable 9 29,6),(.stable 10 23,7),(.stable 12 39,2),(.stable 12 46,5),(.stable 16 39,12),
  (.stable 16 46,2),(.stable 18 46,7),(.stable 20 39,3),(.stable 24 27,4),(.stable 24 57,2),
  (.stable 25 61,1),(.stable 26 46,1),(.stable 32 15,10),(.stable 32 27,4),(.stable 33 57,3),
  (.stable 36 29,2),(.stable 36 46,1),(.stable 40 27,9),(.stable 41 29,1),(.stable 42 46,1),
  (.stable 48 29,9),(.stable 56 46,3),(.join 4 9,1),(.join 16 44,1),(.join 17 34,7),
  (.join 20 33,3),(.join 20 49,1),(.join 24 36,3),(.join 28 32,1),(.join 33 36,1),
  (.join 50 52,1),(.absent 0,21),(.absent 1,13),(.absent 2,13),(.lower 7,3),
  (.lower 11,1),(.lower 14,1),(.lower 19,1),(.lower 21,1),(.lower 22,1),
  (.lower 30,7),(.lower 35,1),(.lower 38,1),(.lower 43,7),(.lower 45,7),
  (.lower 53,3),(.lower 54,6),(.lower 58,5),(.present 63,21)
}
private theorem sevenSix13OrdLeaf3Valid :
    ∀ e∈sevenSix13OrdLeaf3Rows,validMaskRow (range 64) sevenSix13Moves sevenSix13OrdLeaf3Yes sevenSix13OrdLeaf3No e.1=true := by decide
private theorem sevenSix13OrdLeaf3Offset : maskCertificateOffset sevenSix13OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix13OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix13OrdLeaf3Rows a=(1:ℤ)*sevenSix13OrdScore a := by decide
private theorem sevenSix13_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix13Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix13OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix13_full_move
    rw [sevenSix13_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix13Moves sevenSix13OrdLeaf0Yes sevenSix13OrdLeaf0No
      sevenSix13OrdScore sevenSix13OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix13OrdLeaf0Valid (by decide) sevenSix13OrdLeaf0Offset sevenSix13OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix13OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix13OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix13Moves sevenSix13OrdLeaf1Yes sevenSix13OrdLeaf1No
        sevenSix13OrdScore sevenSix13OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix13OrdLeaf1Valid (by decide) sevenSix13OrdLeaf1Offset sevenSix13OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix13OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix13OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix13Moves sevenSix13OrdLeaf2Yes sevenSix13OrdLeaf2No
          sevenSix13OrdScore sevenSix13OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix13OrdLeaf2Valid (by decide) sevenSix13OrdLeaf2Offset sevenSix13OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix13OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix13OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix13Moves sevenSix13OrdLeaf3Yes sevenSix13OrdLeaf3No
          sevenSix13OrdScore sevenSix13OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix13OrdLeaf3Valid (by decide) sevenSix13OrdLeaf3Offset sevenSix13OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix13OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix13OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix13IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix13Weights (decodeSubset 6 a)
private def sevenSix13IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix13IntLeaf0No : Finset ℕ := ∅
private def sevenSix13IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,30),(.stable 0 23,30),(.stable 0 27,21),(.stable 0 29,21),(.stable 0 31,72),
  (.stable 0 39,30),(.stable 0 46,21),(.stable 0 47,72),(.stable 0 55,72),(.stable 0 57,12),
  (.stable 0 59,61),(.stable 0 61,61),(.stable 24 46,21),(.stable 48 46,33),(.join 1 44,7),
  (.join 2 49,14),(.join 6 50,7),(.join 10 33,21),(.join 12 18,7),(.join 13 37,7),
  (.join 14 18,7),(.join 16 35,7),(.join 17 36,14),(.join 18 52,14),(.join 21 36,7),
  (.join 22 26,7),(.join 24 34,12),(.join 28 40,12),(.join 33 44,7),(.join 38 56,7),
  (.present 0,482),(.upper 1,23),(.upper 2,16),(.upper 3,23),(.upper 4,30),
  (.upper 5,23),(.upper 6,16),(.upper 8,33),(.upper 9,28),(.upper 10,7),
  (.upper 11,7),(.upper 12,21),(.upper 16,26),(.upper 17,14),(.upper 19,7),
  (.upper 20,28),(.upper 25,14),(.upper 26,7),(.upper 28,2),(.upper 32,33),
  (.upper 34,16),(.upper 36,7),(.upper 40,21),(.upper 41,14),(.upper 42,14),
  (.upper 50,7),(.upper 56,14),(.present 63,126)
}
private theorem sevenSix13IntLeaf0Valid :
    ∀ e∈sevenSix13IntLeaf0Rows,validMaskRow (range 64) sevenSix13Moves sevenSix13IntLeaf0Yes sevenSix13IntLeaf0No e.1=true := by decide
private theorem sevenSix13IntLeaf0Offset : maskCertificateOffset sevenSix13IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix13IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix13IntLeaf0Rows a=(1:ℤ)*sevenSix13IntScore a := by decide
private def sevenSix13IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix13IntLeaf1No : Finset ℕ := {0}
private def sevenSix13IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,30),(.stable 1 23,30),(.stable 1 27,21),(.stable 1 29,21),(.stable 1 31,72),
  (.stable 1 39,30),(.stable 1 46,72),(.stable 1 55,72),(.stable 1 57,12),(.stable 1 59,61),
  (.stable 1 61,61),(.stable 10 46,12),(.stable 16 46,26),(.stable 18 46,2),(.stable 20 46,3),
  (.join 2 41,7),(.join 5 40,21),(.join 6 48,21),(.join 6 56,2),(.join 10 20,7),
  (.join 10 36,2),(.join 10 38,7),(.join 14 48,7),(.join 16 35,7),(.join 17 36,14),
  (.join 18 40,12),(.join 18 44,14),(.join 21 32,7),(.join 22 56,7),(.join 26 28,14),
  (.join 33 42,14),(.join 33 50,14),(.join 36 56,12),(.absent 0,21),(.present 1,452),
  (.upper 2,23),(.upper 3,23),(.upper 4,30),(.upper 5,2),(.upper 8,33),
  (.upper 9,28),(.upper 11,7),(.upper 12,28),(.upper 13,7),(.upper 17,14),
  (.upper 19,7),(.upper 20,18),(.upper 24,33),(.upper 25,14),(.upper 32,26),
  (.upper 34,28),(.upper 37,7),(.upper 41,7),(.upper 48,5),(.upper 49,14),
  (.upper 52,14),(.present 63,126)
}
private theorem sevenSix13IntLeaf1Valid :
    ∀ e∈sevenSix13IntLeaf1Rows,validMaskRow (range 64) sevenSix13Moves sevenSix13IntLeaf1Yes sevenSix13IntLeaf1No e.1=true := by decide
private theorem sevenSix13IntLeaf1Offset : maskCertificateOffset sevenSix13IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix13IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix13IntLeaf1Rows a=(1:ℤ)*sevenSix13IntScore a := by decide
private def sevenSix13IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix13IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix13IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,14),(.stable 2 27,14),(.stable 3 29,18),(.stable 3 39,5),
  (.stable 4 47,30),(.stable 5 23,16),(.stable 6 55,10),(.stable 8 23,33),(.stable 9 15,28),
  (.stable 10 23,7),(.stable 10 46,7),(.stable 12 39,7),(.stable 13 57,7),(.stable 14 46,7),
  (.stable 16 29,21),(.stable 17 39,2),(.stable 17 57,12),(.stable 18 57,7),(.stable 19 27,7),
  (.stable 20 46,28),(.stable 21 57,7),(.stable 22 46,7),(.stable 24 46,15),(.stable 24 59,7),
  (.stable 24 61,11),(.stable 25 15,14),(.stable 26 46,2),(.stable 28 57,14),(.stable 32 15,21),
  (.stable 33 15,7),(.stable 33 29,5),(.stable 33 39,16),(.stable 34 15,7),(.stable 36 23,11),
  (.stable 36 29,17),(.stable 37 39,2),(.stable 38 39,7),(.stable 40 27,33),(.stable 42 27,14),
  (.stable 44 46,7),(.stable 48 23,22),(.stable 49 23,14),(.stable 50 23,14),(.stable 56 46,9),
  (.join 5 44,7),(.join 6 48,12),(.join 6 52,2),(.join 10 41,14),(.join 11 34,7),
  (.join 12 18,21),(.join 16 35,7),(.join 16 37,5),(.join 17 34,14),(.join 26 32,12),
  (.join 52 56,12),(.absent 0,21),(.absent 1,30),(.lower 6,1),(.lower 45,14),
  (.lower 48,1),(.lower 53,16),(.lower 54,7),(.upper 55,1),(.present 63,126)
}
private theorem sevenSix13IntLeaf2Valid :
    ∀ e∈sevenSix13IntLeaf2Rows,validMaskRow (range 64) sevenSix13Moves sevenSix13IntLeaf2Yes sevenSix13IntLeaf2No e.1=true := by decide
private theorem sevenSix13IntLeaf2Offset : maskCertificateOffset sevenSix13IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix13IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix13IntLeaf2Rows a=(1:ℤ)*sevenSix13IntScore a := by decide
private theorem sevenSix13_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix13Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix13IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix13_full_move
    rw [sevenSix13_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix13Moves sevenSix13IntLeaf0Yes sevenSix13IntLeaf0No
      sevenSix13IntScore sevenSix13IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix13IntLeaf0Valid (by decide) sevenSix13IntLeaf0Offset sevenSix13IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix13IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix13IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix13Moves sevenSix13IntLeaf1Yes sevenSix13IntLeaf1No
        sevenSix13IntScore sevenSix13IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix13IntLeaf1Valid (by decide) sevenSix13IntLeaf1Offset sevenSix13IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix13IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix13IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix13Moves sevenSix13IntLeaf2Yes sevenSix13IntLeaf2No
        sevenSix13IntScore sevenSix13IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix13IntLeaf2Valid (by decide) sevenSix13IntLeaf2Offset sevenSix13IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix13IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix13IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase13_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 13),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix13Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix13Weights A) := by
  rw [sevenSix13_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix13Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix13Seeds one A a
    rw [sevenSix13_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix13Moves (maskWeightedIntrinsic sevenSix13Weights)
      sevenSix13_moves_bound sevenSix13_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix13Moves (maskWeightedOrdinary sevenSix13Weights)
      sevenSix13_moves_bound sevenSix13_ord_mask_law J cl stable⟩

def sevenSix14Weights (i : Fin 6) : ℕ := if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 2 else if i.val=3 then 2 else if i.val=4 then 2 else 1
private def sevenSix14Moves : Finset ℕ := {0,15,23,27,29,31,39,46,47,55,58,59,62,63}
private def sevenSix14Seeds : Finset (Finset (Fin 6)) :=
  ({58,46,29,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix14_moves_generated :
    generatedFamily sevenSix14Seeds=sevenSix14Moves.image (decodeSubset 6) := by decide
private theorem sevenSix14_moves_bound : ∀ t∈sevenSix14Moves,t<2^6 := by decide
private theorem sevenSix14_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix14_full_move : (63:ℕ)∈sevenSix14Moves := by decide
private theorem sevenSix14_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 14)=sevenSix14Seeds := by decide

private def sevenSix14OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix14Weights (decodeSubset 6 a)
private def sevenSix14OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix14OrdLeaf0No : Finset ℕ := ∅
private def sevenSix14OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,5),(.stable 0 23,5),(.stable 0 27,5),(.stable 0 29,5),(.stable 0 31,9),
  (.stable 0 39,3),(.stable 0 46,3),(.stable 0 47,7),(.stable 0 55,7),(.stable 0 58,3),
  (.stable 0 59,7),(.stable 0 62,7),(.stable 32 29,3),(.stable 36 29,4),(.join 1 10,1),
  (.join 1 12,1),(.join 1 42,1),(.join 2 4,3),(.join 2 5,1),(.join 2 24,1),
  (.join 2 49,1),(.join 3 17,1),(.join 3 40,1),(.join 4 10,1),(.join 4 33,2),
  (.join 4 56,1),(.join 5 40,2),(.join 6 8,5),(.join 6 16,1),(.join 9 48,3),
  (.join 10 41,1),(.join 12 16,1),(.join 12 52,1),(.join 14 16,2),(.join 14 18,3),
  (.join 16 37,3),(.join 17 20,1),(.join 17 24,1),(.join 20 34,2),(.join 24 36,1),
  (.join 33 44,1),(.join 33 50,1),(.join 35 48,1),(.join 38 48,1),(.present 0,55),
  (.upper 1,4),(.upper 2,1),(.upper 3,1),(.upper 8,2),(.upper 32,6),
  (.upper 33,1),(.upper 34,3),(.upper 40,2),(.present 63,11)
}
private theorem sevenSix14OrdLeaf0Valid :
    ∀ e∈sevenSix14OrdLeaf0Rows,validMaskRow (range 64) sevenSix14Moves sevenSix14OrdLeaf0Yes sevenSix14OrdLeaf0No e.1=true := by decide
private theorem sevenSix14OrdLeaf0Offset : maskCertificateOffset sevenSix14OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix14OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix14OrdLeaf0Rows a=(1:ℤ)*sevenSix14OrdScore a := by decide
private def sevenSix14OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix14OrdLeaf1No : Finset ℕ := {0}
private def sevenSix14OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,5),(.stable 1 23,5),(.stable 1 27,5),(.stable 1 29,5),(.stable 1 31,9),
  (.stable 1 39,3),(.stable 1 46,7),(.stable 1 55,7),(.stable 1 58,7),(.stable 2 62,3),
  (.stable 4 58,2),(.stable 12 46,2),(.stable 32 29,7),(.stable 32 62,2),(.stable 34 58,1),
  (.join 1 18,1),(.join 1 40,2),(.join 1 52,1),(.join 2 9,2),(.join 2 20,1),
  (.join 2 24,1),(.join 3 5,1),(.join 3 48,1),(.join 4 10,1),(.join 4 17,1),
  (.join 4 26,2),(.join 4 40,1),(.join 5 8,1),(.join 5 49,1),(.join 6 8,3),
  (.join 8 17,1),(.join 8 18,2),(.join 9 36,1),(.join 10 33,2),(.join 11 33,1),
  (.join 12 16,1),(.join 14 16,3),(.join 16 35,1),(.join 16 37,1),(.join 16 38,1),
  (.join 17 34,1),(.join 20 40,2),(.join 24 34,2),(.join 33 44,2),(.join 34 48,1),
  (.join 36 42,1),(.join 36 50,2),(.join 36 56,1),(.join 41 48,3),(.absent 0,11),
  (.present 1,50),(.upper 3,1),(.present 63,11)
}
private theorem sevenSix14OrdLeaf1Valid :
    ∀ e∈sevenSix14OrdLeaf1Rows,validMaskRow (range 64) sevenSix14Moves sevenSix14OrdLeaf1Yes sevenSix14OrdLeaf1No e.1=true := by decide
private theorem sevenSix14OrdLeaf1Offset : maskCertificateOffset sevenSix14OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix14OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix14OrdLeaf1Rows a=(1:ℤ)*sevenSix14OrdScore a := by decide
private def sevenSix14OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix14OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix14OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,5),(.stable 2 23,5),(.stable 2 27,5),(.stable 2 29,9),(.stable 2 39,3),
  (.stable 2 46,3),(.stable 2 47,7),(.stable 2 55,7),(.stable 2 58,3),(.stable 2 59,7),
  (.stable 2 62,7),(.stable 8 29,5),(.stable 32 29,7),(.join 2 9,1),(.join 2 16,2),
  (.join 2 41,1),(.join 3 4,1),(.join 3 16,1),(.join 3 40,1),(.join 4 9,1),
  (.join 4 17,1),(.join 5 40,3),(.join 6 8,1),(.join 6 16,1),(.join 6 48,1),
  (.join 8 18,1),(.join 9 16,1),(.join 10 20,3),(.join 12 16,1),(.join 12 18,2),
  (.join 16 37,1),(.join 17 36,1),(.join 17 50,1),(.join 18 35,1),(.join 18 36,1),
  (.join 24 33,3),(.join 33 42,1),(.join 33 52,1),(.join 34 49,1),(.join 36 56,2),
  (.join 38 48,1),(.join 40 48,1),(.join 44 48,1),(.absent 0,11),(.absent 1,7),
  (.present 2,58),(.upper 4,4),(.upper 32,2),(.upper 34,4),(.upper 36,1),
  (.upper 48,1),(.present 63,11)
}
private theorem sevenSix14OrdLeaf2Valid :
    ∀ e∈sevenSix14OrdLeaf2Rows,validMaskRow (range 64) sevenSix14Moves sevenSix14OrdLeaf2Yes sevenSix14OrdLeaf2No e.1=true := by decide
private theorem sevenSix14OrdLeaf2Offset : maskCertificateOffset sevenSix14OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix14OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix14OrdLeaf2Rows a=(1:ℤ)*sevenSix14OrdScore a := by decide
private def sevenSix14OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix14OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix14OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 15,2),(.stable 3 27,1),(.stable 4 23,5),(.stable 4 58,1),(.stable 5 29,3),
  (.stable 6 39,2),(.stable 6 46,1),(.stable 8 23,6),(.stable 8 58,1),(.stable 9 29,2),
  (.stable 10 15,3),(.stable 12 58,1),(.stable 16 15,3),(.stable 16 27,3),(.stable 17 27,1),
  (.stable 18 46,2),(.stable 20 39,2),(.stable 32 15,7),(.stable 32 23,2),(.stable 33 29,2),
  (.stable 34 62,2),(.stable 35 27,1),(.stable 36 23,3),(.stable 36 29,2),(.stable 37 29,1),
  (.stable 38 39,1),(.stable 40 27,2),(.stable 40 29,1),(.stable 40 58,2),(.stable 42 46,1),
  (.stable 44 46,1),(.stable 48 27,4),(.stable 52 46,1),(.stable 56 29,1),(.join 4 9,1),
  (.join 12 16,1),(.join 12 48,1),(.join 17 34,2),(.join 18 20,1),(.join 24 33,3),
  (.join 34 41,1),(.join 49 50,1),(.absent 0,11),(.absent 1,7),(.absent 2,7),
  (.lower 7,1),(.lower 11,1),(.lower 14,1),(.lower 19,1),(.lower 21,1),
  (.lower 25,1),(.lower 26,1),(.lower 30,5),(.lower 43,2),(.lower 45,3),
  (.lower 53,3),(.lower 54,3),(.lower 60,2),(.present 63,11)
}
private theorem sevenSix14OrdLeaf3Valid :
    ∀ e∈sevenSix14OrdLeaf3Rows,validMaskRow (range 64) sevenSix14Moves sevenSix14OrdLeaf3Yes sevenSix14OrdLeaf3No e.1=true := by decide
private theorem sevenSix14OrdLeaf3Offset : maskCertificateOffset sevenSix14OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix14OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix14OrdLeaf3Rows a=(1:ℤ)*sevenSix14OrdScore a := by decide
private theorem sevenSix14_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix14Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix14OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix14_full_move
    rw [sevenSix14_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix14Moves sevenSix14OrdLeaf0Yes sevenSix14OrdLeaf0No
      sevenSix14OrdScore sevenSix14OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix14OrdLeaf0Valid (by decide) sevenSix14OrdLeaf0Offset sevenSix14OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix14OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix14OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix14Moves sevenSix14OrdLeaf1Yes sevenSix14OrdLeaf1No
        sevenSix14OrdScore sevenSix14OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix14OrdLeaf1Valid (by decide) sevenSix14OrdLeaf1Offset sevenSix14OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix14OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix14OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix14Moves sevenSix14OrdLeaf2Yes sevenSix14OrdLeaf2No
          sevenSix14OrdScore sevenSix14OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix14OrdLeaf2Valid (by decide) sevenSix14OrdLeaf2Offset sevenSix14OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix14OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix14OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix14Moves sevenSix14OrdLeaf3Yes sevenSix14OrdLeaf3No
          sevenSix14OrdScore sevenSix14OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix14OrdLeaf3Valid (by decide) sevenSix14OrdLeaf3Offset sevenSix14OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix14OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix14OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix14IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix14Weights (decodeSubset 6 a)
private def sevenSix14IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix14IntLeaf0No : Finset ℕ := ∅
private def sevenSix14IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,17),(.stable 0 23,17),(.stable 0 27,17),(.stable 0 29,17),(.stable 0 31,44),
  (.stable 0 39,8),(.stable 0 46,8),(.stable 0 47,33),(.stable 0 55,33),(.stable 0 58,8),
  (.stable 0 59,33),(.stable 0 62,33),(.stable 52 29,6),(.join 2 52,3),(.join 4 26,2),
  (.join 5 56,9),(.join 8 22,2),(.join 8 49,1),(.join 9 36,8),(.join 9 48,4),
  (.join 12 18,13),(.join 13 48,2),(.join 17 44,9),(.join 20 33,8),(.join 20 34,5),
  (.join 21 40,2),(.join 24 36,8),(.join 24 37,5),(.join 25 40,2),(.join 41 42,8),
  (.join 41 48,1),(.join 49 50,8),(.present 0,257),(.upper 1,16),(.upper 2,13),
  (.upper 3,13),(.upper 4,14),(.upper 5,4),(.upper 6,13),(.upper 7,2),
  (.upper 8,13),(.upper 9,1),(.upper 10,13),(.upper 11,2),(.upper 14,2),
  (.upper 16,16),(.upper 17,4),(.upper 19,2),(.upper 28,2),(.upper 32,19),
  (.upper 33,10),(.upper 34,13),(.upper 35,9),(.upper 36,2),(.upper 37,4),
  (.upper 38,9),(.upper 40,14),(.upper 42,1),(.upper 48,11),(.upper 50,1),
  (.present 63,66)
}
private theorem sevenSix14IntLeaf0Valid :
    ∀ e∈sevenSix14IntLeaf0Rows,validMaskRow (range 64) sevenSix14Moves sevenSix14IntLeaf0Yes sevenSix14IntLeaf0No e.1=true := by decide
private theorem sevenSix14IntLeaf0Offset : maskCertificateOffset sevenSix14IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix14IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix14IntLeaf0Rows a=(1:ℤ)*sevenSix14IntScore a := by decide
private def sevenSix14IntLeaf1Yes : Finset ℕ := {63}
private def sevenSix14IntLeaf1No : Finset ℕ := {0}
private def sevenSix14IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,25),(.stable 2 15,9),(.stable 2 23,23),(.stable 3 23,4),(.stable 3 27,22),
  (.stable 4 27,32),(.stable 5 27,26),(.stable 6 23,6),(.stable 6 27,20),(.stable 7 46,4),
  (.stable 8 23,10),(.stable 9 27,12),(.stable 9 29,14),(.stable 11 58,4),(.stable 12 46,16),
  (.stable 12 58,7),(.stable 13 39,4),(.stable 16 29,20),(.stable 16 39,12),(.stable 18 46,3),
  (.stable 22 39,4),(.stable 24 58,16),(.stable 24 59,10),(.stable 26 46,4),(.stable 32 15,38),
  (.stable 33 27,34),(.stable 34 15,20),(.stable 34 62,16),(.stable 35 39,16),(.stable 37 23,8),
  (.stable 38 58,18),(.stable 40 27,10),(.stable 40 29,26),(.stable 41 29,12),(.stable 42 62,18),
  (.stable 44 29,14),(.stable 48 23,36),(.stable 49 29,14),(.stable 50 27,7),(.stable 52 23,6),
  (.stable 56 27,2),(.join 1 56,7),(.join 8 37,10),(.join 8 52,12),(.join 10 20,26),
  (.join 12 18,3),(.join 14 18,4),(.join 17 36,12),(.join 17 50,9),(.join 17 56,5),
  (.join 18 36,16),(.join 19 49,4),(.join 21 33,2),(.join 21 36,2),(.join 25 56,4),
  (.join 28 44,4),(.join 35 50,2),(.join 36 41,6),(.absent 0,22),(.lower 23,1),
  (.lower 30,1),(.lower 43,16),(.lower 51,1),(.upper 59,1),(.present 63,132)
}
private theorem sevenSix14IntLeaf1Valid :
    ∀ e∈sevenSix14IntLeaf1Rows,validMaskRow (range 64) sevenSix14Moves sevenSix14IntLeaf1Yes sevenSix14IntLeaf1No e.1=true := by decide
private theorem sevenSix14IntLeaf1Offset : maskCertificateOffset sevenSix14IntLeaf1Rows<(2:ℤ) := by decide
private theorem sevenSix14IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix14IntLeaf1Rows a=(2:ℤ)*sevenSix14IntScore a := by decide
private theorem sevenSix14_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix14Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix14IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix14_full_move
    rw [sevenSix14_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix14Moves sevenSix14IntLeaf0Yes sevenSix14IntLeaf0No
      sevenSix14IntScore sevenSix14IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix14IntLeaf0Valid (by decide) sevenSix14IntLeaf0Offset sevenSix14IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix14IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix14IntLeaf0No,notMem_empty] at ha
  ·
    refine linear_mask_certificate (range 64) S sevenSix14Moves sevenSix14IntLeaf1Yes sevenSix14IntLeaf1No
      sevenSix14IntScore sevenSix14IntLeaf1Rows 2 sub cl stable ?_ ?_
      sevenSix14IntLeaf1Valid (by decide) sevenSix14IntLeaf1Offset sevenSix14IntLeaf1Coeff
    · intro a ha
      simp only [sevenSix14IntLeaf1Yes,mem_singleton] at ha
      subst a; exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix14IntLeaf1No,mem_singleton] at ha
      subst a; exact h_0 aS

theorem sevenOnSixCase14_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 14),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix14Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix14Weights A) := by
  rw [sevenSix14_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix14Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix14Seeds one A a
    rw [sevenSix14_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix14Moves (maskWeightedIntrinsic sevenSix14Weights)
      sevenSix14_moves_bound sevenSix14_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix14Moves (maskWeightedOrdinary sevenSix14Weights)
      sevenSix14_moves_bound sevenSix14_ord_mask_law J cl stable⟩

def sevenSix15Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix15Moves : Finset ℕ := {0,15,23,27,29,31,39,47,55,58,59,60,61,62,63}
private def sevenSix15Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,29,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix15_moves_generated :
    generatedFamily sevenSix15Seeds=sevenSix15Moves.image (decodeSubset 6) := by decide
private theorem sevenSix15_moves_bound : ∀ t∈sevenSix15Moves,t<2^6 := by decide
private theorem sevenSix15_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix15_full_move : (63:ℕ)∈sevenSix15Moves := by decide
private theorem sevenSix15_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 15)=sevenSix15Seeds := by decide

private def sevenSix15OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix15Weights (decodeSubset 6 a)
private def sevenSix15OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix15OrdLeaf0No : Finset ℕ := ∅
private def sevenSix15OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 29,2),(.stable 0 31,4),
  (.stable 0 39,2),(.stable 0 47,4),(.stable 0 55,4),(.stable 0 58,2),(.stable 0 59,4),
  (.stable 0 60,2),(.stable 0 61,4),(.stable 0 62,4),(.join 2 20,2),(.join 3 48,2),
  (.join 5 40,2),(.join 6 32,2),(.join 8 38,2),(.join 9 34,2),(.join 12 18,2),
  (.join 17 36,2),(.join 22 32,2),(.join 24 33,2),(.present 0,32),(.upper 1,4),
  (.upper 2,2),(.upper 4,4),(.upper 8,2),(.upper 10,2),(.upper 16,4),
  (.present 63,6)
}
private theorem sevenSix15OrdLeaf0Valid :
    ∀ e∈sevenSix15OrdLeaf0Rows,validMaskRow (range 64) sevenSix15Moves sevenSix15OrdLeaf0Yes sevenSix15OrdLeaf0No e.1=true := by decide
private theorem sevenSix15OrdLeaf0Offset : maskCertificateOffset sevenSix15OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix15OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix15OrdLeaf0Rows a=(1:ℤ)*sevenSix15OrdScore a := by decide
private def sevenSix15OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix15OrdLeaf1No : Finset ℕ := {0}
private def sevenSix15OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 29,2),(.stable 1 31,4),
  (.stable 1 39,2),(.stable 1 47,4),(.stable 1 55,4),(.stable 1 58,4),(.stable 1 60,4),
  (.stable 2 58,2),(.stable 2 60,2),(.stable 4 58,2),(.stable 4 60,2),(.join 1 32,1),
  (.join 3 40,1),(.join 3 41,1),(.join 5 48,2),(.join 6 16,1),(.join 6 40,1),
  (.join 9 32,1),(.join 9 36,1),(.join 10 20,1),(.join 10 36,1),(.join 12 18,1),
  (.join 12 33,1),(.join 17 34,2),(.join 18 32,1),(.join 20 50,1),(.join 22 32,1),
  (.join 24 33,2),(.absent 0,6),(.present 1,27),(.upper 8,4),(.upper 16,3),
  (.present 63,6)
}
private theorem sevenSix15OrdLeaf1Valid :
    ∀ e∈sevenSix15OrdLeaf1Rows,validMaskRow (range 64) sevenSix15Moves sevenSix15OrdLeaf1Yes sevenSix15OrdLeaf1No e.1=true := by decide
private theorem sevenSix15OrdLeaf1Offset : maskCertificateOffset sevenSix15OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix15OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix15OrdLeaf1Rows a=(1:ℤ)*sevenSix15OrdScore a := by decide
private def sevenSix15OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix15OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix15OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 27,2),(.stable 4 27,4),(.stable 5 39,2),
  (.stable 6 58,1),(.stable 8 39,4),(.stable 9 58,2),(.stable 12 58,2),(.stable 16 29,2),
  (.stable 16 39,2),(.stable 18 58,2),(.stable 20 60,2),(.stable 24 61,1),(.stable 32 23,2),
  (.stable 32 27,2),(.stable 33 29,1),(.stable 40 29,2),(.stable 48 62,1),(.join 6 48,1),
  (.join 10 36,2),(.join 17 34,2),(.join 24 33,1),(.absent 0,6),(.absent 1,4),
  (.lower 30,2),(.lower 43,2),(.lower 45,2),(.lower 53,2),(.lower 54,1),
  (.lower 57,1),(.present 63,6)
}
private theorem sevenSix15OrdLeaf2Valid :
    ∀ e∈sevenSix15OrdLeaf2Rows,validMaskRow (range 64) sevenSix15Moves sevenSix15OrdLeaf2Yes sevenSix15OrdLeaf2No e.1=true := by decide
private theorem sevenSix15OrdLeaf2Offset : maskCertificateOffset sevenSix15OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix15OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix15OrdLeaf2Rows a=(1:ℤ)*sevenSix15OrdScore a := by decide
private theorem sevenSix15_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix15Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix15OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix15_full_move
    rw [sevenSix15_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix15Moves sevenSix15OrdLeaf0Yes sevenSix15OrdLeaf0No
      sevenSix15OrdScore sevenSix15OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix15OrdLeaf0Valid (by decide) sevenSix15OrdLeaf0Offset sevenSix15OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix15OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix15OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix15Moves sevenSix15OrdLeaf1Yes sevenSix15OrdLeaf1No
        sevenSix15OrdScore sevenSix15OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix15OrdLeaf1Valid (by decide) sevenSix15OrdLeaf1Offset sevenSix15OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix15OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix15OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix15Moves sevenSix15OrdLeaf2Yes sevenSix15OrdLeaf2No
        sevenSix15OrdScore sevenSix15OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix15OrdLeaf2Valid (by decide) sevenSix15OrdLeaf2Offset sevenSix15OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix15OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix15OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix15IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix15Weights (decodeSubset 6 a)
private def sevenSix15IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix15IntLeaf0No : Finset ℕ := ∅
private def sevenSix15IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 29,6),(.stable 0 31,19),
  (.stable 0 39,6),(.stable 0 47,19),(.stable 0 55,19),(.stable 0 58,6),(.stable 0 59,19),
  (.stable 0 60,6),(.stable 0 61,19),(.stable 0 62,19),(.join 1 44,3),(.join 2 41,3),
  (.join 2 52,3),(.join 3 48,3),(.join 6 40,3),(.join 8 38,3),(.join 9 56,3),
  (.join 12 26,3),(.join 12 37,3),(.join 14 28,3),(.join 17 36,3),(.join 21 36,3),
  (.join 22 32,3),(.join 33 42,3),(.join 35 50,3),(.join 40 49,3),(.present 0,150),
  (.upper 1,6),(.upper 2,3),(.upper 3,5),(.upper 4,9),(.upper 5,8),
  (.upper 6,5),(.upper 7,3),(.upper 8,6),(.upper 9,5),(.upper 10,8),
  (.upper 11,3),(.upper 12,2),(.upper 13,3),(.upper 16,9),(.upper 17,5),
  (.upper 18,8),(.upper 19,3),(.upper 20,8),(.upper 24,8),(.upper 25,3),
  (.upper 32,6),(.upper 33,5),(.upper 34,8),(.upper 36,2),(.upper 40,2),
  (.upper 48,5),(.present 63,36)
}
private theorem sevenSix15IntLeaf0Valid :
    ∀ e∈sevenSix15IntLeaf0Rows,validMaskRow (range 64) sevenSix15Moves sevenSix15IntLeaf0Yes sevenSix15IntLeaf0No e.1=true := by decide
private theorem sevenSix15IntLeaf0Offset : maskCertificateOffset sevenSix15IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix15IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix15IntLeaf0Rows a=(1:ℤ)*sevenSix15IntScore a := by decide
private def sevenSix15IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix15IntLeaf1No : Finset ℕ := {0}
private def sevenSix15IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 29,6),(.stable 1 31,19),
  (.stable 1 39,6),(.stable 1 47,19),(.stable 1 55,19),(.stable 1 58,19),(.stable 1 60,19),
  (.stable 2 60,9),(.stable 4 58,7),(.stable 4 60,2),(.stable 8 60,2),(.stable 50 58,3),
  (.join 1 42,3),(.join 3 48,5),(.join 6 24,4),(.join 6 56,3),(.join 9 36,1),
  (.join 10 28,2),(.join 10 36,6),(.join 12 33,2),(.join 16 38,3),(.join 16 41,3),
  (.join 18 36,1),(.join 20 34,2),(.join 20 37,3),(.join 20 40,2),(.join 25 40,3),
  (.join 26 48,3),(.join 33 44,3),(.join 33 52,3),(.join 34 49,1),(.join 35 40,3),
  (.absent 0,6),(.present 1,119),(.upper 3,3),(.upper 5,8),(.upper 6,1),
  (.upper 7,3),(.upper 8,7),(.upper 9,7),(.upper 11,3),(.upper 12,6),
  (.upper 13,3),(.upper 14,3),(.upper 16,3),(.upper 17,8),(.upper 18,7),
  (.upper 19,3),(.upper 20,1),(.upper 21,3),(.upper 22,3),(.upper 24,4),
  (.upper 28,1),(.upper 32,9),(.upper 34,5),(.upper 49,2),(.present 63,36)
}
private theorem sevenSix15IntLeaf1Valid :
    ∀ e∈sevenSix15IntLeaf1Rows,validMaskRow (range 64) sevenSix15Moves sevenSix15IntLeaf1Yes sevenSix15IntLeaf1No e.1=true := by decide
private theorem sevenSix15IntLeaf1Offset : maskCertificateOffset sevenSix15IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix15IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix15IntLeaf1Rows a=(1:ℤ)*sevenSix15IntScore a := by decide
private def sevenSix15IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix15IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix15IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,6),(.stable 2 23,3),(.stable 3 23,3),(.stable 4 27,9),(.stable 5 27,5),
  (.stable 6 27,5),(.stable 6 39,3),(.stable 7 47,3),(.stable 8 39,7),(.stable 8 59,2),
  (.stable 9 58,7),(.stable 10 59,4),(.stable 10 60,4),(.stable 11 58,3),(.stable 12 58,4),
  (.stable 12 61,4),(.stable 16 29,3),(.stable 18 27,1),(.stable 18 39,2),(.stable 18 60,5),
  (.stable 19 27,3),(.stable 20 39,2),(.stable 20 60,6),(.stable 21 29,3),(.stable 24 27,2),
  (.stable 25 58,3),(.stable 26 58,3),(.stable 28 58,3),(.stable 32 15,9),(.stable 33 29,5),
  (.stable 34 23,4),(.stable 35 39,3),(.stable 36 29,6),(.stable 38 23,3),(.stable 42 60,3),
  (.stable 48 23,8),(.stable 49 29,3),(.stable 56 58,3),(.join 3 40,5),(.join 5 44,3),
  (.join 9 34,1),(.join 13 40,3),(.join 14 16,3),(.join 16 37,3),(.join 17 36,2),
  (.join 17 41,3),(.join 17 50,3),(.join 22 24,3),(.join 24 33,3),(.join 34 52,3),
  (.absent 0,6),(.absent 1,9),(.lower 46,6),(.lower 51,3),(.lower 53,1),
  (.lower 54,3),(.lower 61,1),(.present 63,36)
}
private theorem sevenSix15IntLeaf2Valid :
    ∀ e∈sevenSix15IntLeaf2Rows,validMaskRow (range 64) sevenSix15Moves sevenSix15IntLeaf2Yes sevenSix15IntLeaf2No e.1=true := by decide
private theorem sevenSix15IntLeaf2Offset : maskCertificateOffset sevenSix15IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix15IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix15IntLeaf2Rows a=(1:ℤ)*sevenSix15IntScore a := by decide
private theorem sevenSix15_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix15Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix15IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix15_full_move
    rw [sevenSix15_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix15Moves sevenSix15IntLeaf0Yes sevenSix15IntLeaf0No
      sevenSix15IntScore sevenSix15IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix15IntLeaf0Valid (by decide) sevenSix15IntLeaf0Offset sevenSix15IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix15IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix15IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix15Moves sevenSix15IntLeaf1Yes sevenSix15IntLeaf1No
        sevenSix15IntScore sevenSix15IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix15IntLeaf1Valid (by decide) sevenSix15IntLeaf1Offset sevenSix15IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix15IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix15IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix15Moves sevenSix15IntLeaf2Yes sevenSix15IntLeaf2No
        sevenSix15IntScore sevenSix15IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix15IntLeaf2Valid (by decide) sevenSix15IntLeaf2Offset sevenSix15IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix15IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix15IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase15_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 15),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix15Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix15Weights A) := by
  rw [sevenSix15_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix15Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix15Seeds one A a
    rw [sevenSix15_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix15Moves (maskWeightedIntrinsic sevenSix15Weights)
      sevenSix15_moves_bound sevenSix15_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix15Moves (maskWeightedOrdinary sevenSix15Weights)
      sevenSix15_moves_bound sevenSix15_ord_mask_law J cl stable⟩

#print axioms sevenOnSixCase12_law
#print axioms sevenOnSixCase13_law
#print axioms sevenOnSixCase14_law
#print axioms sevenOnSixCase15_law
end UnionClosedBoundary
