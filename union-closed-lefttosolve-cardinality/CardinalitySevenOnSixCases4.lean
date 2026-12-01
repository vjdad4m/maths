import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace
import CardinalitySevenOnSixCases0

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def sevenSix16Weights (i : Fin 6) : ℕ := if i.val=0 then 4 else if i.val=1 then 4 else if i.val=2 then 4 else if i.val=3 then 3 else if i.val=4 then 3 else 3
private def sevenSix16Moves : Finset ℕ := {0,15,23,27,31,39,45,47,54,55,57,59,61,63}
private def sevenSix16Seeds : Finset (Finset (Fin 6)) :=
  ({54,57,45,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix16_moves_generated :
    generatedFamily sevenSix16Seeds=sevenSix16Moves.image (decodeSubset 6) := by decide
private theorem sevenSix16_moves_bound : ∀ t∈sevenSix16Moves,t<2^6 := by decide
private theorem sevenSix16_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix16_full_move : (63:ℕ)∈sevenSix16Moves := by decide
private theorem sevenSix16_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 16)=sevenSix16Seeds := by decide

private def sevenSix16OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix16Weights (decodeSubset 6 a)
private def sevenSix16OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix16OrdLeaf0No : Finset ℕ := ∅
private def sevenSix16OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,9),(.stable 0 23,9),(.stable 0 27,7),(.stable 0 31,15),(.stable 0 39,9),
  (.stable 0 45,7),(.stable 0 47,15),(.stable 0 54,7),(.stable 0 55,15),(.stable 0 57,5),
  (.stable 0 59,13),(.stable 0 61,13),(.stable 8 54,5),(.stable 12 54,5),(.stable 56 54,3),
  (.join 1 6,3),(.join 1 32,1),(.join 1 34,1),(.join 1 36,1),(.join 2 8,4),
  (.join 2 9,1),(.join 2 16,3),(.join 2 28,1),(.join 2 36,2),(.join 2 40,1),
  (.join 2 41,1),(.join 3 17,1),(.join 3 40,4),(.join 4 9,3),(.join 4 10,4),
  (.join 4 32,6),(.join 5 17,1),(.join 5 24,4),(.join 6 8,1),(.join 6 16,1),
  (.join 9 34,2),(.join 10 20,6),(.join 10 50,1),(.join 12 42,2),(.join 13 16,2),
  (.join 14 34,4),(.join 17 36,5),(.join 18 33,7),(.join 18 40,3),(.join 20 25,1),
  (.join 24 36,4),(.join 24 44,1),(.join 26 32,1),(.join 33 52,1),(.join 36 49,1),
  (.join 38 40,1),(.present 0,103),(.upper 1,7),(.upper 8,5),(.upper 9,1),
  (.upper 16,9),(.upper 32,7),(.upper 48,9),(.present 63,21)
}
private theorem sevenSix16OrdLeaf0Valid :
    ∀ e∈sevenSix16OrdLeaf0Rows,validMaskRow (range 64) sevenSix16Moves sevenSix16OrdLeaf0Yes sevenSix16OrdLeaf0No e.1=true := by decide
private theorem sevenSix16OrdLeaf0Offset : maskCertificateOffset sevenSix16OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix16OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix16OrdLeaf0Rows a=(1:ℤ)*sevenSix16OrdScore a := by decide
private def sevenSix16OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix16OrdLeaf1No : Finset ℕ := {0}
private def sevenSix16OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,9),(.stable 1 23,9),(.stable 1 27,7),(.stable 1 31,15),(.stable 1 39,9),
  (.stable 1 45,7),(.stable 1 47,15),(.stable 1 54,15),(.stable 1 57,5),(.stable 1 59,13),
  (.stable 1 61,13),(.stable 8 54,13),(.stable 48 54,7),(.join 1 12,1),(.join 1 16,1),
  (.join 1 18,1),(.join 2 4,4),(.join 2 32,1),(.join 2 56,3),(.join 3 4,3),
  (.join 3 48,2),(.join 4 18,1),(.join 4 26,1),(.join 5 24,4),(.join 5 28,1),
  (.join 6 24,1),(.join 6 32,1),(.join 6 40,7),(.join 9 10,1),(.join 9 34,6),
  (.join 10 12,1),(.join 10 20,5),(.join 12 17,1),(.join 12 32,4),(.join 16 42,1),
  (.join 16 44,5),(.join 17 20,1),(.join 17 36,6),(.join 18 33,4),(.join 18 40,1),
  (.join 20 25,1),(.join 33 34,1),(.join 33 36,1),(.join 33 52,1),(.join 34 41,1),
  (.join 49 50,1),(.absent 0,21),(.present 1,107),(.upper 2,5),(.upper 4,4),
  (.upper 8,2),(.upper 16,8),(.upper 24,4),(.upper 32,9),(.upper 40,1),
  (.present 63,21)
}
private theorem sevenSix16OrdLeaf1Valid :
    ∀ e∈sevenSix16OrdLeaf1Rows,validMaskRow (range 64) sevenSix16Moves sevenSix16OrdLeaf1Yes sevenSix16OrdLeaf1No e.1=true := by decide
private theorem sevenSix16OrdLeaf1Offset : maskCertificateOffset sevenSix16OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix16OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix16OrdLeaf1Rows a=(1:ℤ)*sevenSix16OrdScore a := by decide
private def sevenSix16OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix16OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix16OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,9),(.stable 2 23,9),(.stable 2 27,7),(.stable 2 31,15),(.stable 2 39,9),
  (.stable 2 45,15),(.stable 2 54,7),(.stable 2 55,15),(.stable 2 57,13),(.stable 4 45,2),
  (.stable 8 54,8),(.stable 8 57,5),(.stable 12 45,4),(.stable 16 45,10),(.stable 28 54,1),
  (.stable 32 45,1),(.stable 40 61,2),(.stable 56 54,3),(.join 2 4,4),(.join 2 5,3),
  (.join 2 9,1),(.join 2 32,4),(.join 3 16,1),(.join 3 32,1),(.join 3 48,2),
  (.join 4 25,2),(.join 4 32,6),(.join 5 8,1),(.join 5 16,1),(.join 6 8,1),
  (.join 6 16,1),(.join 6 32,1),(.join 6 40,6),(.join 9 34,6),(.join 10 20,7),
  (.join 12 17,2),(.join 16 44,1),(.join 17 36,4),(.join 18 33,4),(.join 24 34,4),
  (.join 24 36,4),(.join 24 50,1),(.join 26 52,1),(.join 33 36,1),(.join 33 48,2),
  (.join 34 41,1),(.join 36 42,1),(.join 36 49,2),(.absent 0,21),(.absent 1,13),
  (.present 2,98),(.upper 3,1),(.lower 4,1),(.upper 12,1),(.upper 16,1),
  (.upper 17,1),(.upper 18,3),(.lower 25,1),(.lower 29,3),(.upper 32,2),
  (.upper 36,1),(.upper 40,1),(.upper 48,5),(.upper 49,1),(.lower 51,1),
  (.lower 53,1),(.lower 61,1),(.present 63,21)
}
private theorem sevenSix16OrdLeaf2Valid :
    ∀ e∈sevenSix16OrdLeaf2Rows,validMaskRow (range 64) sevenSix16Moves sevenSix16OrdLeaf2Yes sevenSix16OrdLeaf2No e.1=true := by decide
private theorem sevenSix16OrdLeaf2Offset : maskCertificateOffset sevenSix16OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix16OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix16OrdLeaf2Rows a=(1:ℤ)*sevenSix16OrdScore a := by decide
private def sevenSix16OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix16OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix16OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 23,5),(.stable 4 23,4),(.stable 4 39,8),(.stable 5 39,1),(.stable 5 45,4),
  (.stable 6 27,5),(.stable 8 15,9),(.stable 8 23,3),(.stable 8 27,2),(.stable 9 39,6),
  (.stable 10 23,7),(.stable 12 39,3),(.stable 16 27,5),(.stable 16 39,8),(.stable 17 59,3),
  (.stable 20 39,4),(.stable 24 45,1),(.stable 24 54,4),(.stable 24 59,4),(.stable 25 45,1),
  (.stable 28 45,1),(.stable 32 15,6),(.stable 32 23,3),(.stable 32 27,6),(.stable 33 57,4),
  (.stable 34 54,3),(.stable 36 45,3),(.stable 36 54,3),(.stable 40 54,9),(.stable 41 61,1),
  (.stable 48 45,9),(.stable 49 57,1),(.stable 50 54,1),(.join 4 9,1),(.join 8 52,1),
  (.join 12 18,4),(.join 16 42,1),(.join 16 44,1),(.join 17 34,4),(.join 18 56,3),
  (.join 20 26,1),(.join 20 33,2),(.join 33 36,1),(.absent 0,21),(.absent 1,13),
  (.absent 2,13),(.lower 7,3),(.lower 11,1),(.lower 14,1),(.lower 19,1),
  (.lower 21,1),(.lower 22,1),(.lower 29,7),(.lower 30,2),(.lower 35,1),
  (.lower 38,1),(.lower 43,7),(.lower 46,7),(.lower 51,3),(.lower 53,5),
  (.lower 58,1),(.lower 60,3),(.present 63,21)
}
private theorem sevenSix16OrdLeaf3Valid :
    ∀ e∈sevenSix16OrdLeaf3Rows,validMaskRow (range 64) sevenSix16Moves sevenSix16OrdLeaf3Yes sevenSix16OrdLeaf3No e.1=true := by decide
private theorem sevenSix16OrdLeaf3Offset : maskCertificateOffset sevenSix16OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix16OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix16OrdLeaf3Rows a=(1:ℤ)*sevenSix16OrdScore a := by decide
private theorem sevenSix16_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix16Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix16OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix16_full_move
    rw [sevenSix16_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix16Moves sevenSix16OrdLeaf0Yes sevenSix16OrdLeaf0No
      sevenSix16OrdScore sevenSix16OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix16OrdLeaf0Valid (by decide) sevenSix16OrdLeaf0Offset sevenSix16OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix16OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix16OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix16Moves sevenSix16OrdLeaf1Yes sevenSix16OrdLeaf1No
        sevenSix16OrdScore sevenSix16OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix16OrdLeaf1Valid (by decide) sevenSix16OrdLeaf1Offset sevenSix16OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix16OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix16OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix16Moves sevenSix16OrdLeaf2Yes sevenSix16OrdLeaf2No
          sevenSix16OrdScore sevenSix16OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix16OrdLeaf2Valid (by decide) sevenSix16OrdLeaf2Offset sevenSix16OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix16OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix16OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix16Moves sevenSix16OrdLeaf3Yes sevenSix16OrdLeaf3No
          sevenSix16OrdScore sevenSix16OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix16OrdLeaf3Valid (by decide) sevenSix16OrdLeaf3Offset sevenSix16OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix16OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix16OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix16IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix16Weights (decodeSubset 6 a)
private def sevenSix16IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix16IntLeaf0No : Finset ℕ := ∅
private def sevenSix16IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,30),(.stable 0 23,30),(.stable 0 27,21),(.stable 0 31,72),(.stable 0 39,30),
  (.stable 0 45,21),(.stable 0 47,72),(.stable 0 54,21),(.stable 0 55,72),(.stable 0 57,12),
  (.stable 0 59,61),(.stable 0 61,61),(.stable 8 54,15),(.join 2 44,14),(.join 4 26,14),
  (.join 5 48,21),(.join 6 56,9),(.join 8 35,7),(.join 9 20,21),(.join 9 34,7),
  (.join 10 52,14),(.join 11 32,7),(.join 14 48,7),(.join 18 28,7),(.join 19 34,7),
  (.join 20 42,7),(.join 22 40,7),(.join 24 34,12),(.join 28 34,2),(.join 36 56,12),
  (.join 38 42,7),(.join 49 50,14),(.present 0,482),(.upper 1,30),(.upper 2,16),
  (.upper 3,23),(.upper 4,16),(.upper 5,2),(.upper 6,14),(.upper 8,11),
  (.upper 10,14),(.upper 12,28),(.upper 13,7),(.upper 16,33),(.upper 17,28),
  (.upper 18,21),(.upper 21,7),(.upper 24,21),(.upper 25,14),(.upper 28,5),
  (.upper 32,26),(.upper 33,28),(.upper 36,16),(.upper 37,7),(.upper 40,26),
  (.upper 41,14),(.upper 48,5),(.present 63,126)
}
private theorem sevenSix16IntLeaf0Valid :
    ∀ e∈sevenSix16IntLeaf0Rows,validMaskRow (range 64) sevenSix16Moves sevenSix16IntLeaf0Yes sevenSix16IntLeaf0No e.1=true := by decide
private theorem sevenSix16IntLeaf0Offset : maskCertificateOffset sevenSix16IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix16IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix16IntLeaf0Rows a=(1:ℤ)*sevenSix16IntScore a := by decide
private def sevenSix16IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix16IntLeaf1No : Finset ℕ := {0}
private def sevenSix16IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,30),(.stable 1 23,30),(.stable 1 27,21),(.stable 1 31,72),(.stable 1 39,30),
  (.stable 1 45,21),(.stable 1 47,72),(.stable 1 54,72),(.stable 1 57,12),(.stable 1 59,61),
  (.stable 1 61,61),(.stable 8 54,33),(.stable 10 54,7),(.stable 20 54,14),(.join 4 42,7),
  (.join 5 48,21),(.join 6 24,7),(.join 6 56,14),(.join 9 20,14),(.join 9 34,14),
  (.join 10 48,5),(.join 14 32,7),(.join 18 49,14),(.join 21 24,7),(.join 22 34,7),
  (.join 24 36,12),(.join 26 28,14),(.join 33 42,7),(.join 34 44,7),(.join 35 50,7),
  (.join 38 56,7),(.join 40 50,7),(.absent 0,21),(.present 1,452),(.upper 2,30),
  (.upper 3,23),(.upper 4,23),(.upper 5,2),(.upper 6,2),(.upper 10,16),
  (.upper 11,7),(.upper 12,28),(.upper 13,7),(.upper 16,33),(.upper 17,28),
  (.upper 18,14),(.upper 19,7),(.upper 24,7),(.upper 25,14),(.upper 32,26),
  (.upper 33,21),(.upper 36,16),(.upper 37,7),(.upper 40,26),(.upper 41,14),
  (.upper 44,7),(.upper 48,7),(.upper 52,14),(.present 63,126)
}
private theorem sevenSix16IntLeaf1Valid :
    ∀ e∈sevenSix16IntLeaf1Rows,validMaskRow (range 64) sevenSix16Moves sevenSix16IntLeaf1Yes sevenSix16IntLeaf1No e.1=true := by decide
private theorem sevenSix16IntLeaf1Offset : maskCertificateOffset sevenSix16IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix16IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix16IntLeaf1Rows a=(1:ℤ)*sevenSix16IntScore a := by decide
private def sevenSix16IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix16IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix16IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 23,7),(.stable 2 27,9),(.stable 3 27,12),(.stable 3 31,11),(.stable 4 45,9),
  (.stable 4 54,7),(.stable 5 23,23),(.stable 6 39,17),(.stable 8 23,10),(.stable 8 54,11),
  (.stable 9 15,27),(.stable 10 23,7),(.stable 11 15,3),(.stable 12 45,11),(.stable 12 54,17),
  (.stable 13 45,1),(.stable 14 54,7),(.stable 16 15,2),(.stable 16 45,24),(.stable 17 57,12),
  (.stable 17 59,4),(.stable 18 15,28),(.stable 20 39,18),(.stable 20 45,4),(.stable 21 39,7),
  (.stable 24 45,33),(.stable 26 15,14),(.stable 32 15,33),(.stable 33 27,20),(.stable 33 39,6),
  (.stable 34 15,12),(.stable 35 23,7),(.stable 36 15,21),(.stable 38 39,7),(.stable 40 15,6),
  (.stable 40 27,23),(.stable 40 54,4),(.stable 42 27,14),(.stable 48 23,33),(.stable 49 23,7),
  (.stable 52 54,14),(.stable 56 54,21),(.join 2 44,14),(.join 4 25,14),(.join 6 28,6),
  (.join 8 50,12),(.join 9 28,1),(.join 10 36,7),(.join 10 41,14),(.join 11 34,4),
  (.join 13 20,6),(.join 16 37,7),(.join 17 34,12),(.join 19 49,7),(.join 22 28,7),
  (.join 33 50,2),(.absent 0,21),(.absent 1,30),(.lower 30,8),(.lower 43,3),
  (.lower 53,14),(.lower 60,12),(.lower 62,1),(.present 63,126)
}
private theorem sevenSix16IntLeaf2Valid :
    ∀ e∈sevenSix16IntLeaf2Rows,validMaskRow (range 64) sevenSix16Moves sevenSix16IntLeaf2Yes sevenSix16IntLeaf2No e.1=true := by decide
private theorem sevenSix16IntLeaf2Offset : maskCertificateOffset sevenSix16IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix16IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix16IntLeaf2Rows a=(1:ℤ)*sevenSix16IntScore a := by decide
private theorem sevenSix16_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix16Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix16IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix16_full_move
    rw [sevenSix16_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix16Moves sevenSix16IntLeaf0Yes sevenSix16IntLeaf0No
      sevenSix16IntScore sevenSix16IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix16IntLeaf0Valid (by decide) sevenSix16IntLeaf0Offset sevenSix16IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix16IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix16IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix16Moves sevenSix16IntLeaf1Yes sevenSix16IntLeaf1No
        sevenSix16IntScore sevenSix16IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix16IntLeaf1Valid (by decide) sevenSix16IntLeaf1Offset sevenSix16IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix16IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix16IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix16Moves sevenSix16IntLeaf2Yes sevenSix16IntLeaf2No
        sevenSix16IntScore sevenSix16IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix16IntLeaf2Valid (by decide) sevenSix16IntLeaf2Offset sevenSix16IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix16IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix16IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase16_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 16),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix16Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix16Weights A) := by
  rw [sevenSix16_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix16Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix16Seeds one A a
    rw [sevenSix16_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix16Moves (maskWeightedIntrinsic sevenSix16Weights)
      sevenSix16_moves_bound sevenSix16_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix16Moves (maskWeightedOrdinary sevenSix16Weights)
      sevenSix16_moves_bound sevenSix16_ord_mask_law J cl stable⟩

def sevenSix17Weights (i : Fin 6) : ℕ := if i.val=0 then 6 else if i.val=1 then 5 else if i.val=2 then 4 else if i.val=3 then 5 else if i.val=4 then 5 else 5
private def sevenSix17Moves : Finset ℕ := {0,15,23,27,31,39,45,47,55,57,58,59,61,63}
private def sevenSix17Seeds : Finset (Finset (Fin 6)) :=
  ({58,57,45,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix17_moves_generated :
    generatedFamily sevenSix17Seeds=sevenSix17Moves.image (decodeSubset 6) := by decide
private theorem sevenSix17_moves_bound : ∀ t∈sevenSix17Moves,t<2^6 := by decide
private theorem sevenSix17_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix17_full_move : (63:ℕ)∈sevenSix17Moves := by decide
private theorem sevenSix17_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 17)=sevenSix17Seeds := by decide

private def sevenSix17OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix17Weights (decodeSubset 6 a)
private def sevenSix17OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix17OrdLeaf0No : Finset ℕ := ∅
private def sevenSix17OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,10),(.stable 0 23,10),(.stable 0 27,12),(.stable 0 31,20),(.stable 0 39,10),
  (.stable 0 45,10),(.stable 0 47,20),(.stable 0 55,20),(.stable 0 57,12),(.stable 0 58,10),
  (.stable 0 59,22),(.stable 0 61,20),(.stable 4 58,16),(.join 1 2,12),(.join 1 24,2),
  (.join 1 34,2),(.join 3 16,2),(.join 3 40,6),(.join 3 48,12),(.join 4 24,2),
  (.join 5 24,4),(.join 5 48,4),(.join 8 33,2),(.join 9 10,2),(.join 9 34,6),
  (.join 10 36,6),(.join 10 52,2),(.join 12 17,6),(.join 12 18,6),(.join 14 16,2),
  (.join 16 32,8),(.join 17 48,2),(.join 18 36,4),(.join 20 33,6),(.join 20 34,2),
  (.join 20 40,4),(.join 22 32,2),(.join 28 32,4),(.join 38 44,2),(.present 0,146),
  (.upper 1,2),(.upper 2,8),(.upper 4,4),(.upper 5,2),(.upper 6,12),
  (.upper 8,18),(.upper 16,8),(.upper 24,2),(.upper 32,6),(.upper 36,2),
  (.present 63,30)
}
private theorem sevenSix17OrdLeaf0Valid :
    ∀ e∈sevenSix17OrdLeaf0Rows,validMaskRow (range 64) sevenSix17Moves sevenSix17OrdLeaf0Yes sevenSix17OrdLeaf0No e.1=true := by decide
private theorem sevenSix17OrdLeaf0Offset : maskCertificateOffset sevenSix17OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix17OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix17OrdLeaf0Rows a=(1:ℤ)*sevenSix17OrdScore a := by decide
private def sevenSix17OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix17OrdLeaf1No : Finset ℕ := {0}
private def sevenSix17OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,10),(.stable 1 23,10),(.stable 1 27,12),(.stable 1 31,20),(.stable 1 39,10),
  (.stable 1 45,10),(.stable 1 47,20),(.stable 1 55,20),(.stable 1 57,12),(.stable 1 58,22),
  (.stable 1 61,20),(.stable 2 58,10),(.stable 4 58,6),(.stable 20 58,12),(.join 1 2,2),
  (.join 1 10,2),(.join 1 16,2),(.join 1 18,8),(.join 3 32,2),(.join 3 40,6),
  (.join 3 48,2),(.join 5 16,2),(.join 5 48,8),(.join 6 24,4),(.join 6 48,6),
  (.join 8 21,2),(.join 9 16,2),(.join 9 28,2),(.join 9 34,4),(.join 10 33,2),
  (.join 10 36,6),(.join 12 17,6),(.join 12 18,2),(.join 14 16,2),(.join 16 32,6),
  (.join 16 33,2),(.join 16 44,2),(.join 17 34,4),(.join 19 32,6),(.join 22 34,2),
  (.join 24 36,6),(.join 33 40,2),(.join 33 52,2),(.join 38 40,2),(.absent 0,30),
  (.present 1,162),(.upper 2,8),(.upper 4,16),(.upper 6,2),(.upper 8,18),
  (.upper 12,4),(.upper 16,2),(.upper 32,6),(.present 63,30)
}
private theorem sevenSix17OrdLeaf1Valid :
    ∀ e∈sevenSix17OrdLeaf1Rows,validMaskRow (range 64) sevenSix17Moves sevenSix17OrdLeaf1Yes sevenSix17OrdLeaf1No e.1=true := by decide
private theorem sevenSix17OrdLeaf1Offset : maskCertificateOffset sevenSix17OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix17OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix17OrdLeaf1Rows a=(1:ℤ)*sevenSix17OrdScore a := by decide
private def sevenSix17OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix17OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix17OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,10),(.stable 2 23,10),(.stable 2 27,12),(.stable 2 31,20),(.stable 2 39,10),
  (.stable 2 45,20),(.stable 2 55,20),(.stable 2 57,22),(.stable 2 58,10),(.stable 4 45,10),
  (.stable 4 57,12),(.stable 6 58,12),(.stable 8 57,12),(.stable 20 58,6),(.stable 40 61,6),
  (.stable 44 57,2),(.join 2 8,2),(.join 3 8,2),(.join 3 16,2),(.join 3 34,2),
  (.join 3 40,2),(.join 5 24,2),(.join 5 48,8),(.join 8 38,2),(.join 8 52,2),
  (.join 9 16,2),(.join 9 34,4),(.join 9 40,2),(.join 10 20,6),(.join 10 33,6),
  (.join 12 17,8),(.join 12 34,4),(.join 14 32,2),(.join 16 33,2),(.join 18 36,8),
  (.join 22 24,2),(.join 24 36,4),(.join 28 32,2),(.absent 0,30),(.absent 1,18),
  (.present 2,116),(.upper 16,14),(.upper 18,2),(.upper 24,2),(.upper 32,16),
  (.upper 48,2),(.lower 51,12),(.lower 53,2),(.present 63,30)
}
private theorem sevenSix17OrdLeaf2Valid :
    ∀ e∈sevenSix17OrdLeaf2Rows,validMaskRow (range 64) sevenSix17Moves sevenSix17OrdLeaf2Yes sevenSix17OrdLeaf2No e.1=true := by decide
private theorem sevenSix17OrdLeaf2Offset : maskCertificateOffset sevenSix17OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix17OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix17OrdLeaf2Rows a=(1:ℤ)*sevenSix17OrdScore a := by decide
private def sevenSix17OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix17OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix17OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 15,8),(.stable 4 23,10),(.stable 4 39,10),(.stable 4 45,2),(.stable 5 45,8),
  (.stable 5 47,2),(.stable 6 27,12),(.stable 8 15,2),(.stable 8 27,12),(.stable 8 39,4),
  (.stable 9 39,8),(.stable 10 23,8),(.stable 10 58,2),(.stable 12 57,4),(.stable 14 58,2),
  (.stable 16 39,20),(.stable 20 45,5),(.stable 22 58,2),(.stable 24 45,6),(.stable 24 58,4),
  (.stable 28 45,2),(.stable 32 15,6),(.stable 32 27,14),(.stable 34 58,4),(.stable 36 57,3),
  (.stable 36 58,8),(.stable 38 58,2),(.stable 40 27,8),(.stable 40 57,2),(.stable 44 58,2),
  (.stable 48 57,10),(.stable 52 58,2),(.join 8 17,2),(.join 12 18,8),(.join 17 34,6),
  (.join 18 33,1),(.join 18 36,1),(.join 20 33,7),(.absent 0,30),(.absent 1,18),
  (.absent 2,20),(.lower 11,2),(.lower 19,2),(.lower 29,10),(.lower 35,2),
  (.lower 41,2),(.lower 43,12),(.lower 46,8),(.lower 49,2),(.lower 51,5),
  (.lower 53,3),(.lower 54,7),(.lower 60,8),(.present 63,30)
}
private theorem sevenSix17OrdLeaf3Valid :
    ∀ e∈sevenSix17OrdLeaf3Rows,validMaskRow (range 64) sevenSix17Moves sevenSix17OrdLeaf3Yes sevenSix17OrdLeaf3No e.1=true := by decide
private theorem sevenSix17OrdLeaf3Offset : maskCertificateOffset sevenSix17OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix17OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix17OrdLeaf3Rows a=(1:ℤ)*sevenSix17OrdScore a := by decide
private theorem sevenSix17_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix17Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix17OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix17_full_move
    rw [sevenSix17_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix17Moves sevenSix17OrdLeaf0Yes sevenSix17OrdLeaf0No
      sevenSix17OrdScore sevenSix17OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix17OrdLeaf0Valid (by decide) sevenSix17OrdLeaf0Offset sevenSix17OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix17OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix17OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix17Moves sevenSix17OrdLeaf1Yes sevenSix17OrdLeaf1No
        sevenSix17OrdScore sevenSix17OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix17OrdLeaf1Valid (by decide) sevenSix17OrdLeaf1Offset sevenSix17OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix17OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix17OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix17Moves sevenSix17OrdLeaf2Yes sevenSix17OrdLeaf2No
          sevenSix17OrdScore sevenSix17OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix17OrdLeaf2Valid (by decide) sevenSix17OrdLeaf2Offset sevenSix17OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix17OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix17OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix17Moves sevenSix17OrdLeaf3Yes sevenSix17OrdLeaf3No
          sevenSix17OrdScore sevenSix17OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix17OrdLeaf3Valid (by decide) sevenSix17OrdLeaf3Offset sevenSix17OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix17OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix17OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix17IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix17Weights (decodeSubset 6 a)
private def sevenSix17IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix17IntLeaf0No : Finset ℕ := ∅
private def sevenSix17IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,30),(.stable 0 23,30),(.stable 0 27,39),(.stable 0 31,95),(.stable 0 39,30),
  (.stable 0 45,30),(.stable 0 47,95),(.stable 0 55,95),(.stable 0 57,39),(.stable 0 58,30),
  (.stable 0 59,106),(.stable 0 61,95),(.stable 4 58,26),(.join 1 42,14),(.join 2 28,6),
  (.join 2 41,8),(.join 4 26,15),(.join 5 48,30),(.join 6 40,20),(.join 8 35,8),
  (.join 9 20,24),(.join 9 34,11),(.join 10 52,22),(.join 14 48,10),(.join 17 28,6),
  (.join 17 34,16),(.join 17 50,7),(.join 19 34,8),(.join 20 38,21),(.join 22 44,22),
  (.join 28 32,6),(.join 28 34,4),(.join 36 56,15),(.join 38 42,1),(.join 49 50,8),
  (.present 0,684),(.upper 1,28),(.upper 2,31),(.upper 3,35),(.upper 4,7),
  (.upper 5,10),(.upper 6,25),(.upper 7,15),(.upper 8,37),(.upper 10,18),
  (.upper 11,8),(.upper 12,45),(.upper 13,15),(.upper 14,12),(.upper 16,45),
  (.upper 17,6),(.upper 18,40),(.upper 21,15),(.upper 24,40),(.upper 25,8),
  (.upper 32,39),(.upper 33,35),(.upper 34,1),(.upper 36,30),(.upper 37,15),
  (.upper 40,20),(.upper 43,2),(.present 63,180)
}
private theorem sevenSix17IntLeaf0Valid :
    ∀ e∈sevenSix17IntLeaf0Rows,validMaskRow (range 64) sevenSix17Moves sevenSix17IntLeaf0Yes sevenSix17IntLeaf0No e.1=true := by decide
private theorem sevenSix17IntLeaf0Offset : maskCertificateOffset sevenSix17IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix17IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix17IntLeaf0Rows a=(1:ℤ)*sevenSix17IntScore a := by decide
private def sevenSix17IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix17IntLeaf1No : Finset ℕ := {0}
private def sevenSix17IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,30),(.stable 1 23,30),(.stable 1 27,39),(.stable 1 31,95),(.stable 1 39,30),
  (.stable 1 45,30),(.stable 1 47,95),(.stable 1 55,95),(.stable 1 57,39),(.stable 1 58,106),
  (.stable 1 61,95),(.stable 2 58,16),(.stable 4 58,28),(.stable 20 58,34),(.stable 26 58,14),
  (.join 4 25,4),(.join 5 48,24),(.join 6 48,19),(.join 9 20,11),(.join 9 34,24),
  (.join 10 22,20),(.join 14 32,21),(.join 16 32,3),(.join 17 34,14),(.join 17 50,7),
  (.join 18 33,2),(.join 18 49,8),(.join 21 24,15),(.join 22 34,2),(.join 24 38,22),
  (.join 26 28,1),(.join 28 32,21),(.join 33 42,15),(.join 33 52,6),(.join 35 50,8),
  (.absent 0,30),(.present 1,642),(.upper 2,29),(.upper 3,35),(.upper 4,16),
  (.upper 5,16),(.upper 6,26),(.upper 7,15),(.upper 8,45),(.upper 10,20),
  (.upper 11,8),(.upper 12,45),(.upper 13,15),(.upper 14,1),(.upper 16,42),
  (.upper 17,14),(.upper 18,30),(.upper 19,8),(.upper 24,3),(.upper 25,4),
  (.upper 33,12),(.upper 36,45),(.upper 37,15),(.upper 40,40),(.upper 41,8),
  (.upper 44,22),(.upper 52,16),(.upper 56,15),(.present 63,180)
}
private theorem sevenSix17IntLeaf1Valid :
    ∀ e∈sevenSix17IntLeaf1Rows,validMaskRow (range 64) sevenSix17Moves sevenSix17IntLeaf1Yes sevenSix17IntLeaf1No e.1=true := by decide
private theorem sevenSix17IntLeaf1Offset : maskCertificateOffset sevenSix17IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix17IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix17IntLeaf1Rows a=(1:ℤ)*sevenSix17IntScore a := by decide
private def sevenSix17IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix17IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix17IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 27,31),(.stable 2 45,13),(.stable 3 31,20),(.stable 4 55,48),(.stable 5 23,15),
  (.stable 5 45,22),(.stable 5 57,3),(.stable 6 39,30),(.stable 6 45,15),(.stable 7 23,15),
  (.stable 8 15,15),(.stable 8 23,24),(.stable 8 39,6),(.stable 9 23,35),(.stable 10 23,1),
  (.stable 10 57,37),(.stable 11 27,8),(.stable 12 39,24),(.stable 13 15,15),(.stable 14 58,22),
  (.stable 16 39,24),(.stable 17 58,35),(.stable 18 58,15),(.stable 20 45,38),(.stable 20 58,3),
  (.stable 21 39,4),(.stable 22 58,1),(.stable 24 45,40),(.stable 26 15,15),(.stable 28 45,14),
  (.stable 32 15,37),(.stable 33 57,35),(.stable 34 27,26),(.stable 36 58,45),(.stable 38 58,2),
  (.stable 40 27,8),(.stable 40 45,8),(.stable 40 57,4),(.stable 48 23,19),(.stable 52 58,11),
  (.stable 56 58,15),(.join 2 44,1),(.join 3 42,15),(.join 10 35,2),(.join 12 18,21),
  (.join 16 35,6),(.join 16 37,15),(.join 18 49,4),(.join 19 32,8),(.join 20 49,4),
  (.join 21 52,11),(.join 22 34,6),(.join 22 50,15),(.join 25 28,8),(.join 34 41,8),
  (.join 38 40,20),(.join 44 48,21),(.absent 0,30),(.absent 1,42),(.lower 29,22),
  (.lower 43,14),(.lower 51,21),(.present 63,180)
}
private theorem sevenSix17IntLeaf2Valid :
    ∀ e∈sevenSix17IntLeaf2Rows,validMaskRow (range 64) sevenSix17Moves sevenSix17IntLeaf2Yes sevenSix17IntLeaf2No e.1=true := by decide
private theorem sevenSix17IntLeaf2Offset : maskCertificateOffset sevenSix17IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix17IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix17IntLeaf2Rows a=(1:ℤ)*sevenSix17IntScore a := by decide
private theorem sevenSix17_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix17Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix17IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix17_full_move
    rw [sevenSix17_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix17Moves sevenSix17IntLeaf0Yes sevenSix17IntLeaf0No
      sevenSix17IntScore sevenSix17IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix17IntLeaf0Valid (by decide) sevenSix17IntLeaf0Offset sevenSix17IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix17IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix17IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix17Moves sevenSix17IntLeaf1Yes sevenSix17IntLeaf1No
        sevenSix17IntScore sevenSix17IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix17IntLeaf1Valid (by decide) sevenSix17IntLeaf1Offset sevenSix17IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix17IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix17IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix17Moves sevenSix17IntLeaf2Yes sevenSix17IntLeaf2No
        sevenSix17IntScore sevenSix17IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix17IntLeaf2Valid (by decide) sevenSix17IntLeaf2Offset sevenSix17IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix17IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix17IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase17_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 17),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix17Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix17Weights A) := by
  rw [sevenSix17_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix17Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix17Seeds one A a
    rw [sevenSix17_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix17Moves (maskWeightedIntrinsic sevenSix17Weights)
      sevenSix17_moves_bound sevenSix17_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix17Moves (maskWeightedOrdinary sevenSix17Weights)
      sevenSix17_moves_bound sevenSix17_ord_mask_law J cl stable⟩

def sevenSix18Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix18Moves : Finset ℕ := {0,15,23,27,31,39,45,47,55,58,59,60,61,62,63}
private def sevenSix18Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,45,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix18_moves_generated :
    generatedFamily sevenSix18Seeds=sevenSix18Moves.image (decodeSubset 6) := by decide
private theorem sevenSix18_moves_bound : ∀ t∈sevenSix18Moves,t<2^6 := by decide
private theorem sevenSix18_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix18_full_move : (63:ℕ)∈sevenSix18Moves := by decide
private theorem sevenSix18_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 18)=sevenSix18Seeds := by decide

private def sevenSix18OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix18Weights (decodeSubset 6 a)
private def sevenSix18OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix18OrdLeaf0No : Finset ℕ := ∅
private def sevenSix18OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 31,4),(.stable 0 39,2),
  (.stable 0 45,2),(.stable 0 47,4),(.stable 0 55,4),(.stable 0 58,2),(.stable 0 59,4),
  (.stable 0 60,2),(.stable 0 61,4),(.stable 0 62,4),(.join 1 10,2),(.join 2 16,2),
  (.join 3 48,2),(.join 5 48,2),(.join 6 40,2),(.join 9 20,2),(.join 11 32,2),
  (.join 12 18,2),(.join 16 32,2),(.join 17 34,2),(.join 18 36,2),(.join 24 33,2),
  (.present 0,32),(.upper 1,2),(.upper 2,2),(.upper 4,4),(.upper 8,4),
  (.upper 51,2),(.present 63,6)
}
private theorem sevenSix18OrdLeaf0Valid :
    ∀ e∈sevenSix18OrdLeaf0Rows,validMaskRow (range 64) sevenSix18Moves sevenSix18OrdLeaf0Yes sevenSix18OrdLeaf0No e.1=true := by decide
private theorem sevenSix18OrdLeaf0Offset : maskCertificateOffset sevenSix18OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix18OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix18OrdLeaf0Rows a=(1:ℤ)*sevenSix18OrdScore a := by decide
private def sevenSix18OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix18OrdLeaf1No : Finset ℕ := {0}
private def sevenSix18OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 31,4),(.stable 1 39,2),
  (.stable 1 45,2),(.stable 1 47,4),(.stable 1 55,4),(.stable 1 58,4),(.stable 1 60,4),
  (.stable 2 58,2),(.stable 2 60,2),(.stable 4 58,2),(.stable 8 60,2),(.join 3 40,2),
  (.join 4 17,2),(.join 5 24,2),(.join 6 28,2),(.join 9 48,2),(.join 10 36,2),
  (.join 12 16,2),(.join 18 33,2),(.join 20 34,2),(.join 21 32,2),(.absent 0,6),
  (.present 1,26),(.upper 8,2),(.upper 16,2),(.upper 32,2),(.present 63,6)
}
private theorem sevenSix18OrdLeaf1Valid :
    ∀ e∈sevenSix18OrdLeaf1Rows,validMaskRow (range 64) sevenSix18Moves sevenSix18OrdLeaf1Yes sevenSix18OrdLeaf1No e.1=true := by decide
private theorem sevenSix18OrdLeaf1Offset : maskCertificateOffset sevenSix18OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix18OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix18OrdLeaf1Rows a=(1:ℤ)*sevenSix18OrdScore a := by decide
private def sevenSix18OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix18OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix18OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 27,2),(.stable 4 27,2),(.stable 4 39,2),
  (.stable 5 45,2),(.stable 8 39,4),(.stable 9 58,2),(.stable 12 58,1),(.stable 16 39,4),
  (.stable 17 45,2),(.stable 18 60,1),(.stable 20 45,1),(.stable 24 15,2),(.stable 32 27,2),
  (.stable 32 60,2),(.stable 33 60,1),(.stable 34 60,2),(.stable 40 58,2),(.join 6 48,2),
  (.join 10 36,2),(.join 12 18,1),(.join 20 33,1),(.absent 0,6),(.absent 1,4),
  (.lower 29,2),(.lower 30,1),(.lower 43,2),(.lower 51,2),(.lower 53,1),
  (.lower 57,2),(.present 63,6)
}
private theorem sevenSix18OrdLeaf2Valid :
    ∀ e∈sevenSix18OrdLeaf2Rows,validMaskRow (range 64) sevenSix18Moves sevenSix18OrdLeaf2Yes sevenSix18OrdLeaf2No e.1=true := by decide
private theorem sevenSix18OrdLeaf2Offset : maskCertificateOffset sevenSix18OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix18OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix18OrdLeaf2Rows a=(1:ℤ)*sevenSix18OrdScore a := by decide
private theorem sevenSix18_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix18Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix18OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix18_full_move
    rw [sevenSix18_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix18Moves sevenSix18OrdLeaf0Yes sevenSix18OrdLeaf0No
      sevenSix18OrdScore sevenSix18OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix18OrdLeaf0Valid (by decide) sevenSix18OrdLeaf0Offset sevenSix18OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix18OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix18OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix18Moves sevenSix18OrdLeaf1Yes sevenSix18OrdLeaf1No
        sevenSix18OrdScore sevenSix18OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix18OrdLeaf1Valid (by decide) sevenSix18OrdLeaf1Offset sevenSix18OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix18OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix18OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix18Moves sevenSix18OrdLeaf2Yes sevenSix18OrdLeaf2No
        sevenSix18OrdScore sevenSix18OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix18OrdLeaf2Valid (by decide) sevenSix18OrdLeaf2Offset sevenSix18OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix18OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix18OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix18IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix18Weights (decodeSubset 6 a)
private def sevenSix18IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix18IntLeaf0No : Finset ℕ := ∅
private def sevenSix18IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 31,19),(.stable 0 39,6),
  (.stable 0 45,6),(.stable 0 47,19),(.stable 0 55,19),(.stable 0 58,6),(.stable 0 59,19),
  (.stable 0 60,6),(.stable 0 61,19),(.stable 0 62,19),(.join 1 28,3),(.join 2 41,3),
  (.join 3 48,1),(.join 4 49,3),(.join 6 48,3),(.join 8 22,1),(.join 9 56,3),
  (.join 12 22,2),(.join 12 34,6),(.join 14 26,3),(.join 16 37,3),(.join 17 34,2),
  (.join 21 24,3),(.join 25 40,3),(.join 33 50,3),(.join 35 40,3),(.join 38 52,3),
  (.present 0,150),(.upper 1,6),(.upper 2,6),(.upper 3,7),(.upper 4,6),
  (.upper 5,8),(.upper 6,5),(.upper 7,3),(.upper 8,8),(.upper 9,5),
  (.upper 10,8),(.upper 11,3),(.upper 13,3),(.upper 16,6),(.upper 17,6),
  (.upper 18,8),(.upper 19,3),(.upper 20,8),(.upper 24,5),(.upper 32,9),
  (.upper 33,5),(.upper 36,8),(.upper 40,2),(.upper 42,3),(.upper 44,3),
  (.upper 48,4),(.present 63,36)
}
private theorem sevenSix18IntLeaf0Valid :
    ∀ e∈sevenSix18IntLeaf0Rows,validMaskRow (range 64) sevenSix18Moves sevenSix18IntLeaf0Yes sevenSix18IntLeaf0No e.1=true := by decide
private theorem sevenSix18IntLeaf0Offset : maskCertificateOffset sevenSix18IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix18IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix18IntLeaf0Rows a=(1:ℤ)*sevenSix18IntScore a := by decide
private def sevenSix18IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix18IntLeaf1No : Finset ℕ := {0}
private def sevenSix18IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 31,19),(.stable 1 39,6),
  (.stable 1 45,6),(.stable 1 47,19),(.stable 1 55,19),(.stable 1 58,19),(.stable 1 60,19),
  (.stable 2 58,3),(.stable 2 60,5),(.stable 20 58,4),(.stable 32 60,3),(.stable 34 60,4),
  (.stable 50 58,3),(.join 1 28,3),(.join 3 40,3),(.join 6 24,3),(.join 6 56,3),
  (.join 10 36,5),(.join 10 38,1),(.join 12 17,3),(.join 16 35,3),(.join 16 41,3),
  (.join 16 44,3),(.join 17 40,3),(.join 19 48,3),(.join 20 34,4),(.join 22 24,3),
  (.join 26 36,3),(.join 33 42,3),(.join 37 48,3),(.join 38 48,2),(.join 49 52,3),
  (.absent 0,6),(.present 1,119),(.upper 2,1),(.upper 3,5),(.upper 4,9),
  (.upper 5,8),(.upper 6,2),(.upper 7,3),(.upper 8,9),(.upper 9,8),
  (.upper 10,2),(.upper 11,3),(.upper 12,5),(.upper 13,3),(.upper 14,3),
  (.upper 17,2),(.upper 18,8),(.upper 21,3),(.upper 24,2),(.upper 25,3),
  (.upper 32,6),(.upper 33,5),(.upper 40,2),(.present 63,36)
}
private theorem sevenSix18IntLeaf1Valid :
    ∀ e∈sevenSix18IntLeaf1Rows,validMaskRow (range 64) sevenSix18Moves sevenSix18IntLeaf1Yes sevenSix18IntLeaf1No e.1=true := by decide
private theorem sevenSix18IntLeaf1Offset : maskCertificateOffset sevenSix18IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix18IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix18IntLeaf1Rows a=(1:ℤ)*sevenSix18IntScore a := by decide
private def sevenSix18IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix18IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix18IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,6),(.stable 2 23,3),(.stable 3 27,2),(.stable 3 31,6),(.stable 4 27,9),
  (.stable 5 39,6),(.stable 5 60,2),(.stable 6 45,8),(.stable 7 45,3),(.stable 8 45,1),
  (.stable 8 58,3),(.stable 8 59,5),(.stable 9 58,5),(.stable 10 59,5),(.stable 11 58,3),
  (.stable 12 58,5),(.stable 12 61,3),(.stable 13 60,3),(.stable 16 39,9),(.stable 17 15,4),
  (.stable 17 58,1),(.stable 18 27,1),(.stable 18 60,4),(.stable 21 23,3),(.stable 24 58,3),
  (.stable 25 27,3),(.stable 28 45,2),(.stable 32 15,5),(.stable 32 61,4),(.stable 34 60,5),
  (.stable 36 58,5),(.stable 40 60,8),(.stable 41 45,2),(.stable 42 15,3),(.stable 44 45,3),
  (.stable 48 23,4),(.stable 48 45,1),(.stable 49 23,3),(.stable 52 23,3),(.stable 56 45,2),
  (.stable 60 45,2),(.join 9 34,3),(.join 10 35,3),(.join 14 20,1),(.join 14 26,2),
  (.join 17 50,3),(.join 18 36,3),(.join 19 48,3),(.join 20 26,1),(.join 20 33,3),
  (.join 20 37,3),(.join 22 38,3),(.join 24 33,5),(.join 41 56,1),(.absent 0,6),
  (.absent 1,9),(.upper 28,1),(.lower 29,6),(.lower 30,2),(.lower 46,6),
  (.present 63,36)
}
private theorem sevenSix18IntLeaf2Valid :
    ∀ e∈sevenSix18IntLeaf2Rows,validMaskRow (range 64) sevenSix18Moves sevenSix18IntLeaf2Yes sevenSix18IntLeaf2No e.1=true := by decide
private theorem sevenSix18IntLeaf2Offset : maskCertificateOffset sevenSix18IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix18IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix18IntLeaf2Rows a=(1:ℤ)*sevenSix18IntScore a := by decide
private theorem sevenSix18_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix18Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix18IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix18_full_move
    rw [sevenSix18_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix18Moves sevenSix18IntLeaf0Yes sevenSix18IntLeaf0No
      sevenSix18IntScore sevenSix18IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix18IntLeaf0Valid (by decide) sevenSix18IntLeaf0Offset sevenSix18IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix18IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix18IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix18Moves sevenSix18IntLeaf1Yes sevenSix18IntLeaf1No
        sevenSix18IntScore sevenSix18IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix18IntLeaf1Valid (by decide) sevenSix18IntLeaf1Offset sevenSix18IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix18IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix18IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix18Moves sevenSix18IntLeaf2Yes sevenSix18IntLeaf2No
        sevenSix18IntScore sevenSix18IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix18IntLeaf2Valid (by decide) sevenSix18IntLeaf2Offset sevenSix18IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix18IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix18IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase18_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 18),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix18Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix18Weights A) := by
  rw [sevenSix18_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix18Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix18Seeds one A a
    rw [sevenSix18_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix18Moves (maskWeightedIntrinsic sevenSix18Weights)
      sevenSix18_moves_bound sevenSix18_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix18Moves (maskWeightedOrdinary sevenSix18Weights)
      sevenSix18_moves_bound sevenSix18_ord_mask_law J cl stable⟩

def sevenSix19Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix19Moves : Finset ℕ := {0,15,23,27,31,39,47,55,57,58,59,60,61,62,63}
private def sevenSix19Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,57,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix19_moves_generated :
    generatedFamily sevenSix19Seeds=sevenSix19Moves.image (decodeSubset 6) := by decide
private theorem sevenSix19_moves_bound : ∀ t∈sevenSix19Moves,t<2^6 := by decide
private theorem sevenSix19_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix19_full_move : (63:ℕ)∈sevenSix19Moves := by decide
private theorem sevenSix19_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 19)=sevenSix19Seeds := by decide

private def sevenSix19OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix19Weights (decodeSubset 6 a)
private def sevenSix19OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix19OrdLeaf0No : Finset ℕ := ∅
private def sevenSix19OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 31,4),(.stable 0 39,2),
  (.stable 0 47,4),(.stable 0 55,4),(.stable 0 57,2),(.stable 0 58,2),(.stable 0 59,4),
  (.stable 0 60,2),(.stable 0 61,4),(.stable 0 62,4),(.join 3 48,2),(.join 4 9,2),
  (.join 5 24,2),(.join 6 40,2),(.join 10 33,2),(.join 12 18,2),(.join 13 32,2),
  (.join 17 36,2),(.join 20 34,2),(.present 0,32),(.upper 1,4),(.upper 2,4),
  (.upper 4,2),(.upper 8,4),(.upper 16,4),(.upper 32,2),(.present 63,6)
}
private theorem sevenSix19OrdLeaf0Valid :
    ∀ e∈sevenSix19OrdLeaf0Rows,validMaskRow (range 64) sevenSix19Moves sevenSix19OrdLeaf0Yes sevenSix19OrdLeaf0No e.1=true := by decide
private theorem sevenSix19OrdLeaf0Offset : maskCertificateOffset sevenSix19OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix19OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix19OrdLeaf0Rows a=(1:ℤ)*sevenSix19OrdScore a := by decide
private def sevenSix19OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix19OrdLeaf1No : Finset ℕ := {0}
private def sevenSix19OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 31,4),(.stable 1 39,2),
  (.stable 1 47,4),(.stable 1 55,4),(.stable 1 57,2),(.stable 1 58,4),(.stable 1 60,4),
  (.stable 2 58,2),(.stable 2 60,2),(.stable 4 58,1),(.stable 8 60,1),(.stable 32 62,1),
  (.join 1 32,1),(.join 3 32,1),(.join 3 40,1),(.join 4 10,1),(.join 4 25,1),
  (.join 4 34,1),(.join 5 25,1),(.join 5 40,1),(.join 6 48,2),(.join 8 38,1),
  (.join 9 16,1),(.join 9 36,1),(.join 10 33,1),(.join 12 18,2),(.join 14 32,1),
  (.join 16 35,1),(.join 17 24,1),(.join 17 34,1),(.join 20 33,2),(.join 24 36,1),
  (.absent 0,6),(.present 1,27),(.upper 8,2),(.upper 16,2),(.present 63,6)
}
private theorem sevenSix19OrdLeaf1Valid :
    ∀ e∈sevenSix19OrdLeaf1Rows,validMaskRow (range 64) sevenSix19Moves sevenSix19OrdLeaf1Yes sevenSix19OrdLeaf1No e.1=true := by decide
private theorem sevenSix19OrdLeaf1Offset : maskCertificateOffset sevenSix19OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix19OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix19OrdLeaf1Rows a=(1:ℤ)*sevenSix19OrdScore a := by decide
private def sevenSix19OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix19OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix19OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 27,2),(.stable 4 27,2),(.stable 4 39,2),
  (.stable 5 47,2),(.stable 8 39,2),(.stable 8 57,2),(.stable 9 58,2),(.stable 12 57,2),
  (.stable 16 39,2),(.stable 16 60,2),(.stable 17 60,2),(.stable 18 60,2),(.stable 24 15,2),
  (.stable 32 23,2),(.stable 32 27,2),(.stable 34 60,2),(.stable 40 58,2),(.join 6 48,2),
  (.join 10 36,2),(.join 20 33,2),(.absent 0,6),(.absent 1,4),(.lower 29,2),
  (.lower 30,2),(.lower 43,2),(.lower 45,2),(.lower 51,2),(.present 63,6)
}
private theorem sevenSix19OrdLeaf2Valid :
    ∀ e∈sevenSix19OrdLeaf2Rows,validMaskRow (range 64) sevenSix19Moves sevenSix19OrdLeaf2Yes sevenSix19OrdLeaf2No e.1=true := by decide
private theorem sevenSix19OrdLeaf2Offset : maskCertificateOffset sevenSix19OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix19OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix19OrdLeaf2Rows a=(1:ℤ)*sevenSix19OrdScore a := by decide
private theorem sevenSix19_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix19Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix19OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix19_full_move
    rw [sevenSix19_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix19Moves sevenSix19OrdLeaf0Yes sevenSix19OrdLeaf0No
      sevenSix19OrdScore sevenSix19OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix19OrdLeaf0Valid (by decide) sevenSix19OrdLeaf0Offset sevenSix19OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix19OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix19OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix19Moves sevenSix19OrdLeaf1Yes sevenSix19OrdLeaf1No
        sevenSix19OrdScore sevenSix19OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix19OrdLeaf1Valid (by decide) sevenSix19OrdLeaf1Offset sevenSix19OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix19OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix19OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix19Moves sevenSix19OrdLeaf2Yes sevenSix19OrdLeaf2No
        sevenSix19OrdScore sevenSix19OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix19OrdLeaf2Valid (by decide) sevenSix19OrdLeaf2Offset sevenSix19OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix19OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix19OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix19IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix19Weights (decodeSubset 6 a)
private def sevenSix19IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix19IntLeaf0No : Finset ℕ := ∅
private def sevenSix19IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 31,19),(.stable 0 39,6),
  (.stable 0 47,19),(.stable 0 55,19),(.stable 0 57,6),(.stable 0 58,6),(.stable 0 59,19),
  (.stable 0 60,6),(.stable 0 61,19),(.stable 0 62,19),(.join 2 28,3),(.join 2 44,3),
  (.join 5 24,3),(.join 5 40,5),(.join 6 48,6),(.join 9 34,6),(.join 12 18,3),
  (.join 12 33,1),(.join 13 25,3),(.join 14 32,3),(.join 16 37,3),(.join 17 35,3),
  (.join 19 32,3),(.join 20 49,3),(.present 0,150),(.upper 1,9),(.upper 2,3),
  (.upper 3,8),(.upper 4,9),(.upper 6,2),(.upper 7,3),(.upper 8,9),
  (.upper 9,2),(.upper 10,8),(.upper 11,3),(.upper 12,4),(.upper 16,6),
  (.upper 17,5),(.upper 18,5),(.upper 20,5),(.upper 21,3),(.upper 22,3),
  (.upper 24,5),(.upper 26,3),(.upper 32,3),(.upper 33,7),(.upper 34,2),
  (.upper 36,8),(.upper 38,3),(.upper 40,3),(.upper 41,3),(.upper 42,3),
  (.upper 48,2),(.upper 50,3),(.upper 52,3),(.upper 56,3),(.present 63,36)
}
private theorem sevenSix19IntLeaf0Valid :
    ∀ e∈sevenSix19IntLeaf0Rows,validMaskRow (range 64) sevenSix19Moves sevenSix19IntLeaf0Yes sevenSix19IntLeaf0No e.1=true := by decide
private theorem sevenSix19IntLeaf0Offset : maskCertificateOffset sevenSix19IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix19IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix19IntLeaf0Rows a=(1:ℤ)*sevenSix19IntScore a := by decide
private def sevenSix19IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix19IntLeaf1No : Finset ℕ := {0}
private def sevenSix19IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 31,19),(.stable 1 39,6),
  (.stable 1 47,19),(.stable 1 55,19),(.stable 1 57,6),(.stable 1 58,19),(.stable 1 60,19),
  (.stable 2 58,3),(.stable 2 60,6),(.stable 4 58,6),(.stable 6 58,1),(.stable 32 60,1),
  (.stable 50 58,3),(.join 1 28,3),(.join 3 40,3),(.join 4 42,3),(.join 6 44,3),
  (.join 6 48,1),(.join 10 20,5),(.join 12 17,3),(.join 12 33,5),(.join 14 56,3),
  (.join 16 38,3),(.join 19 34,3),(.join 20 33,3),(.join 22 24,1),(.join 22 32,2),
  (.join 24 36,5),(.join 26 36,3),(.join 34 41,3),(.join 35 48,3),(.join 37 40,3),
  (.join 49 52,3),(.absent 0,6),(.present 1,119),(.upper 3,5),(.upper 5,8),
  (.upper 6,3),(.upper 7,3),(.upper 8,9),(.upper 9,8),(.upper 10,3),
  (.upper 11,3),(.upper 13,3),(.upper 16,6),(.upper 17,5),(.upper 18,8),
  (.upper 21,3),(.upper 24,2),(.upper 25,3),(.upper 32,6),(.upper 34,2),
  (.upper 40,2),(.upper 45,2),(.upper 48,4),(.present 63,36)
}
private theorem sevenSix19IntLeaf1Valid :
    ∀ e∈sevenSix19IntLeaf1Rows,validMaskRow (range 64) sevenSix19Moves sevenSix19IntLeaf1Yes sevenSix19IntLeaf1No e.1=true := by decide
private theorem sevenSix19IntLeaf1Offset : maskCertificateOffset sevenSix19IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix19IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix19IntLeaf1Rows a=(1:ℤ)*sevenSix19IntScore a := by decide
private def sevenSix19IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix19IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix19IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,6),(.stable 2 23,3),(.stable 3 23,3),(.stable 3 27,1),(.stable 3 31,3),
  (.stable 4 27,9),(.stable 5 27,7),(.stable 5 39,1),(.stable 6 39,5),(.stable 6 47,3),
  (.stable 7 47,3),(.stable 8 39,4),(.stable 8 59,5),(.stable 9 58,8),(.stable 10 57,3),
  (.stable 11 57,3),(.stable 12 57,7),(.stable 14 58,2),(.stable 16 60,6),(.stable 16 62,3),
  (.stable 17 27,2),(.stable 18 39,8),(.stable 19 39,2),(.stable 21 57,3),(.stable 22 39,3),
  (.stable 24 57,6),(.stable 24 62,2),(.stable 25 27,3),(.stable 26 58,3),(.stable 28 57,3),
  (.stable 32 15,9),(.stable 37 57,3),(.stable 38 58,2),(.stable 40 62,4),(.stable 41 60,3),
  (.stable 48 23,3),(.stable 48 62,4),(.stable 50 23,3),(.stable 52 58,2),(.stable 56 58,3),
  (.join 3 42,1),(.join 10 36,5),(.join 12 17,1),(.join 13 40,3),(.join 17 34,2),
  (.join 17 35,3),(.join 19 48,1),(.join 20 33,3),(.join 20 34,5),(.join 33 42,2),
  (.join 33 44,3),(.join 34 52,1),(.join 36 49,3),(.join 38 40,1),(.absent 0,6),
  (.absent 1,9),(.upper 14,1),(.lower 29,5),(.lower 30,6),(.lower 43,3),
  (.present 63,36)
}
private theorem sevenSix19IntLeaf2Valid :
    ∀ e∈sevenSix19IntLeaf2Rows,validMaskRow (range 64) sevenSix19Moves sevenSix19IntLeaf2Yes sevenSix19IntLeaf2No e.1=true := by decide
private theorem sevenSix19IntLeaf2Offset : maskCertificateOffset sevenSix19IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix19IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix19IntLeaf2Rows a=(1:ℤ)*sevenSix19IntScore a := by decide
private theorem sevenSix19_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix19Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix19IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix19_full_move
    rw [sevenSix19_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix19Moves sevenSix19IntLeaf0Yes sevenSix19IntLeaf0No
      sevenSix19IntScore sevenSix19IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix19IntLeaf0Valid (by decide) sevenSix19IntLeaf0Offset sevenSix19IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix19IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix19IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix19Moves sevenSix19IntLeaf1Yes sevenSix19IntLeaf1No
        sevenSix19IntScore sevenSix19IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix19IntLeaf1Valid (by decide) sevenSix19IntLeaf1Offset sevenSix19IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix19IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix19IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix19Moves sevenSix19IntLeaf2Yes sevenSix19IntLeaf2No
        sevenSix19IntScore sevenSix19IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix19IntLeaf2Valid (by decide) sevenSix19IntLeaf2Offset sevenSix19IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix19IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix19IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase19_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 19),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix19Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix19Weights A) := by
  rw [sevenSix19_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix19Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix19Seeds one A a
    rw [sevenSix19_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix19Moves (maskWeightedIntrinsic sevenSix19Weights)
      sevenSix19_moves_bound sevenSix19_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix19Moves (maskWeightedOrdinary sevenSix19Weights)
      sevenSix19_moves_bound sevenSix19_ord_mask_law J cl stable⟩

#print axioms sevenOnSixCase16_law
#print axioms sevenOnSixCase17_law
#print axioms sevenOnSixCase18_law
#print axioms sevenOnSixCase19_law
end UnionClosedBoundary
