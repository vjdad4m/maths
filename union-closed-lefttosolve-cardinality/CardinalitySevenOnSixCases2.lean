import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace
import CardinalitySevenOnSixCases0

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def sevenSix8Weights (i : Fin 6) : ℕ := if i.val=0 then 4 else if i.val=1 then 3 else if i.val=2 then 3 else if i.val=3 then 3 else if i.val=4 then 3 else 3
private def sevenSix8Moves : Finset ℕ := {0,15,23,27,31,39,43,47,53,55,57,59,61,63}
private def sevenSix8Seeds : Finset (Finset (Fin 6)) :=
  ({57,53,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix8_moves_generated :
    generatedFamily sevenSix8Seeds=sevenSix8Moves.image (decodeSubset 6) := by decide
private theorem sevenSix8_moves_bound : ∀ t∈sevenSix8Moves,t<2^6 := by decide
private theorem sevenSix8_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix8_full_move : (63:ℕ)∈sevenSix8Moves := by decide
private theorem sevenSix8_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 8)=sevenSix8Seeds := by decide

private def sevenSix8OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix8Weights (decodeSubset 6 a)
private def sevenSix8OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix8OrdLeaf0No : Finset ℕ := ∅
private def sevenSix8OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,7),(.stable 0 23,7),(.stable 0 27,7),(.stable 0 31,13),(.stable 0 39,7),
  (.stable 0 43,7),(.stable 0 47,13),(.stable 0 53,7),(.stable 0 55,13),(.stable 0 57,7),
  (.stable 0 59,13),(.stable 0 61,13),(.join 1 8,2),(.join 1 10,1),(.join 1 20,1),
  (.join 1 32,4),(.join 1 34,1),(.join 1 48,1),(.join 2 4,2),(.join 2 16,4),
  (.join 2 44,1),(.join 2 52,1),(.join 3 4,1),(.join 4 16,7),(.join 4 24,2),
  (.join 4 26,1),(.join 5 8,1),(.join 5 40,4),(.join 6 24,2),(.join 6 40,2),
  (.join 6 48,1),(.join 6 56,4),(.join 8 17,1),(.join 8 22,1),(.join 8 32,5),
  (.join 8 54,3),(.join 9 20,7),(.join 10 48,5),(.join 10 54,1),(.join 12 33,3),
  (.join 12 38,1),(.join 12 42,1),(.join 14 16,1),(.join 17 18,1),(.join 17 34,3),
  (.join 18 33,4),(.join 18 36,6),(.join 20 40,5),(.join 20 50,1),(.join 24 32,3),
  (.join 28 34,3),(.join 33 36,1),(.join 33 40,1),(.present 0,95),(.upper 1,1),
  (.upper 2,5),(.upper 3,4),(.upper 12,2),(.upper 16,1),(.upper 32,1),
  (.present 63,19)
}
private theorem sevenSix8OrdLeaf0Valid :
    ∀ e∈sevenSix8OrdLeaf0Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8OrdLeaf0Yes sevenSix8OrdLeaf0No e.1=true := by decide
private theorem sevenSix8OrdLeaf0Offset : maskCertificateOffset sevenSix8OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix8OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8OrdLeaf0Rows a=(1:ℤ)*sevenSix8OrdScore a := by decide
private def sevenSix8OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix8OrdLeaf1No : Finset ℕ := {0}
private def sevenSix8OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,7),(.stable 1 23,7),(.stable 1 27,7),(.stable 1 31,13),(.stable 1 39,7),
  (.stable 1 43,7),(.stable 1 47,13),(.stable 1 53,7),(.stable 1 55,13),(.stable 1 57,7),
  (.stable 1 59,13),(.stable 1 61,13),(.join 1 12,1),(.join 1 20,1),(.join 1 32,2),
  (.join 1 36,3),(.join 2 8,4),(.join 2 9,1),(.join 2 44,1),(.join 2 56,2),
  (.join 3 4,1),(.join 3 16,2),(.join 4 10,6),(.join 4 26,1),(.join 4 42,1),
  (.join 5 24,3),(.join 5 40,2),(.join 6 48,7),(.join 8 17,1),(.join 8 37,2),
  (.join 8 54,6),(.join 9 32,1),(.join 9 36,3),(.join 10 20,1),(.join 10 56,3),
  (.join 12 17,3),(.join 12 34,3),(.join 14 16,3),(.join 14 48,4),(.join 16 32,4),
  (.join 16 33,1),(.join 16 36,1),(.join 17 28,1),(.join 18 33,6),(.join 18 38,2),
  (.join 19 34,2),(.join 20 40,5),(.join 22 32,1),(.join 24 32,4),(.join 33 34,1),
  (.join 34 52,1),(.join 50 52,1),(.absent 0,19),(.present 1,110),(.upper 2,5),
  (.upper 3,2),(.upper 4,4),(.upper 10,1),(.upper 16,2),(.lower 18,1),
  (.lower 19,1),(.upper 32,1),(.lower 33,1),(.lower 38,1),(.upper 51,1),
  (.upper 54,1),(.lower 62,1),(.present 63,19)
}
private theorem sevenSix8OrdLeaf1Valid :
    ∀ e∈sevenSix8OrdLeaf1Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8OrdLeaf1Yes sevenSix8OrdLeaf1No e.1=true := by decide
private theorem sevenSix8OrdLeaf1Offset : maskCertificateOffset sevenSix8OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix8OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8OrdLeaf1Rows a=(1:ℤ)*sevenSix8OrdScore a := by decide
private def sevenSix8OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix8OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix8OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,7),(.stable 2 23,7),(.stable 2 27,7),(.stable 2 31,13),(.stable 2 39,7),
  (.stable 2 43,7),(.stable 2 47,13),(.stable 2 53,13),(.stable 2 57,13),(.stable 4 53,7),
  (.stable 4 57,2),(.stable 8 53,5),(.stable 8 57,1),(.stable 16 61,6),(.stable 32 57,6),
  (.join 2 5,1),(.join 2 9,1),(.join 2 33,1),(.join 2 44,1),(.join 2 48,1),
  (.join 2 52,1),(.join 3 16,1),(.join 3 48,4),(.join 4 9,1),(.join 4 17,1),
  (.join 4 26,1),(.join 4 42,1),(.join 5 24,4),(.join 6 24,2),(.join 6 40,2),
  (.join 6 48,2),(.join 6 56,1),(.join 8 33,1),(.join 8 54,5),(.join 9 16,1),
  (.join 9 36,2),(.join 10 16,4),(.join 10 54,2),(.join 12 18,2),(.join 12 33,3),
  (.join 12 50,2),(.join 14 40,1),(.join 17 32,1),(.join 17 34,3),(.join 18 36,5),
  (.join 20 34,3),(.join 20 40,4),(.join 22 32,1),(.join 24 34,1),(.join 24 38,1),
  (.join 26 32,4),(.join 28 32,1),(.absent 0,19),(.absent 1,11),(.present 2,80),
  (.upper 8,1),(.upper 10,1),(.upper 16,1),(.lower 24,1),(.lower 29,3),
  (.lower 37,1),(.lower 45,2),(.present 63,19)
}
private theorem sevenSix8OrdLeaf2Valid :
    ∀ e∈sevenSix8OrdLeaf2Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8OrdLeaf2Yes sevenSix8OrdLeaf2No e.1=true := by decide
private theorem sevenSix8OrdLeaf2Offset : maskCertificateOffset sevenSix8OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix8OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8OrdLeaf2Rows a=(1:ℤ)*sevenSix8OrdScore a := by decide
private def sevenSix8OrdLeaf3Yes : Finset ℕ := {4,63}
private def sevenSix8OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix8OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 4 15,7),(.stable 4 23,7),(.stable 4 27,13),(.stable 4 39,7),(.stable 4 43,13),
  (.stable 4 53,7),(.stable 4 55,13),(.stable 4 57,13),(.stable 8 27,4),(.stable 8 57,7),
  (.stable 16 27,3),(.stable 16 43,9),(.stable 32 27,4),(.stable 32 43,7),(.join 3 4,1),
  (.join 3 10,1),(.join 3 16,1),(.join 3 32,1),(.join 3 48,1),(.join 4 26,1),
  (.join 4 33,1),(.join 4 42,1),(.join 4 50,1),(.join 4 56,1),(.join 5 8,2),
  (.join 5 16,1),(.join 5 24,2),(.join 6 24,3),(.join 6 40,4),(.join 9 36,5),
  (.join 10 48,3),(.join 10 52,1),(.join 10 54,2),(.join 12 17,4),(.join 12 48,3),
  (.join 13 36,1),(.join 14 20,1),(.join 17 32,1),(.join 18 33,4),(.join 18 40,2),
  (.join 18 44,1),(.join 20 34,6),(.join 22 40,1),(.join 24 36,1),(.join 24 38,1),
  (.join 28 34,1),(.absent 0,19),(.absent 1,11),(.absent 2,13),(.present 4,73),
  (.lower 16,1),(.lower 25,1),(.lower 29,1),(.lower 41,1),(.lower 45,1),
  (.lower 51,2),(.lower 62,4),(.present 63,19)
}
private theorem sevenSix8OrdLeaf3Valid :
    ∀ e∈sevenSix8OrdLeaf3Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8OrdLeaf3Yes sevenSix8OrdLeaf3No e.1=true := by decide
private theorem sevenSix8OrdLeaf3Offset : maskCertificateOffset sevenSix8OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix8OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8OrdLeaf3Rows a=(1:ℤ)*sevenSix8OrdScore a := by decide
private def sevenSix8OrdLeaf4Yes : Finset ℕ := {63}
private def sevenSix8OrdLeaf4No : Finset ℕ := {0,1,2,4}
private def sevenSix8OrdLeaf4Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 15,5),(.stable 5 15,2),(.stable 5 23,3),(.stable 6 23,2),(.stable 8 23,12),
  (.stable 9 23,1),(.stable 9 43,4),(.stable 10 27,7),(.stable 12 53,3),(.stable 14 39,1),
  (.stable 16 57,2),(.stable 16 61,10),(.stable 17 23,2),(.stable 17 57,1),(.stable 18 43,7),
  (.stable 20 53,6),(.stable 22 39,1),(.stable 26 43,1),(.stable 32 15,10),(.stable 32 43,3),
  (.stable 33 27,4),(.stable 34 23,4),(.stable 36 23,1),(.stable 36 39,6),(.stable 38 39,1),
  (.stable 40 15,2),(.stable 40 57,4),(.stable 48 23,7),(.stable 52 53,1),(.stable 56 27,1),
  (.join 6 24,5),(.join 8 17,1),(.join 12 17,1),(.join 12 34,3),(.join 16 33,1),
  (.join 20 40,1),(.join 24 42,1),(.join 24 50,1),(.join 28 44,1),(.absent 0,19),
  (.absent 1,11),(.absent 2,13),(.absent 4,13),(.lower 7,1),(.lower 11,1),
  (.lower 13,1),(.lower 19,1),(.lower 21,1),(.lower 29,6),(.lower 35,1),
  (.lower 37,1),(.lower 41,1),(.lower 45,7),(.lower 46,2),(.lower 51,7),
  (.lower 54,5),(.lower 58,3),(.lower 60,3),(.lower 62,11),(.present 63,19)
}
private theorem sevenSix8OrdLeaf4Valid :
    ∀ e∈sevenSix8OrdLeaf4Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8OrdLeaf4Yes sevenSix8OrdLeaf4No e.1=true := by decide
private theorem sevenSix8OrdLeaf4Offset : maskCertificateOffset sevenSix8OrdLeaf4Rows<(1:ℤ) := by decide
private theorem sevenSix8OrdLeaf4Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8OrdLeaf4Rows a=(1:ℤ)*sevenSix8OrdScore a := by decide
private theorem sevenSix8_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix8Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix8OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix8_full_move
    rw [sevenSix8_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8OrdLeaf0Yes sevenSix8OrdLeaf0No
      sevenSix8OrdScore sevenSix8OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix8OrdLeaf0Valid (by decide) sevenSix8OrdLeaf0Offset sevenSix8OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix8OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix8OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8OrdLeaf1Yes sevenSix8OrdLeaf1No
        sevenSix8OrdScore sevenSix8OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix8OrdLeaf1Valid (by decide) sevenSix8OrdLeaf1Offset sevenSix8OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix8OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix8OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8OrdLeaf2Yes sevenSix8OrdLeaf2No
          sevenSix8OrdScore sevenSix8OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix8OrdLeaf2Valid (by decide) sevenSix8OrdLeaf2Offset sevenSix8OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix8OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix8OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        by_cases h_4 : 4∈S
        ·
          refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8OrdLeaf3Yes sevenSix8OrdLeaf3No
            sevenSix8OrdScore sevenSix8OrdLeaf3Rows 1 sub cl stable ?_ ?_
            sevenSix8OrdLeaf3Valid (by decide) sevenSix8OrdLeaf3Offset sevenSix8OrdLeaf3Coeff
          · intro a ha
            simp only [sevenSix8OrdLeaf3Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h_4
            · exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix8OrdLeaf3No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
        ·
          refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8OrdLeaf4Yes sevenSix8OrdLeaf4No
            sevenSix8OrdScore sevenSix8OrdLeaf4Rows 1 sub cl stable ?_ ?_
            sevenSix8OrdLeaf4Valid (by decide) sevenSix8OrdLeaf4Offset sevenSix8OrdLeaf4Coeff
          · intro a ha
            simp only [sevenSix8OrdLeaf4Yes,mem_singleton] at ha
            subst a; exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix8OrdLeaf4No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
            · exact h_4 aS

private def sevenSix8IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix8Weights (decodeSubset 6 a)
private def sevenSix8IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix8IntLeaf0No : Finset ℕ := ∅
private def sevenSix8IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,22),(.stable 0 23,22),(.stable 0 27,22),(.stable 0 31,62),(.stable 0 39,22),
  (.stable 0 43,22),(.stable 0 47,62),(.stable 0 53,22),(.stable 0 55,62),(.stable 0 57,22),
  (.stable 0 59,62),(.stable 0 61,62),(.join 1 28,13),(.join 2 20,4),(.join 2 24,7),
  (.join 2 56,13),(.join 3 50,7),(.join 4 48,14),(.join 5 40,10),(.join 6 40,13),
  (.join 10 52,27),(.join 12 21,6),(.join 12 37,6),(.join 14 26,13),(.join 16 38,13),
  (.join 19 32,6),(.join 20 25,3),(.join 22 40,4),(.join 22 42,13),(.join 24 44,13),
  (.join 26 36,7),(.join 35 48,3),(.join 36 41,6),(.join 49 50,6),(.present 0,445),
  (.upper 1,13),(.upper 2,5),(.upper 3,15),(.upper 4,15),(.upper 5,12),
  (.upper 6,14),(.upper 7,6),(.upper 8,29),(.upper 9,22),(.upper 11,6),
  (.upper 12,15),(.upper 13,6),(.upper 16,16),(.upper 17,22),(.upper 18,27),
  (.upper 20,20),(.upper 24,7),(.upper 25,3),(.upper 32,23),(.upper 33,22),
  (.upper 34,27),(.upper 35,3),(.upper 36,14),(.upper 48,10),(.present 63,114)
}
private theorem sevenSix8IntLeaf0Valid :
    ∀ e∈sevenSix8IntLeaf0Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8IntLeaf0Yes sevenSix8IntLeaf0No e.1=true := by decide
private theorem sevenSix8IntLeaf0Offset : maskCertificateOffset sevenSix8IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix8IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8IntLeaf0Rows a=(1:ℤ)*sevenSix8IntScore a := by decide
private def sevenSix8IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix8IntLeaf1No : Finset ℕ := {0}
private def sevenSix8IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,22),(.stable 1 23,22),(.stable 1 27,22),(.stable 1 31,62),(.stable 1 39,22),
  (.stable 1 43,22),(.stable 1 47,62),(.stable 1 53,22),(.stable 1 55,62),(.stable 1 57,22),
  (.stable 1 59,62),(.stable 1 61,62),(.join 1 28,10),(.join 1 50,13),(.join 2 24,1),
  (.join 5 40,3),(.join 6 24,13),(.join 6 56,13),(.join 10 52,21),(.join 12 21,6),
  (.join 12 41,6),(.join 14 32,13),(.join 16 35,6),(.join 16 36,8),(.join 16 38,13),
  (.join 19 32,3),(.join 20 25,6),(.join 22 42,13),(.join 24 36,13),(.join 26 32,13),
  (.join 26 36,1),(.join 28 34,3),(.join 33 44,13),(.absent 0,19),(.present 1,461),
  (.upper 2,28),(.upper 3,22),(.upper 4,29),(.upper 5,19),(.upper 6,1),
  (.upper 7,6),(.upper 8,29),(.upper 9,22),(.upper 10,6),(.upper 11,6),
  (.upper 12,15),(.upper 13,6),(.upper 16,2),(.upper 17,22),(.upper 18,27),
  (.upper 19,3),(.upper 20,21),(.upper 33,9),(.upper 34,24),(.upper 36,5),
  (.upper 37,6),(.upper 40,24),(.upper 48,27),(.upper 49,6),(.present 63,114)
}
private theorem sevenSix8IntLeaf1Valid :
    ∀ e∈sevenSix8IntLeaf1Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8IntLeaf1Yes sevenSix8IntLeaf1No e.1=true := by decide
private theorem sevenSix8IntLeaf1Offset : maskCertificateOffset sevenSix8IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix8IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8IntLeaf1Rows a=(1:ℤ)*sevenSix8IntScore a := by decide
private def sevenSix8IntLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix8IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix8IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,22),(.stable 2 23,22),(.stable 2 27,22),(.stable 2 31,62),(.stable 2 39,22),
  (.stable 2 43,22),(.stable 2 47,62),(.stable 2 53,62),(.stable 2 57,62),(.stable 4 57,23),
  (.stable 5 57,5),(.stable 8 53,22),(.stable 9 53,10),(.stable 16 57,14),(.stable 17 61,1),
  (.join 2 44,13),(.join 4 41,6),(.join 5 48,17),(.join 6 56,6),(.join 8 21,6),
  (.join 8 49,1),(.join 9 36,12),(.join 10 52,13),(.join 12 17,14),(.join 12 26,13),
  (.join 13 16,2),(.join 13 32,4),(.join 14 48,10),(.join 16 38,13),(.join 17 40,1),
  (.join 18 33,22),(.join 20 42,13),(.join 22 40,13),(.join 25 56,6),(.join 28 32,13),
  (.join 37 49,5),(.join 37 56,1),(.join 40 50,13),(.absent 0,19),(.absent 1,26),
  (.present 2,342),(.upper 3,22),(.upper 6,21),(.upper 7,6),(.upper 10,14),
  (.upper 11,6),(.upper 14,3),(.upper 17,6),(.upper 18,5),(.upper 19,6),
  (.upper 20,14),(.upper 24,27),(.upper 32,12),(.upper 34,27),(.upper 35,6),
  (.upper 36,15),(.upper 62,4),(.present 63,114)
}
private theorem sevenSix8IntLeaf2Valid :
    ∀ e∈sevenSix8IntLeaf2Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8IntLeaf2Yes sevenSix8IntLeaf2No e.1=true := by decide
private theorem sevenSix8IntLeaf2Offset : maskCertificateOffset sevenSix8IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix8IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8IntLeaf2Rows a=(1:ℤ)*sevenSix8IntScore a := by decide
private def sevenSix8IntLeaf3Yes : Finset ℕ := {63}
private def sevenSix8IntLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix8IntLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 53,44),(.stable 4 23,44),(.stable 6 27,54),(.stable 7 39,12),(.stable 8 53,58),
  (.stable 9 15,6),(.stable 9 27,27),(.stable 10 23,16),(.stable 10 27,5),(.stable 10 43,32),
  (.stable 11 27,12),(.stable 12 39,28),(.stable 13 15,12),(.stable 14 15,26),(.stable 16 15,38),
  (.stable 16 61,20),(.stable 17 43,44),(.stable 18 15,15),(.stable 19 43,12),(.stable 20 39,41),
  (.stable 21 57,12),(.stable 24 53,10),(.stable 25 43,12),(.stable 26 43,13),(.stable 32 15,58),
  (.stable 33 57,32),(.stable 33 61,12),(.stable 34 15,10),(.stable 34 27,44),(.stable 35 39,2),
  (.stable 36 39,28),(.stable 37 39,2),(.stable 40 15,28),(.stable 41 53,12),(.stable 42 43,12),
  (.stable 48 53,44),(.stable 49 57,12),(.stable 50 23,13),(.stable 52 23,26),(.join 4 42,14),
  (.join 5 24,44),(.join 9 37,10),(.join 12 18,26),(.join 18 40,13),(.join 20 40,13),
  (.join 22 36,26),(.join 26 56,13),(.join 28 38,26),(.join 35 48,10),(.join 44 50,13),
  (.join 44 56,13),(.absent 0,38),(.absent 1,52),(.absent 2,58),(.upper 9,1),
  (.upper 10,1),(.lower 31,1),(.lower 45,34),(.lower 46,12),(.lower 51,34),
  (.upper 59,1),(.lower 62,63),(.present 63,228)
}
private theorem sevenSix8IntLeaf3Valid :
    ∀ e∈sevenSix8IntLeaf3Rows,validMaskRow (range 64) sevenSix8Moves sevenSix8IntLeaf3Yes sevenSix8IntLeaf3No e.1=true := by decide
private theorem sevenSix8IntLeaf3Offset : maskCertificateOffset sevenSix8IntLeaf3Rows<(2:ℤ) := by decide
private theorem sevenSix8IntLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix8IntLeaf3Rows a=(2:ℤ)*sevenSix8IntScore a := by decide
private theorem sevenSix8_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix8Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix8IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix8_full_move
    rw [sevenSix8_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8IntLeaf0Yes sevenSix8IntLeaf0No
      sevenSix8IntScore sevenSix8IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix8IntLeaf0Valid (by decide) sevenSix8IntLeaf0Offset sevenSix8IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix8IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix8IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8IntLeaf1Yes sevenSix8IntLeaf1No
        sevenSix8IntScore sevenSix8IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix8IntLeaf1Valid (by decide) sevenSix8IntLeaf1Offset sevenSix8IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix8IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix8IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8IntLeaf2Yes sevenSix8IntLeaf2No
          sevenSix8IntScore sevenSix8IntLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix8IntLeaf2Valid (by decide) sevenSix8IntLeaf2Offset sevenSix8IntLeaf2Coeff
        · intro a ha
          simp only [sevenSix8IntLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix8IntLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix8Moves sevenSix8IntLeaf3Yes sevenSix8IntLeaf3No
          sevenSix8IntScore sevenSix8IntLeaf3Rows 2 sub cl stable ?_ ?_
          sevenSix8IntLeaf3Valid (by decide) sevenSix8IntLeaf3Offset sevenSix8IntLeaf3Coeff
        · intro a ha
          simp only [sevenSix8IntLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix8IntLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

theorem sevenOnSixCase8_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 8),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix8Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix8Weights A) := by
  rw [sevenSix8_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix8Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix8Seeds one A a
    rw [sevenSix8_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix8Moves (maskWeightedIntrinsic sevenSix8Weights)
      sevenSix8_moves_bound sevenSix8_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix8Moves (maskWeightedOrdinary sevenSix8Weights)
      sevenSix8_moves_bound sevenSix8_ord_mask_law J cl stable⟩

def sevenSix9Weights (i : Fin 6) : ℕ := if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 2 else if i.val=3 then 1 else if i.val=4 then 2 else 2
private def sevenSix9Moves : Finset ℕ := {0,15,23,27,31,39,43,47,53,54,55,59,63}
private def sevenSix9Seeds : Finset (Finset (Fin 6)) :=
  ({54,53,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix9_moves_generated :
    generatedFamily sevenSix9Seeds=sevenSix9Moves.image (decodeSubset 6) := by decide
private theorem sevenSix9_moves_bound : ∀ t∈sevenSix9Moves,t<2^6 := by decide
private theorem sevenSix9_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix9_full_move : (63:ℕ)∈sevenSix9Moves := by decide
private theorem sevenSix9_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 9)=sevenSix9Seeds := by decide

private def sevenSix9OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix9Weights (decodeSubset 6 a)
private def sevenSix9OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix9OrdLeaf0No : Finset ℕ := ∅
private def sevenSix9OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,3),(.stable 0 23,5),(.stable 0 27,3),(.stable 0 31,7),(.stable 0 39,5),
  (.stable 0 43,3),(.stable 0 47,7),(.stable 0 53,5),(.stable 0 54,5),(.stable 0 55,9),
  (.stable 0 59,7),(.stable 8 53,2),(.stable 8 54,7),(.stable 9 53,1),(.stable 24 53,2),
  (.stable 40 53,2),(.join 1 6,1),(.join 1 34,1),(.join 1 48,3),(.join 2 48,1),
  (.join 2 49,5),(.join 2 56,1),(.join 3 17,1),(.join 4 56,2),(.join 5 16,1),
  (.join 5 32,1),(.join 5 40,1),(.join 6 16,1),(.join 6 32,1),(.join 9 20,2),
  (.join 9 36,2),(.join 12 18,3),(.join 12 34,2),(.join 13 25,1),(.join 14 44,1),
  (.join 16 32,1),(.join 16 33,1),(.join 16 40,2),(.join 16 41,1),(.join 17 32,2),
  (.join 20 36,1),(.join 24 33,2),(.join 24 42,1),(.join 26 32,1),(.join 28 32,1),
  (.present 0,48),(.upper 1,2),(.upper 3,2),(.upper 4,5),(.upper 10,5),
  (.upper 11,1),(.present 63,11)
}
private theorem sevenSix9OrdLeaf0Valid :
    ∀ e∈sevenSix9OrdLeaf0Rows,validMaskRow (range 64) sevenSix9Moves sevenSix9OrdLeaf0Yes sevenSix9OrdLeaf0No e.1=true := by decide
private theorem sevenSix9OrdLeaf0Offset : maskCertificateOffset sevenSix9OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix9OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix9OrdLeaf0Rows a=(1:ℤ)*sevenSix9OrdScore a := by decide
private def sevenSix9OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix9OrdLeaf1No : Finset ℕ := {0}
private def sevenSix9OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,3),(.stable 1 23,5),(.stable 1 27,3),(.stable 1 31,7),(.stable 1 39,5),
  (.stable 1 43,3),(.stable 1 47,7),(.stable 1 53,5),(.stable 1 54,9),(.stable 1 59,7),
  (.stable 2 54,3),(.stable 4 54,1),(.stable 8 53,5),(.stable 8 54,4),(.stable 9 53,2),
  (.stable 10 54,3),(.stable 34 54,1),(.join 1 20,1),(.join 1 36,1),(.join 1 50,1),
  (.join 2 12,1),(.join 2 17,1),(.join 2 36,1),(.join 2 49,1),(.join 3 48,3),
  (.join 4 32,2),(.join 4 42,1),(.join 4 48,1),(.join 5 6,1),(.join 5 24,2),
  (.join 6 16,1),(.join 6 24,1),(.join 9 36,3),(.join 10 20,1),(.join 10 48,1),
  (.join 12 26,1),(.join 12 56,1),(.join 14 40,2),(.join 16 32,2),(.join 16 34,1),
  (.join 16 41,1),(.join 16 44,1),(.join 17 32,2),(.join 18 32,1),(.join 18 40,2),
  (.join 20 25,1),(.join 24 33,2),(.join 28 40,1),(.join 33 34,1),(.absent 0,11),
  (.present 1,50),(.upper 4,2),(.upper 11,1),(.upper 12,2),(.upper 13,1),
  (.upper 16,1),(.present 63,11)
}
private theorem sevenSix9OrdLeaf1Valid :
    ∀ e∈sevenSix9OrdLeaf1Rows,validMaskRow (range 64) sevenSix9Moves sevenSix9OrdLeaf1Yes sevenSix9OrdLeaf1No e.1=true := by decide
private theorem sevenSix9OrdLeaf1Offset : maskCertificateOffset sevenSix9OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix9OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix9OrdLeaf1Rows a=(1:ℤ)*sevenSix9OrdScore a := by decide
private def sevenSix9OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix9OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix9OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,3),(.stable 2 23,5),(.stable 2 27,3),(.stable 2 31,7),(.stable 2 39,5),
  (.stable 2 43,3),(.stable 2 47,7),(.stable 2 53,9),(.stable 2 54,5),(.stable 2 59,7),
  (.stable 4 53,5),(.stable 8 53,7),(.stable 8 54,2),(.stable 10 54,3),(.stable 12 54,2),
  (.join 2 5,1),(.join 2 17,1),(.join 2 32,1),(.join 2 33,1),(.join 2 44,1),
  (.join 2 49,2),(.join 3 50,3),(.join 4 56,2),(.join 5 16,1),(.join 5 32,1),
  (.join 6 18,1),(.join 6 24,1),(.join 6 32,1),(.join 9 12,1),(.join 9 20,2),
  (.join 9 56,2),(.join 10 36,2),(.join 12 18,1),(.join 12 33,1),(.join 13 40,2),
  (.join 14 16,1),(.join 16 33,1),(.join 16 34,3),(.join 16 40,1),(.join 17 32,2),
  (.join 18 48,1),(.join 20 32,1),(.join 24 34,1),(.join 24 36,1),(.join 24 40,2),
  (.join 25 28,1),(.join 26 32,1),(.join 41 48,1),(.join 42 48,1),(.absent 0,11),
  (.absent 1,7),(.present 2,54),(.upper 11,1),(.present 63,11)
}
private theorem sevenSix9OrdLeaf2Valid :
    ∀ e∈sevenSix9OrdLeaf2Rows,validMaskRow (range 64) sevenSix9Moves sevenSix9OrdLeaf2Yes sevenSix9OrdLeaf2No e.1=true := by decide
private theorem sevenSix9OrdLeaf2Offset : maskCertificateOffset sevenSix9OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix9OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix9OrdLeaf2Rows a=(1:ℤ)*sevenSix9OrdScore a := by decide
private def sevenSix9OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix9OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix9OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 53,2),(.stable 4 15,2),(.stable 4 23,3),(.stable 5 23,2),(.stable 5 27,1),
  (.stable 6 39,1),(.stable 6 54,2),(.stable 8 39,2),(.stable 8 53,7),(.stable 9 23,2),
  (.stable 9 27,1),(.stable 9 43,2),(.stable 10 39,4),(.stable 11 27,1),(.stable 12 39,1),
  (.stable 12 54,4),(.stable 14 15,1),(.stable 16 15,4),(.stable 16 53,3),(.stable 17 39,2),
  (.stable 18 54,3),(.stable 20 53,2),(.stable 24 43,4),(.stable 24 54,1),(.stable 26 27,1),
  (.stable 32 23,2),(.stable 32 27,3),(.stable 32 39,2),(.stable 33 39,2),(.stable 40 43,1),
  (.stable 42 54,1),(.stable 44 54,1),(.stable 48 23,3),(.join 3 4,1),(.join 4 25,1),
  (.join 10 36,1),(.join 13 40,1),(.join 17 40,1),(.join 20 40,1),(.join 28 40,1),
  (.join 33 34,1),(.join 34 36,1),(.join 34 56,1),(.join 36 41,1),(.absent 0,11),
  (.absent 1,7),(.absent 2,7),(.lower 19,1),(.lower 21,1),(.lower 22,1),
  (.lower 29,2),(.lower 30,3),(.lower 37,1),(.lower 45,1),(.lower 46,2),
  (.lower 49,1),(.lower 50,1),(.lower 51,5),(.lower 52,1),(.lower 57,2),
  (.lower 58,2),(.lower 60,1),(.present 63,11)
}
private theorem sevenSix9OrdLeaf3Valid :
    ∀ e∈sevenSix9OrdLeaf3Rows,validMaskRow (range 64) sevenSix9Moves sevenSix9OrdLeaf3Yes sevenSix9OrdLeaf3No e.1=true := by decide
private theorem sevenSix9OrdLeaf3Offset : maskCertificateOffset sevenSix9OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix9OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix9OrdLeaf3Rows a=(1:ℤ)*sevenSix9OrdScore a := by decide
private theorem sevenSix9_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix9Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix9OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix9_full_move
    rw [sevenSix9_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix9Moves sevenSix9OrdLeaf0Yes sevenSix9OrdLeaf0No
      sevenSix9OrdScore sevenSix9OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix9OrdLeaf0Valid (by decide) sevenSix9OrdLeaf0Offset sevenSix9OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix9OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix9OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix9Moves sevenSix9OrdLeaf1Yes sevenSix9OrdLeaf1No
        sevenSix9OrdScore sevenSix9OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix9OrdLeaf1Valid (by decide) sevenSix9OrdLeaf1Offset sevenSix9OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix9OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix9OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix9Moves sevenSix9OrdLeaf2Yes sevenSix9OrdLeaf2No
          sevenSix9OrdScore sevenSix9OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix9OrdLeaf2Valid (by decide) sevenSix9OrdLeaf2Offset sevenSix9OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix9OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix9OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix9Moves sevenSix9OrdLeaf3Yes sevenSix9OrdLeaf3No
          sevenSix9OrdScore sevenSix9OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix9OrdLeaf3Valid (by decide) sevenSix9OrdLeaf3Offset sevenSix9OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix9OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix9OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix9IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix9Weights (decodeSubset 6 a)
private def sevenSix9IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix9IntLeaf0No : Finset ℕ := ∅
private def sevenSix9IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,8),(.stable 0 23,17),(.stable 0 27,8),(.stable 0 31,33),(.stable 0 39,17),
  (.stable 0 43,8),(.stable 0 47,33),(.stable 0 53,17),(.stable 0 54,17),(.stable 0 55,44),
  (.stable 0 59,33),(.stable 8 53,13),(.stable 8 54,6),(.stable 10 54,18),(.stable 12 54,2),
  (.join 1 50,2),(.join 6 24,8),(.join 9 48,4),(.join 12 34,8),(.join 12 48,6),
  (.join 12 49,2),(.join 13 32,8),(.join 17 44,8),(.join 18 33,13),(.join 20 41,6),
  (.join 20 42,1),(.join 21 40,2),(.join 22 40,2),(.join 25 28,8),(.join 25 48,1),
  (.join 26 42,8),(.join 26 44,1),(.join 28 34,1),(.join 35 48,2),(.join 37 56,2),
  (.join 38 56,2),(.join 41 56,3),(.join 52 56,2),(.present 0,224),(.upper 1,14),
  (.upper 2,16),(.upper 3,13),(.upper 4,16),(.upper 5,13),(.upper 6,5),
  (.upper 7,2),(.upper 9,14),(.upper 11,9),(.upper 13,1),(.upper 14,9),
  (.upper 16,16),(.upper 17,5),(.upper 19,2),(.upper 20,6),(.upper 24,10),
  (.upper 32,8),(.upper 34,4),(.upper 36,13),(.upper 40,14),(.present 63,66)
}
private theorem sevenSix9IntLeaf0Valid :
    ∀ e∈sevenSix9IntLeaf0Rows,validMaskRow (range 64) sevenSix9Moves sevenSix9IntLeaf0Yes sevenSix9IntLeaf0No e.1=true := by decide
private theorem sevenSix9IntLeaf0Offset : maskCertificateOffset sevenSix9IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix9IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix9IntLeaf0Rows a=(1:ℤ)*sevenSix9IntScore a := by decide
private def sevenSix9IntLeaf1Yes : Finset ℕ := {63}
private def sevenSix9IntLeaf1No : Finset ℕ := {0}
private def sevenSix9IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 47,16),(.stable 2 15,8),(.stable 2 23,2),(.stable 2 31,6),(.stable 3 23,13),
  (.stable 4 27,16),(.stable 5 27,6),(.stable 5 39,7),(.stable 6 39,8),(.stable 6 53,5),
  (.stable 7 23,2),(.stable 8 43,7),(.stable 8 53,10),(.stable 9 27,5),(.stable 9 53,11),
  (.stable 10 54,13),(.stable 11 59,9),(.stable 12 53,4),(.stable 12 54,14),(.stable 13 23,2),
  (.stable 16 39,16),(.stable 18 39,13),(.stable 19 43,2),(.stable 20 39,3),(.stable 20 53,4),
  (.stable 20 54,6),(.stable 21 39,2),(.stable 24 43,12),(.stable 25 27,3),(.stable 26 15,3),
  (.stable 32 15,16),(.stable 33 53,13),(.stable 34 15,1),(.stable 37 39,2),(.stable 38 23,2),
  (.stable 40 27,3),(.stable 41 43,1),(.stable 42 27,7),(.stable 44 54,6),(.stable 48 54,11),
  (.stable 49 23,1),(.stable 52 23,2),(.stable 56 53,8),(.join 8 22,2),(.join 9 28,1),
  (.join 9 56,1),(.join 10 36,5),(.join 13 17,1),(.join 13 25,6),(.join 14 26,6),
  (.join 14 44,3),(.join 17 34,5),(.join 17 40,7),(.join 24 34,6),(.join 28 40,8),
  (.join 34 49,1),(.join 35 48,2),(.join 36 41,8),(.join 42 50,2),(.absent 0,11),
  (.lower 51,9),(.present 63,66)
}
private theorem sevenSix9IntLeaf1Valid :
    ∀ e∈sevenSix9IntLeaf1Rows,validMaskRow (range 64) sevenSix9Moves sevenSix9IntLeaf1Yes sevenSix9IntLeaf1No e.1=true := by decide
private theorem sevenSix9IntLeaf1Offset : maskCertificateOffset sevenSix9IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix9IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix9IntLeaf1Rows a=(1:ℤ)*sevenSix9IntScore a := by decide
private theorem sevenSix9_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix9Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix9IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix9_full_move
    rw [sevenSix9_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix9Moves sevenSix9IntLeaf0Yes sevenSix9IntLeaf0No
      sevenSix9IntScore sevenSix9IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix9IntLeaf0Valid (by decide) sevenSix9IntLeaf0Offset sevenSix9IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix9IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix9IntLeaf0No,notMem_empty] at ha
  ·
    refine linear_mask_certificate (range 64) S sevenSix9Moves sevenSix9IntLeaf1Yes sevenSix9IntLeaf1No
      sevenSix9IntScore sevenSix9IntLeaf1Rows 1 sub cl stable ?_ ?_
      sevenSix9IntLeaf1Valid (by decide) sevenSix9IntLeaf1Offset sevenSix9IntLeaf1Coeff
    · intro a ha
      simp only [sevenSix9IntLeaf1Yes,mem_singleton] at ha
      subst a; exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix9IntLeaf1No,mem_singleton] at ha
      subst a; exact h_0 aS

theorem sevenOnSixCase9_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 9),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix9Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix9Weights A) := by
  rw [sevenSix9_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix9Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix9Seeds one A a
    rw [sevenSix9_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix9Moves (maskWeightedIntrinsic sevenSix9Weights)
      sevenSix9_moves_bound sevenSix9_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix9Moves (maskWeightedOrdinary sevenSix9Weights)
      sevenSix9_moves_bound sevenSix9_ord_mask_law J cl stable⟩

def sevenSix10Weights (i : Fin 6) : ℕ := if i.val=0 then 4 else if i.val=1 then 4 else if i.val=2 then 3 else if i.val=3 then 3 else if i.val=4 then 3 else 3
private def sevenSix10Moves : Finset ℕ := {0,15,23,27,31,39,43,47,53,55,58,59,63}
private def sevenSix10Seeds : Finset (Finset (Fin 6)) :=
  ({58,53,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix10_moves_generated :
    generatedFamily sevenSix10Seeds=sevenSix10Moves.image (decodeSubset 6) := by decide
private theorem sevenSix10_moves_bound : ∀ t∈sevenSix10Moves,t<2^6 := by decide
private theorem sevenSix10_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix10_full_move : (63:ℕ)∈sevenSix10Moves := by decide
private theorem sevenSix10_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 10)=sevenSix10Seeds := by decide

private def sevenSix10OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix10Weights (decodeSubset 6 a)
private def sevenSix10OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix10OrdLeaf0No : Finset ℕ := ∅
private def sevenSix10OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,8),(.stable 0 23,8),(.stable 0 27,8),(.stable 0 31,14),(.stable 0 39,8),
  (.stable 0 43,8),(.stable 0 47,14),(.stable 0 53,6),(.stable 0 55,14),(.stable 0 58,6),
  (.stable 0 59,14),(.stable 4 58,12),(.stable 8 53,12),(.join 1 2,6),(.join 1 6,2),
  (.join 1 18,2),(.join 1 28,2),(.join 2 9,2),(.join 3 32,2),(.join 3 48,8),
  (.join 4 16,2),(.join 5 24,2),(.join 5 40,2),(.join 5 44,2),(.join 6 40,4),
  (.join 9 20,2),(.join 9 36,2),(.join 10 20,6),(.join 12 34,4),(.join 18 36,4),
  (.join 20 34,2),(.join 24 33,6),(.join 36 56,2),(.join 40 52,2),(.present 0,88),
  (.upper 2,4),(.upper 8,2),(.upper 12,4),(.upper 16,12),(.upper 17,6),
  (.upper 32,12),(.upper 46,2),(.present 63,20)
}
private theorem sevenSix10OrdLeaf0Valid :
    ∀ e∈sevenSix10OrdLeaf0Rows,validMaskRow (range 64) sevenSix10Moves sevenSix10OrdLeaf0Yes sevenSix10OrdLeaf0No e.1=true := by decide
private theorem sevenSix10OrdLeaf0Offset : maskCertificateOffset sevenSix10OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix10OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix10OrdLeaf0Rows a=(1:ℤ)*sevenSix10OrdScore a := by decide
private def sevenSix10OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix10OrdLeaf1No : Finset ℕ := {0}
private def sevenSix10OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,8),(.stable 1 23,8),(.stable 1 27,8),(.stable 1 31,14),(.stable 1 39,8),
  (.stable 1 43,8),(.stable 1 47,14),(.stable 1 53,6),(.stable 1 55,14),(.stable 1 58,14),
  (.stable 4 58,12),(.stable 8 53,5),(.stable 24 53,5),(.stable 44 53,2),(.stable 48 58,6),
  (.join 1 28,5),(.join 1 50,2),(.join 1 56,2),(.join 2 9,2),(.join 2 12,1),
  (.join 2 33,2),(.join 2 52,4),(.join 3 6,2),(.join 3 16,2),(.join 5 24,2),
  (.join 5 40,4),(.join 6 16,1),(.join 6 48,2),(.join 8 22,1),(.join 8 49,4),
  (.join 9 36,4),(.join 10 20,4),(.join 10 36,2),(.join 12 16,3),(.join 12 34,4),
  (.join 14 24,1),(.join 16 33,4),(.join 16 34,2),(.join 16 36,2),(.join 17 18,6),
  (.join 19 32,6),(.join 20 40,4),(.absent 0,20),(.present 1,99),(.upper 2,3),
  (.upper 4,2),(.upper 6,1),(.upper 8,4),(.upper 29,1),(.upper 32,8),
  (.upper 45,2),(.present 63,20)
}
private theorem sevenSix10OrdLeaf1Valid :
    ∀ e∈sevenSix10OrdLeaf1Rows,validMaskRow (range 64) sevenSix10Moves sevenSix10OrdLeaf1Yes sevenSix10OrdLeaf1No e.1=true := by decide
private theorem sevenSix10OrdLeaf1Offset : maskCertificateOffset sevenSix10OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix10OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix10OrdLeaf1Rows a=(1:ℤ)*sevenSix10OrdScore a := by decide
private def sevenSix10OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix10OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix10OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,8),(.stable 2 23,8),(.stable 2 27,8),(.stable 2 31,14),(.stable 2 39,8),
  (.stable 2 43,8),(.stable 2 47,14),(.stable 2 53,14),(.stable 2 58,6),(.stable 2 59,14),
  (.stable 4 53,6),(.stable 4 58,8),(.stable 6 58,2),(.stable 8 53,12),(.stable 44 58,2),
  (.join 2 12,2),(.join 2 28,2),(.join 2 32,2),(.join 3 32,2),(.join 3 48,2),
  (.join 5 6,2),(.join 5 24,2),(.join 5 40,2),(.join 6 40,2),(.join 8 52,2),
  (.join 9 10,2),(.join 9 20,4),(.join 10 20,2),(.join 10 36,2),(.join 12 34,2),
  (.join 12 56,2),(.join 14 16,2),(.join 17 18,2),(.join 17 34,4),(.join 18 36,4),
  (.join 20 34,2),(.join 24 33,6),(.absent 0,20),(.absent 1,12),(.present 2,96),
  (.upper 12,2),(.upper 16,12),(.upper 32,10),(.upper 36,2),(.upper 40,4),
  (.lower 45,4),(.upper 48,6),(.lower 51,2),(.present 63,20)
}
private theorem sevenSix10OrdLeaf2Valid :
    ∀ e∈sevenSix10OrdLeaf2Rows,validMaskRow (range 64) sevenSix10Moves sevenSix10OrdLeaf2Yes sevenSix10OrdLeaf2No e.1=true := by decide
private theorem sevenSix10OrdLeaf2Offset : maskCertificateOffset sevenSix10OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix10OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix10OrdLeaf2Rows a=(1:ℤ)*sevenSix10OrdScore a := by decide
private def sevenSix10OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix10OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix10OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 53,2),(.stable 4 15,8),(.stable 4 23,4),(.stable 5 23,4),(.stable 5 39,2),
  (.stable 6 39,6),(.stable 8 53,12),(.stable 8 58,2),(.stable 10 27,6),(.stable 12 39,8),
  (.stable 16 15,14),(.stable 17 27,2),(.stable 17 53,2),(.stable 18 39,4),(.stable 20 58,8),
  (.stable 24 43,4),(.stable 28 58,2),(.stable 32 27,10),(.stable 32 43,4),(.stable 34 43,4),
  (.stable 36 53,4),(.stable 40 15,6),(.stable 40 58,2),(.stable 48 23,8),(.stable 52 58,2),
  (.stable 56 58,2),(.join 3 4,2),(.join 9 36,4),(.join 9 44,2),(.join 17 18,2),
  (.join 24 33,4),(.join 33 34,2),(.absent 0,20),(.absent 1,12),(.absent 2,12),
  (.lower 11,2),(.lower 29,6),(.lower 30,6),(.lower 46,6),(.lower 51,8),
  (.lower 54,6),(.lower 57,2),(.lower 60,4),(.present 63,20)
}
private theorem sevenSix10OrdLeaf3Valid :
    ∀ e∈sevenSix10OrdLeaf3Rows,validMaskRow (range 64) sevenSix10Moves sevenSix10OrdLeaf3Yes sevenSix10OrdLeaf3No e.1=true := by decide
private theorem sevenSix10OrdLeaf3Offset : maskCertificateOffset sevenSix10OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix10OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix10OrdLeaf3Rows a=(1:ℤ)*sevenSix10OrdScore a := by decide
private theorem sevenSix10_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix10Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix10OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix10_full_move
    rw [sevenSix10_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix10Moves sevenSix10OrdLeaf0Yes sevenSix10OrdLeaf0No
      sevenSix10OrdScore sevenSix10OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix10OrdLeaf0Valid (by decide) sevenSix10OrdLeaf0Offset sevenSix10OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix10OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix10OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix10Moves sevenSix10OrdLeaf1Yes sevenSix10OrdLeaf1No
        sevenSix10OrdScore sevenSix10OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix10OrdLeaf1Valid (by decide) sevenSix10OrdLeaf1Offset sevenSix10OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix10OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix10OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix10Moves sevenSix10OrdLeaf2Yes sevenSix10OrdLeaf2No
          sevenSix10OrdScore sevenSix10OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix10OrdLeaf2Valid (by decide) sevenSix10OrdLeaf2Offset sevenSix10OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix10OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix10OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix10Moves sevenSix10OrdLeaf3Yes sevenSix10OrdLeaf3No
          sevenSix10OrdScore sevenSix10OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix10OrdLeaf3Valid (by decide) sevenSix10OrdLeaf3Offset sevenSix10OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix10OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix10OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix10IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix10Weights (decodeSubset 6 a)
private def sevenSix10IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix10IntLeaf0No : Finset ℕ := ∅
private def sevenSix10IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,26),(.stable 0 23,26),(.stable 0 27,26),(.stable 0 31,67),(.stable 0 39,26),
  (.stable 0 43,26),(.stable 0 47,67),(.stable 0 53,17),(.stable 0 55,67),(.stable 0 58,17),
  (.stable 0 59,67),(.stable 4 58,31),(.stable 6 58,1),(.stable 8 53,9),(.join 1 44,17),
  (.join 3 48,2),(.join 6 24,7),(.join 6 40,17),(.join 9 52,17),(.join 12 17,7),
  (.join 12 48,8),(.join 13 20,10),(.join 14 48,10),(.join 17 34,3),(.join 18 33,18),
  (.join 20 34,7),(.join 20 50,10),(.join 21 41,3),(.join 22 56,7),(.join 24 38,10),
  (.join 24 49,10),(.join 25 36,10),(.join 26 28,10),(.join 28 33,7),(.join 35 48,3),
  (.join 37 56,10),(.join 41 48,7),(.present 0,412),(.upper 1,11),(.upper 2,28),
  (.upper 3,18),(.upper 5,25),(.upper 7,3),(.upper 8,22),(.upper 9,8),
  (.upper 10,25),(.upper 11,3),(.upper 12,15),(.upper 16,31),(.upper 17,15),
  (.upper 18,7),(.upper 19,3),(.upper 20,3),(.upper 21,7),(.upper 22,3),
  (.upper 24,3),(.upper 32,31),(.upper 34,15),(.upper 36,20),(.upper 40,13),
  (.upper 42,10),(.upper 62,3),(.present 63,120)
}
private theorem sevenSix10IntLeaf0Valid :
    ∀ e∈sevenSix10IntLeaf0Rows,validMaskRow (range 64) sevenSix10Moves sevenSix10IntLeaf0Yes sevenSix10IntLeaf0No e.1=true := by decide
private theorem sevenSix10IntLeaf0Offset : maskCertificateOffset sevenSix10IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix10IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix10IntLeaf0Rows a=(1:ℤ)*sevenSix10IntScore a := by decide
private def sevenSix10IntLeaf1Yes : Finset ℕ := {63}
private def sevenSix10IntLeaf1No : Finset ℕ := {0}
private def sevenSix10IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 47,56),(.stable 2 15,46),(.stable 3 23,20),(.stable 4 23,32),(.stable 4 27,10),
  (.stable 5 27,16),(.stable 6 39,39),(.stable 7 15,6),(.stable 8 23,42),(.stable 9 23,35),
  (.stable 9 27,15),(.stable 10 27,22),(.stable 10 39,25),(.stable 11 43,6),(.stable 12 39,18),
  (.stable 12 53,26),(.stable 14 58,11),(.stable 16 39,53),(.stable 17 43,16),(.stable 18 39,50),
  (.stable 19 43,6),(.stable 20 58,55),(.stable 21 39,20),(.stable 24 53,26),(.stable 25 53,20),
  (.stable 26 27,15),(.stable 28 15,31),(.stable 28 58,3),(.stable 32 27,25),(.stable 32 39,13),
  (.stable 32 43,24),(.stable 33 53,30),(.stable 34 43,16),(.stable 34 58,34),(.stable 35 43,6),
  (.stable 36 58,43),(.stable 37 15,20),(.stable 40 15,15),(.stable 41 53,6),(.stable 44 53,34),
  (.stable 48 27,33),(.stable 49 27,20),(.stable 52 23,11),(.stable 52 53,4),(.stable 56 27,34),
  (.join 2 52,10),(.join 3 50,20),(.join 4 42,20),(.join 5 24,34),(.join 6 48,11),
  (.join 8 22,20),(.join 10 36,3),(.join 12 48,16),(.join 13 33,20),(.join 14 16,9),
  (.join 17 40,34),(.join 20 26,5),(.join 36 41,14),(.join 38 40,11),(.join 38 52,9),
  (.absent 0,40),(.lower 51,32),(.lower 54,4),(.present 63,240)
}
private theorem sevenSix10IntLeaf1Valid :
    ∀ e∈sevenSix10IntLeaf1Rows,validMaskRow (range 64) sevenSix10Moves sevenSix10IntLeaf1Yes sevenSix10IntLeaf1No e.1=true := by decide
private theorem sevenSix10IntLeaf1Offset : maskCertificateOffset sevenSix10IntLeaf1Rows<(2:ℤ) := by decide
private theorem sevenSix10IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix10IntLeaf1Rows a=(2:ℤ)*sevenSix10IntScore a := by decide
private theorem sevenSix10_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix10Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix10IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix10_full_move
    rw [sevenSix10_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix10Moves sevenSix10IntLeaf0Yes sevenSix10IntLeaf0No
      sevenSix10IntScore sevenSix10IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix10IntLeaf0Valid (by decide) sevenSix10IntLeaf0Offset sevenSix10IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix10IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix10IntLeaf0No,notMem_empty] at ha
  ·
    refine linear_mask_certificate (range 64) S sevenSix10Moves sevenSix10IntLeaf1Yes sevenSix10IntLeaf1No
      sevenSix10IntScore sevenSix10IntLeaf1Rows 2 sub cl stable ?_ ?_
      sevenSix10IntLeaf1Valid (by decide) sevenSix10IntLeaf1Offset sevenSix10IntLeaf1Coeff
    · intro a ha
      simp only [sevenSix10IntLeaf1Yes,mem_singleton] at ha
      subst a; exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix10IntLeaf1No,mem_singleton] at ha
      subst a; exact h_0 aS

theorem sevenOnSixCase10_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 10),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix10Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix10Weights A) := by
  rw [sevenSix10_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix10Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix10Seeds one A a
    rw [sevenSix10_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix10Moves (maskWeightedIntrinsic sevenSix10Weights)
      sevenSix10_moves_bound sevenSix10_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix10Moves (maskWeightedOrdinary sevenSix10Weights)
      sevenSix10_moves_bound sevenSix10_ord_mask_law J cl stable⟩

def sevenSix11Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix11Moves : Finset ℕ := {0,15,23,27,31,39,43,47,53,55,59,60,61,63}
private def sevenSix11Seeds : Finset (Finset (Fin 6)) :=
  ({60,53,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix11_moves_generated :
    generatedFamily sevenSix11Seeds=sevenSix11Moves.image (decodeSubset 6) := by decide
private theorem sevenSix11_moves_bound : ∀ t∈sevenSix11Moves,t<2^6 := by decide
private theorem sevenSix11_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix11_full_move : (63:ℕ)∈sevenSix11Moves := by decide
private theorem sevenSix11_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 11)=sevenSix11Seeds := by decide

private def sevenSix11OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix11Weights (decodeSubset 6 a)
private def sevenSix11OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix11OrdLeaf0No : Finset ℕ := ∅
private def sevenSix11OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 31,4),(.stable 0 39,2),
  (.stable 0 43,2),(.stable 0 47,4),(.stable 0 53,2),(.stable 0 55,4),(.stable 0 59,4),
  (.stable 0 60,2),(.stable 0 61,4),(.stable 2 60,4),(.join 3 48,2),(.join 5 40,2),
  (.join 6 48,2),(.join 8 16,2),(.join 8 17,2),(.join 9 20,2),(.join 10 36,2),
  (.join 12 18,2),(.join 16 32,2),(.join 24 33,2),(.join 24 34,2),(.join 25 32,2),
  (.present 0,28),(.upper 1,4),(.upper 4,4),(.upper 57,2),(.present 63,6)
}
private theorem sevenSix11OrdLeaf0Valid :
    ∀ e∈sevenSix11OrdLeaf0Rows,validMaskRow (range 64) sevenSix11Moves sevenSix11OrdLeaf0Yes sevenSix11OrdLeaf0No e.1=true := by decide
private theorem sevenSix11OrdLeaf0Offset : maskCertificateOffset sevenSix11OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix11OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix11OrdLeaf0Rows a=(1:ℤ)*sevenSix11OrdScore a := by decide
private def sevenSix11OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix11OrdLeaf1No : Finset ℕ := {0}
private def sevenSix11OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 31,4),(.stable 1 39,2),
  (.stable 1 43,2),(.stable 1 47,4),(.stable 1 53,2),(.stable 1 55,4),(.stable 1 59,4),
  (.stable 1 60,4),(.stable 2 60,4),(.stable 4 60,2),(.join 3 48,2),(.join 5 24,2),
  (.join 6 40,2),(.join 8 34,2),(.join 9 32,2),(.join 10 20,2),(.join 12 33,2),
  (.join 16 41,2),(.join 16 42,2),(.join 18 36,2),(.absent 0,6),(.present 1,28),
  (.upper 4,2),(.upper 8,2),(.upper 17,2),(.upper 32,2),(.present 63,6)
}
private theorem sevenSix11OrdLeaf1Valid :
    ∀ e∈sevenSix11OrdLeaf1Rows,validMaskRow (range 64) sevenSix11Moves sevenSix11OrdLeaf1Yes sevenSix11OrdLeaf1No e.1=true := by decide
private theorem sevenSix11OrdLeaf1Offset : maskCertificateOffset sevenSix11OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix11OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix11OrdLeaf1Rows a=(1:ℤ)*sevenSix11OrdScore a := by decide
private def sevenSix11OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix11OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix11OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 27,2),(.stable 4 61,4),(.stable 5 53,2),
  (.stable 6 60,2),(.stable 8 43,2),(.stable 8 60,2),(.stable 10 60,2),(.stable 16 15,4),
  (.stable 17 43,2),(.stable 20 39,2),(.stable 32 15,4),(.stable 33 39,2),(.stable 40 27,2),
  (.stable 48 23,2),(.join 9 36,2),(.join 12 18,2),(.join 24 34,2),(.absent 0,6),
  (.absent 1,4),(.lower 29,2),(.lower 46,2),(.lower 51,2),(.lower 54,2),
  (.lower 57,2),(.present 63,6)
}
private theorem sevenSix11OrdLeaf2Valid :
    ∀ e∈sevenSix11OrdLeaf2Rows,validMaskRow (range 64) sevenSix11Moves sevenSix11OrdLeaf2Yes sevenSix11OrdLeaf2No e.1=true := by decide
private theorem sevenSix11OrdLeaf2Offset : maskCertificateOffset sevenSix11OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix11OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix11OrdLeaf2Rows a=(1:ℤ)*sevenSix11OrdScore a := by decide
private theorem sevenSix11_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix11Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix11OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix11_full_move
    rw [sevenSix11_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix11Moves sevenSix11OrdLeaf0Yes sevenSix11OrdLeaf0No
      sevenSix11OrdScore sevenSix11OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix11OrdLeaf0Valid (by decide) sevenSix11OrdLeaf0Offset sevenSix11OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix11OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix11OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix11Moves sevenSix11OrdLeaf1Yes sevenSix11OrdLeaf1No
        sevenSix11OrdScore sevenSix11OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix11OrdLeaf1Valid (by decide) sevenSix11OrdLeaf1Offset sevenSix11OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix11OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix11OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix11Moves sevenSix11OrdLeaf2Yes sevenSix11OrdLeaf2No
        sevenSix11OrdScore sevenSix11OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix11OrdLeaf2Valid (by decide) sevenSix11OrdLeaf2Offset sevenSix11OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix11OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix11OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix11IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix11Weights (decodeSubset 6 a)
private def sevenSix11IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix11IntLeaf0No : Finset ℕ := ∅
private def sevenSix11IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 31,19),(.stable 0 39,6),
  (.stable 0 43,6),(.stable 0 47,19),(.stable 0 53,6),(.stable 0 55,19),(.stable 0 59,19),
  (.stable 0 60,6),(.stable 0 61,19),(.stable 18 60,5),(.stable 34 60,8),(.join 1 44,3),
  (.join 2 8,1),(.join 2 12,3),(.join 3 48,3),(.join 5 24,3),(.join 10 36,6),
  (.join 10 56,3),(.join 13 32,3),(.join 14 16,6),(.join 16 41,3),(.join 18 33,3),
  (.join 20 38,3),(.join 20 42,3),(.join 21 25,3),(.join 22 52,3),(.join 24 33,5),
  (.join 26 40,3),(.join 28 50,3),(.present 0,131),(.upper 1,6),(.upper 2,5),
  (.upper 3,5),(.upper 4,9),(.upper 5,5),(.upper 6,8),(.upper 7,3),
  (.upper 8,8),(.upper 9,8),(.upper 11,3),(.upper 12,5),(.upper 17,8),
  (.upper 19,3),(.upper 20,2),(.upper 32,6),(.upper 35,3),(.upper 36,2),
  (.upper 37,3),(.upper 40,5),(.upper 48,5),(.upper 49,3),(.upper 57,2),
  (.present 63,36)
}
private theorem sevenSix11IntLeaf0Valid :
    ∀ e∈sevenSix11IntLeaf0Rows,validMaskRow (range 64) sevenSix11Moves sevenSix11IntLeaf0Yes sevenSix11IntLeaf0No e.1=true := by decide
private theorem sevenSix11IntLeaf0Offset : maskCertificateOffset sevenSix11IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix11IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix11IntLeaf0Rows a=(1:ℤ)*sevenSix11IntScore a := by decide
private def sevenSix11IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix11IntLeaf1No : Finset ℕ := {0}
private def sevenSix11IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 31,19),(.stable 1 39,6),
  (.stable 1 43,6),(.stable 1 47,19),(.stable 1 53,6),(.stable 1 55,19),(.stable 1 59,19),
  (.stable 1 60,19),(.stable 2 60,6),(.stable 6 60,2),(.stable 12 60,6),(.stable 14 60,3),
  (.join 2 52,3),(.join 5 40,3),(.join 6 40,4),(.join 6 48,2),(.join 8 21,3),
  (.join 9 20,3),(.join 10 36,2),(.join 10 48,6),(.join 16 35,3),(.join 16 38,1),
  (.join 18 28,3),(.join 20 42,3),(.join 22 24,3),(.join 24 38,2),(.join 24 49,3),
  (.join 26 36,3),(.join 33 44,3),(.join 33 50,3),(.join 41 56,3),(.absent 0,6),
  (.present 1,122),(.upper 3,8),(.upper 4,9),(.upper 5,5),(.upper 7,3),
  (.upper 8,6),(.upper 9,5),(.upper 11,3),(.upper 12,2),(.upper 13,3),
  (.upper 16,5),(.upper 17,8),(.upper 18,5),(.upper 19,3),(.upper 20,2),
  (.upper 25,3),(.upper 32,9),(.upper 33,2),(.upper 34,8),(.upper 36,3),
  (.upper 37,3),(.upper 40,1),(.present 63,36)
}
private theorem sevenSix11IntLeaf1Valid :
    ∀ e∈sevenSix11IntLeaf1Rows,validMaskRow (range 64) sevenSix11Moves sevenSix11IntLeaf1Yes sevenSix11IntLeaf1No e.1=true := by decide
private theorem sevenSix11IntLeaf1Offset : maskCertificateOffset sevenSix11IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix11IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix11IntLeaf1Rows a=(1:ℤ)*sevenSix11IntScore a := by decide
private def sevenSix11IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix11IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix11IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,6),(.stable 2 27,2),(.stable 2 31,5),(.stable 3 47,16),(.stable 4 61,18),
  (.stable 5 27,11),(.stable 5 43,5),(.stable 6 39,12),(.stable 6 53,4),(.stable 7 15,6),
  (.stable 9 23,16),(.stable 10 27,10),(.stable 11 43,6),(.stable 12 39,16),(.stable 14 60,6),
  (.stable 16 39,12),(.stable 17 43,10),(.stable 17 60,6),(.stable 18 60,4),(.stable 19 23,6),
  (.stable 20 53,12),(.stable 22 23,6),(.stable 24 43,12),(.stable 26 15,6),(.stable 28 53,4),
  (.stable 32 15,1),(.stable 32 23,17),(.stable 33 27,6),(.stable 34 60,16),(.stable 36 61,4),
  (.stable 38 60,6),(.stable 40 27,10),(.stable 41 43,6),(.stable 42 60,6),(.stable 44 60,1),
  (.stable 48 23,5),(.stable 48 60,5),(.stable 52 61,6),(.stable 56 60,6),(.join 2 44,5),
  (.join 8 21,6),(.join 8 49,6),(.join 8 50,6),(.join 10 48,6),(.join 13 33,6),
  (.join 16 35,6),(.join 18 36,12),(.join 20 25,4),(.join 24 33,4),(.join 25 28,2),
  (.join 37 40,6),(.absent 0,12),(.absent 1,18),(.lower 30,12),(.lower 46,7),
  (.lower 51,6),(.lower 57,2),(.present 63,72)
}
private theorem sevenSix11IntLeaf2Valid :
    ∀ e∈sevenSix11IntLeaf2Rows,validMaskRow (range 64) sevenSix11Moves sevenSix11IntLeaf2Yes sevenSix11IntLeaf2No e.1=true := by decide
private theorem sevenSix11IntLeaf2Offset : maskCertificateOffset sevenSix11IntLeaf2Rows<(2:ℤ) := by decide
private theorem sevenSix11IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix11IntLeaf2Rows a=(2:ℤ)*sevenSix11IntScore a := by decide
private theorem sevenSix11_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix11Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix11IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix11_full_move
    rw [sevenSix11_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix11Moves sevenSix11IntLeaf0Yes sevenSix11IntLeaf0No
      sevenSix11IntScore sevenSix11IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix11IntLeaf0Valid (by decide) sevenSix11IntLeaf0Offset sevenSix11IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix11IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix11IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix11Moves sevenSix11IntLeaf1Yes sevenSix11IntLeaf1No
        sevenSix11IntScore sevenSix11IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix11IntLeaf1Valid (by decide) sevenSix11IntLeaf1Offset sevenSix11IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix11IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix11IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix11Moves sevenSix11IntLeaf2Yes sevenSix11IntLeaf2No
        sevenSix11IntScore sevenSix11IntLeaf2Rows 2 sub cl stable ?_ ?_
        sevenSix11IntLeaf2Valid (by decide) sevenSix11IntLeaf2Offset sevenSix11IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix11IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix11IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase11_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 11),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix11Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix11Weights A) := by
  rw [sevenSix11_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix11Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix11Seeds one A a
    rw [sevenSix11_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix11Moves (maskWeightedIntrinsic sevenSix11Weights)
      sevenSix11_moves_bound sevenSix11_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix11Moves (maskWeightedOrdinary sevenSix11Weights)
      sevenSix11_moves_bound sevenSix11_ord_mask_law J cl stable⟩

#print axioms sevenOnSixCase8_law
#print axioms sevenOnSixCase9_law
#print axioms sevenOnSixCase10_law
#print axioms sevenOnSixCase11_law
end UnionClosedBoundary
