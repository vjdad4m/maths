import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def sevenOnSixOrbitCode (k : ℕ) : ℕ := 32767 - rankFourOrbitCode k

def sevenSix0Weights (i : Fin 6) : ℕ := if i.val=0 then 7 else if i.val=1 then 6 else if i.val=2 then 5 else if i.val=3 then 5 else if i.val=4 then 5 else 4
private def sevenSix0Moves : Finset ℕ := {0,15,23,27,29,31,39,43,47,51,55,59,63}
private def sevenSix0Seeds : Finset (Finset (Fin 6)) :=
  ({29,51,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix0_moves_generated :
    generatedFamily sevenSix0Seeds=sevenSix0Moves.image (decodeSubset 6) := by decide
private theorem sevenSix0_moves_bound : ∀ t∈sevenSix0Moves,t<2^6 := by decide
private theorem sevenSix0_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix0_full_move : (63:ℕ)∈sevenSix0Moves := by decide
private theorem sevenSix0_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 0)=sevenSix0Seeds := by decide

private def sevenSix0OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix0Weights (decodeSubset 6 a)
private def sevenSix0OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix0OrdLeaf0No : Finset ℕ := ∅
private def sevenSix0OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,14),(.stable 0 23,14),(.stable 0 27,14),(.stable 0 29,12),(.stable 0 31,24),
  (.stable 0 39,12),(.stable 0 43,12),(.stable 0 47,22),(.stable 0 51,12),(.stable 0 55,22),
  (.stable 0 59,22),(.stable 32 29,20),(.join 1 10,4),(.join 1 12,2),(.join 1 16,2),
  (.join 1 18,4),(.join 1 20,2),(.join 1 34,2),(.join 2 8,6),(.join 2 12,6),
  (.join 2 56,2),(.join 3 4,4),(.join 4 16,4),(.join 4 32,4),(.join 5 40,8),
  (.join 6 44,2),(.join 6 48,8),(.join 8 18,4),(.join 8 20,4),(.join 8 52,4),
  (.join 9 16,2),(.join 9 36,2),(.join 10 16,2),(.join 10 20,10),(.join 12 34,4),
  (.join 14 48,6),(.join 17 36,10),(.join 18 40,2),(.join 24 33,10),(.join 24 44,2),
  (.join 26 36,6),(.join 28 34,6),(.join 38 40,2),(.join 40 50,2),(.join 42 56,2),
  (.present 0,148),(.upper 1,2),(.upper 2,6),(.upper 3,2),(.upper 4,10),
  (.upper 8,4),(.upper 9,4),(.upper 16,12),(.present 63,32)
}
private theorem sevenSix0OrdLeaf0Valid :
    ∀ e∈sevenSix0OrdLeaf0Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0OrdLeaf0Yes sevenSix0OrdLeaf0No e.1=true := by decide
private theorem sevenSix0OrdLeaf0Offset : maskCertificateOffset sevenSix0OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix0OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0OrdLeaf0Rows a=(1:ℤ)*sevenSix0OrdScore a := by decide
private def sevenSix0OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix0OrdLeaf1No : Finset ℕ := {0}
private def sevenSix0OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,14),(.stable 1 23,14),(.stable 1 27,14),(.stable 1 29,12),(.stable 1 31,24),
  (.stable 1 39,12),(.stable 1 43,12),(.stable 1 47,22),(.stable 1 51,12),(.stable 1 55,22),
  (.stable 1 59,22),(.stable 32 29,20),(.join 1 12,2),(.join 1 18,4),(.join 1 20,2),
  (.join 1 34,2),(.join 1 48,4),(.join 2 52,4),(.join 2 60,10),(.join 3 4,1),
  (.join 3 8,4),(.join 4 16,6),(.join 4 42,2),(.join 4 49,4),(.join 5 6,3),
  (.join 5 40,5),(.join 6 32,1),(.join 6 40,6),(.join 8 17,2),(.join 8 32,2),
  (.join 8 54,6),(.join 9 36,5),(.join 10 20,9),(.join 12 18,1),(.join 12 48,9),
  (.join 16 32,1),(.join 16 38,3),(.join 16 44,2),(.join 17 36,6),(.join 18 40,5),
  (.join 20 34,7),(.join 24 33,10),(.join 24 34,2),(.join 28 50,2),(.join 34 56,1),
  (.join 36 56,3),(.join 44 48,2),(.absent 0,32),(.present 1,176),(.upper 2,6),
  (.upper 3,1),(.upper 4,9),(.upper 8,8),(.upper 9,3),(.upper 10,1),
  (.upper 16,10),(.present 63,32)
}
private theorem sevenSix0OrdLeaf1Valid :
    ∀ e∈sevenSix0OrdLeaf1Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0OrdLeaf1Yes sevenSix0OrdLeaf1No e.1=true := by decide
private theorem sevenSix0OrdLeaf1Offset : maskCertificateOffset sevenSix0OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix0OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0OrdLeaf1Rows a=(1:ℤ)*sevenSix0OrdScore a := by decide
private def sevenSix0OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix0OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix0OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,14),(.stable 2 23,14),(.stable 2 27,14),(.stable 2 29,24),(.stable 2 39,12),
  (.stable 2 43,12),(.stable 2 47,22),(.stable 2 51,12),(.stable 2 55,22),(.stable 2 59,22),
  (.stable 4 29,12),(.stable 32 29,20),(.join 2 5,4),(.join 2 12,15),(.join 3 8,4),
  (.join 3 32,2),(.join 4 8,9),(.join 5 40,4),(.join 6 24,2),(.join 6 40,4),
  (.join 6 52,4),(.join 8 34,3),(.join 9 12,2),(.join 9 16,2),(.join 9 36,4),
  (.join 10 20,4),(.join 10 36,3),(.join 10 48,3),(.join 12 18,4),(.join 14 48,11),
  (.join 14 56,4),(.join 16 42,5),(.join 16 46,3),(.join 17 18,4),(.join 17 20,4),
  (.join 18 36,2),(.join 20 40,4),(.join 21 36,2),(.join 24 33,10),(.join 28 32,2),
  (.join 34 44,4),(.join 38 50,2),(.absent 0,32),(.absent 1,18),(.present 2,167),
  (.upper 4,1),(.upper 8,6),(.upper 16,12),(.upper 34,5),(.upper 36,3),
  (.upper 40,2),(.lower 45,2),(.lower 53,8),(.present 63,32)
}
private theorem sevenSix0OrdLeaf2Valid :
    ∀ e∈sevenSix0OrdLeaf2Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0OrdLeaf2Yes sevenSix0OrdLeaf2No e.1=true := by decide
private theorem sevenSix0OrdLeaf2Offset : maskCertificateOffset sevenSix0OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix0OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0OrdLeaf2Rows a=(1:ℤ)*sevenSix0OrdScore a := by decide
private def sevenSix0OrdLeaf3Yes : Finset ℕ := {4,63}
private def sevenSix0OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix0OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 4 15,14),(.stable 4 23,14),(.stable 4 27,24),(.stable 4 29,12),(.stable 4 39,12),
  (.stable 4 43,22),(.stable 4 51,22),(.stable 8 27,14),(.stable 8 43,8),(.stable 9 43,2),
  (.stable 16 43,22),(.stable 32 29,8),(.stable 32 43,2),(.stable 32 51,12),(.stable 36 29,12),
  (.join 3 4,4),(.join 3 32,2),(.join 4 9,2),(.join 4 17,2),(.join 4 34,6),
  (.join 4 42,2),(.join 4 50,2),(.join 4 56,4),(.join 5 40,8),(.join 6 24,2),
  (.join 6 40,2),(.join 6 48,4),(.join 6 52,2),(.join 9 36,2),(.join 9 48,2),
  (.join 10 20,2),(.join 10 48,8),(.join 12 18,6),(.join 12 34,4),(.join 12 52,2),
  (.join 17 24,2),(.join 17 40,4),(.join 18 44,4),(.join 20 33,10),(.join 24 38,8),
  (.join 28 34,2),(.absent 0,32),(.absent 1,18),(.absent 2,20),(.present 4,120),
  (.lower 11,4),(.lower 19,4),(.lower 57,4),(.lower 62,4),(.present 63,32)
}
private theorem sevenSix0OrdLeaf3Valid :
    ∀ e∈sevenSix0OrdLeaf3Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0OrdLeaf3Yes sevenSix0OrdLeaf3No e.1=true := by decide
private theorem sevenSix0OrdLeaf3Offset : maskCertificateOffset sevenSix0OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix0OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0OrdLeaf3Rows a=(1:ℤ)*sevenSix0OrdScore a := by decide
private def sevenSix0OrdLeaf4Yes : Finset ℕ := {63}
private def sevenSix0OrdLeaf4No : Finset ℕ := {0,1,2,4}
private def sevenSix0OrdLeaf4Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 39,2),(.stable 5 51,8),(.stable 6 15,2),(.stable 6 39,4),(.stable 8 23,18),
  (.stable 10 23,6),(.stable 12 15,12),(.stable 16 23,14),(.stable 16 27,8),(.stable 17 51,8),
  (.stable 18 51,10),(.stable 20 29,12),(.stable 24 27,6),(.stable 32 15,6),(.stable 32 23,12),
  (.stable 32 43,4),(.stable 33 29,4),(.stable 34 39,6),(.stable 34 43,6),(.stable 36 15,14),
  (.stable 38 15,2),(.stable 40 27,2),(.stable 40 29,12),(.stable 42 43,2),(.stable 44 29,4),
  (.stable 48 27,14),(.stable 50 23,2),(.stable 51 27,6),(.join 3 6,4),(.join 8 52,4),
  (.join 9 10,4),(.join 9 56,4),(.join 24 33,6),(.join 28 32,2),(.absent 0,32),
  (.absent 1,18),(.absent 2,20),(.absent 4,22),(.lower 13,2),(.lower 19,4),
  (.lower 21,2),(.lower 25,2),(.lower 30,10),(.lower 35,2),(.lower 45,10),
  (.lower 46,8),(.lower 53,10),(.lower 54,8),(.lower 58,8),(.lower 62,18),
  (.present 63,32)
}
private theorem sevenSix0OrdLeaf4Valid :
    ∀ e∈sevenSix0OrdLeaf4Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0OrdLeaf4Yes sevenSix0OrdLeaf4No e.1=true := by decide
private theorem sevenSix0OrdLeaf4Offset : maskCertificateOffset sevenSix0OrdLeaf4Rows<(1:ℤ) := by decide
private theorem sevenSix0OrdLeaf4Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0OrdLeaf4Rows a=(1:ℤ)*sevenSix0OrdScore a := by decide
private theorem sevenSix0_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix0Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix0OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix0_full_move
    rw [sevenSix0_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0OrdLeaf0Yes sevenSix0OrdLeaf0No
      sevenSix0OrdScore sevenSix0OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix0OrdLeaf0Valid (by decide) sevenSix0OrdLeaf0Offset sevenSix0OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix0OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix0OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0OrdLeaf1Yes sevenSix0OrdLeaf1No
        sevenSix0OrdScore sevenSix0OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix0OrdLeaf1Valid (by decide) sevenSix0OrdLeaf1Offset sevenSix0OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix0OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix0OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0OrdLeaf2Yes sevenSix0OrdLeaf2No
          sevenSix0OrdScore sevenSix0OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix0OrdLeaf2Valid (by decide) sevenSix0OrdLeaf2Offset sevenSix0OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix0OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix0OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        by_cases h_4 : 4∈S
        ·
          refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0OrdLeaf3Yes sevenSix0OrdLeaf3No
            sevenSix0OrdScore sevenSix0OrdLeaf3Rows 1 sub cl stable ?_ ?_
            sevenSix0OrdLeaf3Valid (by decide) sevenSix0OrdLeaf3Offset sevenSix0OrdLeaf3Coeff
          · intro a ha
            simp only [sevenSix0OrdLeaf3Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h_4
            · exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix0OrdLeaf3No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
        ·
          refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0OrdLeaf4Yes sevenSix0OrdLeaf4No
            sevenSix0OrdScore sevenSix0OrdLeaf4Rows 1 sub cl stable ?_ ?_
            sevenSix0OrdLeaf4Valid (by decide) sevenSix0OrdLeaf4Offset sevenSix0OrdLeaf4Coeff
          · intro a ha
            simp only [sevenSix0OrdLeaf4Yes,mem_singleton] at ha
            subst a; exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix0OrdLeaf4No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
            · exact h_4 aS

private def sevenSix0IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix0Weights (decodeSubset 6 a)
private def sevenSix0IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix0IntLeaf0No : Finset ℕ := ∅
private def sevenSix0IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,47),(.stable 0 23,47),(.stable 0 27,47),(.stable 0 29,38),(.stable 0 31,116),
  (.stable 0 39,38),(.stable 0 43,38),(.stable 0 47,105),(.stable 0 51,38),(.stable 0 55,105),
  (.stable 0 59,105),(.stable 32 29,43),(.stable 44 29,10),(.join 4 56,11),(.join 5 56,19),
  (.join 6 24,6),(.join 9 48,13),(.join 10 52,1),(.join 12 34,20),(.join 12 50,23),
  (.join 13 32,9),(.join 14 48,16),(.join 18 28,23),(.join 18 40,18),(.join 20 34,20),
  (.join 20 42,21),(.join 21 40,9),(.join 22 40,16),(.join 24 37,4),(.join 24 38,6),
  (.join 25 36,9),(.join 33 44,20),(.join 33 52,13),(.join 41 48,16),(.join 42 48,2),
  (.join 49 52,16),(.present 0,692),(.upper 1,43),(.upper 2,46),(.upper 3,31),
  (.upper 4,38),(.upper 5,17),(.upper 6,35),(.upper 7,2),(.upper 8,49),
  (.upper 9,23),(.upper 10,40),(.upper 11,2),(.upper 12,3),(.upper 16,49),
  (.upper 17,36),(.upper 19,2),(.upper 20,5),(.upper 24,30),(.upper 26,16),
  (.upper 33,8),(.upper 34,6),(.upper 35,9),(.upper 36,42),(.upper 37,12),
  (.upper 38,17),(.upper 40,8),(.upper 48,4),(.present 63,192)
}
private theorem sevenSix0IntLeaf0Valid :
    ∀ e∈sevenSix0IntLeaf0Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0IntLeaf0Yes sevenSix0IntLeaf0No e.1=true := by decide
private theorem sevenSix0IntLeaf0Offset : maskCertificateOffset sevenSix0IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix0IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0IntLeaf0Rows a=(1:ℤ)*sevenSix0IntScore a := by decide
private def sevenSix0IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix0IntLeaf1No : Finset ℕ := {0}
private def sevenSix0IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,47),(.stable 1 23,47),(.stable 1 27,47),(.stable 1 29,38),(.stable 1 31,116),
  (.stable 1 39,38),(.stable 1 43,38),(.stable 1 47,105),(.stable 1 51,38),(.stable 1 55,105),
  (.stable 1 59,105),(.stable 32 29,52),(.stable 44 29,10),(.join 4 26,8),(.join 5 48,29),
  (.join 6 24,21),(.join 6 42,20),(.join 8 50,20),(.join 10 52,30),(.join 12 56,11),
  (.join 13 48,6),(.join 14 48,16),(.join 18 36,17),(.join 18 44,20),(.join 20 42,3),
  (.join 22 40,11),(.join 24 49,16),(.join 28 33,23),(.join 33 56,13),(.join 36 41,16),
  (.join 36 50,3),(.join 37 40,13),(.join 37 56,3),(.join 38 56,3),(.absent 0,32),
  (.present 1,681),(.upper 2,46),(.upper 3,31),(.upper 4,41),(.upper 5,7),
  (.upper 7,2),(.upper 8,29),(.upper 9,36),(.upper 10,11),(.upper 11,2),
  (.upper 12,35),(.upper 13,3),(.upper 16,49),(.upper 17,36),(.upper 18,4),
  (.upper 19,2),(.upper 20,43),(.upper 21,9),(.upper 22,5),(.upper 24,9),
  (.upper 25,9),(.upper 26,8),(.upper 33,5),(.upper 34,46),(.upper 35,9),
  (.upper 36,15),(.upper 38,20),(.upper 40,27),(.present 63,192)
}
private theorem sevenSix0IntLeaf1Valid :
    ∀ e∈sevenSix0IntLeaf1Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0IntLeaf1Yes sevenSix0IntLeaf1No e.1=true := by decide
private theorem sevenSix0IntLeaf1Offset : maskCertificateOffset sevenSix0IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix0IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0IntLeaf1Rows a=(1:ℤ)*sevenSix0IntScore a := by decide
private def sevenSix0IntLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix0IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix0IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,47),(.stable 2 23,47),(.stable 2 27,47),(.stable 2 29,116),(.stable 2 39,38),
  (.stable 2 43,38),(.stable 2 47,105),(.stable 2 51,38),(.stable 2 55,105),(.stable 2 59,105),
  (.stable 24 29,38),(.stable 32 29,52),(.join 2 8,2),(.join 4 18,6),(.join 4 42,3),
  (.join 5 40,22),(.join 10 20,42),(.join 10 36,1),(.join 12 48,7),(.join 12 49,15),
  (.join 13 56,9),(.join 14 34,16),(.join 16 38,20),(.join 17 36,28),(.join 17 40,3),
  (.join 20 40,4),(.join 22 40,22),(.join 24 38,3),(.join 25 33,9),(.join 26 52,16),
  (.join 28 33,18),(.join 28 34,5),(.join 30 52,13),(.join 33 44,7),(.join 33 56,1),
  (.join 41 48,16),(.join 42 56,20),(.join 44 50,23),(.join 49 52,1),(.absent 0,32),
  (.absent 1,43),(.present 2,642),(.upper 3,31),(.upper 4,40),(.upper 5,14),
  (.upper 6,41),(.upper 7,2),(.upper 8,47),(.upper 9,36),(.upper 11,2),
  (.upper 12,24),(.upper 16,29),(.upper 17,5),(.upper 18,35),(.upper 19,2),
  (.upper 21,9),(.upper 24,5),(.upper 33,6),(.upper 34,25),(.upper 35,9),
  (.upper 36,22),(.upper 37,16),(.upper 48,28),(.lower 62,1),(.present 63,192)
}
private theorem sevenSix0IntLeaf2Valid :
    ∀ e∈sevenSix0IntLeaf2Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0IntLeaf2Yes sevenSix0IntLeaf2No e.1=true := by decide
private theorem sevenSix0IntLeaf2Offset : maskCertificateOffset sevenSix0IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix0IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0IntLeaf2Rows a=(1:ℤ)*sevenSix0IntScore a := by decide
private def sevenSix0IntLeaf3Yes : Finset ℕ := {63}
private def sevenSix0IntLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix0IntLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 55,31),(.stable 4 39,38),(.stable 4 43,11),(.stable 5 15,36),(.stable 6 23,31),
  (.stable 6 51,3),(.stable 7 23,2),(.stable 8 27,47),(.stable 9 23,36),(.stable 11 43,2),
  (.stable 12 29,32),(.stable 13 15,9),(.stable 14 15,2),(.stable 16 15,49),(.stable 17 15,7),
  (.stable 17 51,29),(.stable 18 43,41),(.stable 19 15,2),(.stable 20 15,22),(.stable 21 39,9),
  (.stable 22 23,14),(.stable 25 29,6),(.stable 26 43,16),(.stable 32 15,31),(.stable 32 29,8),
  (.stable 32 43,13),(.stable 34 15,12),(.stable 35 23,9),(.stable 36 15,51),(.stable 40 27,45),
  (.stable 41 29,16),(.stable 42 43,23),(.stable 44 29,30),(.stable 48 23,20),(.stable 48 29,13),
  (.stable 49 51,9),(.stable 50 23,23),(.stable 52 23,10),(.stable 56 27,3),(.stable 56 29,27),
  (.join 6 28,4),(.join 6 40,2),(.join 8 22,2),(.join 10 20,4),(.join 10 28,19),
  (.join 10 48,18),(.join 12 33,14),(.join 14 34,14),(.join 20 37,16),(.join 20 49,4),
  (.join 24 33,26),(.join 24 38,20),(.join 25 49,2),(.join 34 52,20),(.join 38 40,4),
  (.absent 0,32),(.absent 1,43),(.absent 2,46),(.upper 6,1),(.upper 25,1),
  (.upper 33,1),(.lower 38,1),(.lower 45,15),(.upper 49,1),(.lower 53,9),
  (.lower 57,1),(.lower 58,2),(.lower 60,11),(.lower 62,63),(.present 63,192)
}
private theorem sevenSix0IntLeaf3Valid :
    ∀ e∈sevenSix0IntLeaf3Rows,validMaskRow (range 64) sevenSix0Moves sevenSix0IntLeaf3Yes sevenSix0IntLeaf3No e.1=true := by decide
private theorem sevenSix0IntLeaf3Offset : maskCertificateOffset sevenSix0IntLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix0IntLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix0IntLeaf3Rows a=(1:ℤ)*sevenSix0IntScore a := by decide
private theorem sevenSix0_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix0Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix0IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix0_full_move
    rw [sevenSix0_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0IntLeaf0Yes sevenSix0IntLeaf0No
      sevenSix0IntScore sevenSix0IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix0IntLeaf0Valid (by decide) sevenSix0IntLeaf0Offset sevenSix0IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix0IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix0IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0IntLeaf1Yes sevenSix0IntLeaf1No
        sevenSix0IntScore sevenSix0IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix0IntLeaf1Valid (by decide) sevenSix0IntLeaf1Offset sevenSix0IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix0IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix0IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0IntLeaf2Yes sevenSix0IntLeaf2No
          sevenSix0IntScore sevenSix0IntLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix0IntLeaf2Valid (by decide) sevenSix0IntLeaf2Offset sevenSix0IntLeaf2Coeff
        · intro a ha
          simp only [sevenSix0IntLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix0IntLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix0Moves sevenSix0IntLeaf3Yes sevenSix0IntLeaf3No
          sevenSix0IntScore sevenSix0IntLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix0IntLeaf3Valid (by decide) sevenSix0IntLeaf3Offset sevenSix0IntLeaf3Coeff
        · intro a ha
          simp only [sevenSix0IntLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix0IntLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

theorem sevenOnSixCase0_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 0),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix0Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix0Weights A) := by
  rw [sevenSix0_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix0Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix0Seeds one A a
    rw [sevenSix0_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix0Moves (maskWeightedIntrinsic sevenSix0Weights)
      sevenSix0_moves_bound sevenSix0_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix0Moves (maskWeightedOrdinary sevenSix0Weights)
      sevenSix0_moves_bound sevenSix0_ord_mask_law J cl stable⟩

def sevenSix1Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix1Moves : Finset ℕ := {0,15,23,27,31,39,43,47,51,55,59,60,63}
private def sevenSix1Seeds : Finset (Finset (Fin 6)) :=
  ({60,51,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix1_moves_generated :
    generatedFamily sevenSix1Seeds=sevenSix1Moves.image (decodeSubset 6) := by decide
private theorem sevenSix1_moves_bound : ∀ t∈sevenSix1Moves,t<2^6 := by decide
private theorem sevenSix1_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix1_full_move : (63:ℕ)∈sevenSix1Moves := by decide
private theorem sevenSix1_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 1)=sevenSix1Seeds := by decide

private def sevenSix1OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix1Weights (decodeSubset 6 a)
private def sevenSix1OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix1OrdLeaf0No : Finset ℕ := ∅
private def sevenSix1OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 31,4),(.stable 0 39,2),
  (.stable 0 43,2),(.stable 0 47,4),(.stable 0 51,2),(.stable 0 55,4),(.stable 0 59,4),
  (.stable 0 60,2),(.stable 1 60,4),(.stable 2 60,2),(.stable 34 60,2),(.join 2 48,2),
  (.join 4 9,2),(.join 5 24,2),(.join 6 40,2),(.join 8 49,2),(.join 10 32,2),
  (.join 12 18,2),(.join 13 32,2),(.join 16 33,2),(.join 16 42,2),(.join 17 36,2),
  (.join 20 50,2),(.present 0,24),(.upper 3,2),(.upper 4,2),(.upper 8,2),
  (.present 63,6)
}
private theorem sevenSix1OrdLeaf0Valid :
    ∀ e∈sevenSix1OrdLeaf0Rows,validMaskRow (range 64) sevenSix1Moves sevenSix1OrdLeaf0Yes sevenSix1OrdLeaf0No e.1=true := by decide
private theorem sevenSix1OrdLeaf0Offset : maskCertificateOffset sevenSix1OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix1OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix1OrdLeaf0Rows a=(1:ℤ)*sevenSix1OrdScore a := by decide
private def sevenSix1OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix1OrdLeaf1No : Finset ℕ := {0}
private def sevenSix1OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 31,4),(.stable 1 39,2),
  (.stable 1 43,2),(.stable 1 47,4),(.stable 1 51,2),(.stable 1 55,4),(.stable 1 59,4),
  (.stable 1 60,4),(.stable 2 60,4),(.stable 48 60,2),(.join 4 16,2),(.join 5 40,2),
  (.join 6 32,2),(.join 8 50,2),(.join 9 20,2),(.join 10 20,2),(.join 12 34,2),
  (.join 16 38,2),(.join 17 36,2),(.join 18 32,2),(.join 24 33,2),(.absent 0,6),
  (.present 1,28),(.upper 3,2),(.upper 4,2),(.upper 8,2),(.present 63,6)
}
private theorem sevenSix1OrdLeaf1Valid :
    ∀ e∈sevenSix1OrdLeaf1Rows,validMaskRow (range 64) sevenSix1Moves sevenSix1OrdLeaf1Yes sevenSix1OrdLeaf1No e.1=true := by decide
private theorem sevenSix1OrdLeaf1Offset : maskCertificateOffset sevenSix1OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix1OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix1OrdLeaf1Rows a=(1:ℤ)*sevenSix1OrdScore a := by decide
private def sevenSix1OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix1OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix1OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 55,2),(.stable 4 39,2),(.stable 4 51,2),
  (.stable 5 27,1),(.stable 5 60,1),(.stable 6 60,2),(.stable 8 27,2),(.stable 8 43,1),
  (.stable 8 51,1),(.stable 9 60,2),(.stable 10 43,1),(.stable 12 23,1),(.stable 16 43,3),
  (.stable 16 51,1),(.stable 18 60,2),(.stable 24 15,2),(.stable 32 15,4),(.stable 33 60,1),
  (.stable 36 60,2),(.stable 48 51,1),(.join 10 48,1),(.join 12 33,1),(.join 17 40,2),
  (.join 20 34,2),(.absent 0,6),(.absent 1,4),(.lower 29,2),(.lower 30,2),
  (.lower 45,1),(.lower 46,2),(.lower 53,2),(.lower 58,1),(.present 63,6)
}
private theorem sevenSix1OrdLeaf2Valid :
    ∀ e∈sevenSix1OrdLeaf2Rows,validMaskRow (range 64) sevenSix1Moves sevenSix1OrdLeaf2Yes sevenSix1OrdLeaf2No e.1=true := by decide
private theorem sevenSix1OrdLeaf2Offset : maskCertificateOffset sevenSix1OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix1OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix1OrdLeaf2Rows a=(1:ℤ)*sevenSix1OrdScore a := by decide
private theorem sevenSix1_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix1Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix1OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix1_full_move
    rw [sevenSix1_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix1Moves sevenSix1OrdLeaf0Yes sevenSix1OrdLeaf0No
      sevenSix1OrdScore sevenSix1OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix1OrdLeaf0Valid (by decide) sevenSix1OrdLeaf0Offset sevenSix1OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix1OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix1OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix1Moves sevenSix1OrdLeaf1Yes sevenSix1OrdLeaf1No
        sevenSix1OrdScore sevenSix1OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix1OrdLeaf1Valid (by decide) sevenSix1OrdLeaf1Offset sevenSix1OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix1OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix1OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix1Moves sevenSix1OrdLeaf2Yes sevenSix1OrdLeaf2No
        sevenSix1OrdScore sevenSix1OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix1OrdLeaf2Valid (by decide) sevenSix1OrdLeaf2Offset sevenSix1OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix1OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix1OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix1IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix1Weights (decodeSubset 6 a)
private def sevenSix1IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix1IntLeaf0No : Finset ℕ := ∅
private def sevenSix1IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 31,19),(.stable 0 39,6),
  (.stable 0 43,6),(.stable 0 47,19),(.stable 0 51,6),(.stable 0 55,19),(.stable 0 59,19),
  (.stable 0 60,6),(.stable 1 60,9),(.stable 2 60,5),(.stable 5 60,2),(.stable 14 60,3),
  (.join 4 25,3),(.join 4 42,1),(.join 5 24,3),(.join 5 40,1),(.join 6 40,5),
  (.join 6 48,3),(.join 8 34,1),(.join 9 48,2),(.join 10 52,8),(.join 12 18,6),
  (.join 12 33,2),(.join 13 37,3),(.join 16 38,3),(.join 16 42,3),(.join 17 36,8),
  (.join 20 32,5),(.join 21 56,3),(.join 24 33,4),(.join 26 48,3),(.join 28 41,3),
  (.join 40 53,2),(.join 44 50,3),(.present 0,112),(.upper 2,4),(.upper 3,8),
  (.upper 4,5),(.upper 5,2),(.upper 7,3),(.upper 8,8),(.upper 9,6),
  (.upper 11,3),(.upper 16,3),(.upper 18,2),(.upper 19,3),(.upper 20,3),
  (.upper 22,3),(.upper 24,1),(.upper 32,4),(.upper 33,2),(.upper 34,7),
  (.upper 35,3),(.upper 49,3),(.present 63,36)
}
private theorem sevenSix1IntLeaf0Valid :
    ∀ e∈sevenSix1IntLeaf0Rows,validMaskRow (range 64) sevenSix1Moves sevenSix1IntLeaf0Yes sevenSix1IntLeaf0No e.1=true := by decide
private theorem sevenSix1IntLeaf0Offset : maskCertificateOffset sevenSix1IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix1IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix1IntLeaf0Rows a=(1:ℤ)*sevenSix1IntScore a := by decide
private def sevenSix1IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix1IntLeaf1No : Finset ℕ := {0}
private def sevenSix1IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 31,19),(.stable 1 39,6),
  (.stable 1 43,6),(.stable 1 47,19),(.stable 1 51,6),(.stable 1 55,19),(.stable 1 59,19),
  (.stable 1 60,19),(.stable 2 60,6),(.stable 4 60,6),(.stable 6 60,5),(.stable 42 60,3),
  (.join 2 28,3),(.join 5 40,6),(.join 6 48,3),(.join 8 18,2),(.join 8 38,3),
  (.join 9 20,5),(.join 10 48,3),(.join 10 56,3),(.join 13 16,1),(.join 14 18,3),
  (.join 16 41,3),(.join 17 36,3),(.join 20 49,3),(.join 25 32,3),(.join 26 36,5),
  (.join 34 44,3),(.join 50 52,3),(.absent 0,6),(.present 1,122),(.upper 3,8),
  (.upper 4,3),(.upper 5,2),(.upper 7,3),(.upper 8,4),(.upper 9,3),
  (.upper 10,2),(.upper 11,3),(.upper 12,8),(.upper 13,2),(.upper 16,5),
  (.upper 17,5),(.upper 18,3),(.upper 19,3),(.upper 21,3),(.upper 22,3),
  (.upper 24,8),(.upper 32,6),(.upper 33,8),(.upper 34,5),(.upper 35,3),
  (.upper 37,3),(.upper 40,2),(.upper 48,2),(.present 63,36)
}
private theorem sevenSix1IntLeaf1Valid :
    ∀ e∈sevenSix1IntLeaf1Rows,validMaskRow (range 64) sevenSix1Moves sevenSix1IntLeaf1Yes sevenSix1IntLeaf1No e.1=true := by decide
private theorem sevenSix1IntLeaf1Offset : maskCertificateOffset sevenSix1IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix1IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix1IntLeaf1Rows a=(1:ℤ)*sevenSix1IntScore a := by decide
private def sevenSix1IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix1IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix1IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 27,3),(.stable 2 31,6),(.stable 3 55,8),(.stable 4 23,2),(.stable 4 27,2),
  (.stable 4 39,5),(.stable 5 43,6),(.stable 5 60,2),(.stable 6 43,4),(.stable 6 60,4),
  (.stable 7 51,3),(.stable 8 51,3),(.stable 9 60,8),(.stable 11 15,2),(.stable 11 51,1),
  (.stable 12 15,4),(.stable 14 60,2),(.stable 16 39,3),(.stable 16 43,1),(.stable 17 60,7),
  (.stable 18 43,4),(.stable 19 43,3),(.stable 20 23,4),(.stable 20 60,1),(.stable 24 15,8),
  (.stable 25 27,3),(.stable 26 60,3),(.stable 28 15,3),(.stable 32 15,9),(.stable 33 43,6),
  (.stable 34 39,1),(.stable 34 60,7),(.stable 35 51,3),(.stable 36 23,5),(.stable 40 27,4),
  (.stable 42 60,3),(.stable 48 51,3),(.stable 48 60,5),(.stable 49 60,2),(.stable 56 27,2),
  (.join 8 21,3),(.join 8 37,3),(.join 10 20,3),(.join 10 22,3),(.join 10 36,2),
  (.join 12 17,1),(.join 12 38,3),(.join 13 16,2),(.join 13 36,1),(.join 14 44,1),
  (.join 16 41,3),(.join 18 40,4),(.join 33 44,2),(.join 49 56,1),(.join 50 52,3),
  (.absent 0,6),(.absent 1,9),(.lower 53,6),(.lower 54,3),(.lower 57,2),
  (.lower 58,2),(.lower 59,1),(.present 63,36)
}
private theorem sevenSix1IntLeaf2Valid :
    ∀ e∈sevenSix1IntLeaf2Rows,validMaskRow (range 64) sevenSix1Moves sevenSix1IntLeaf2Yes sevenSix1IntLeaf2No e.1=true := by decide
private theorem sevenSix1IntLeaf2Offset : maskCertificateOffset sevenSix1IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix1IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix1IntLeaf2Rows a=(1:ℤ)*sevenSix1IntScore a := by decide
private theorem sevenSix1_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix1Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix1IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix1_full_move
    rw [sevenSix1_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix1Moves sevenSix1IntLeaf0Yes sevenSix1IntLeaf0No
      sevenSix1IntScore sevenSix1IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix1IntLeaf0Valid (by decide) sevenSix1IntLeaf0Offset sevenSix1IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix1IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix1IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix1Moves sevenSix1IntLeaf1Yes sevenSix1IntLeaf1No
        sevenSix1IntScore sevenSix1IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix1IntLeaf1Valid (by decide) sevenSix1IntLeaf1Offset sevenSix1IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix1IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix1IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix1Moves sevenSix1IntLeaf2Yes sevenSix1IntLeaf2No
        sevenSix1IntScore sevenSix1IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix1IntLeaf2Valid (by decide) sevenSix1IntLeaf2Offset sevenSix1IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix1IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix1IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase1_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 1),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix1Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix1Weights A) := by
  rw [sevenSix1_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix1Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix1Seeds one A a
    rw [sevenSix1_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix1Moves (maskWeightedIntrinsic sevenSix1Weights)
      sevenSix1_moves_bound sevenSix1_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix1Moves (maskWeightedOrdinary sevenSix1Weights)
      sevenSix1_moves_bound sevenSix1_ord_mask_law J cl stable⟩

def sevenSix2Weights (i : Fin 6) : ℕ := if i.val=0 then 6 else if i.val=1 then 5 else if i.val=2 then 5 else if i.val=3 then 5 else if i.val=4 then 4 else 4
private def sevenSix2Moves : Finset ℕ := {0,15,23,27,29,31,39,43,45,47,55,59,61,63}
private def sevenSix2Seeds : Finset (Finset (Fin 6)) :=
  ({45,29,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix2_moves_generated :
    generatedFamily sevenSix2Seeds=sevenSix2Moves.image (decodeSubset 6) := by decide
private theorem sevenSix2_moves_bound : ∀ t∈sevenSix2Moves,t<2^6 := by decide
private theorem sevenSix2_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix2_full_move : (63:ℕ)∈sevenSix2Moves := by decide
private theorem sevenSix2_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 2)=sevenSix2Seeds := by decide

private def sevenSix2OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix2Weights (decodeSubset 6 a)
private def sevenSix2OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix2OrdLeaf0No : Finset ℕ := ∅
private def sevenSix2OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,13),(.stable 0 23,11),(.stable 0 27,11),(.stable 0 29,11),(.stable 0 31,21),
  (.stable 0 39,11),(.stable 0 43,11),(.stable 0 45,11),(.stable 0 47,21),(.stable 0 55,19),
  (.stable 0 59,19),(.stable 0 61,19),(.join 1 10,3),(.join 1 16,1),(.join 1 34,1),
  (.join 1 50,3),(.join 2 4,4),(.join 2 8,7),(.join 2 12,1),(.join 2 28,1),
  (.join 3 4,3),(.join 3 16,1),(.join 3 48,3),(.join 4 32,1),(.join 4 33,1),
  (.join 4 58,4),(.join 5 8,2),(.join 5 9,1),(.join 5 16,1),(.join 5 48,3),
  (.join 6 16,4),(.join 6 40,9),(.join 8 17,1),(.join 8 22,5),(.join 8 32,3),
  (.join 8 49,1),(.join 9 48,1),(.join 10 20,7),(.join 10 48,6),(.join 12 18,8),
  (.join 16 38,1),(.join 16 42,1),(.join 17 34,3),(.join 17 36,6),(.join 18 36,3),
  (.join 20 40,4),(.join 24 33,7),(.join 24 34,4),(.join 26 44,1),(.join 30 32,12),
  (.join 33 40,1),(.join 34 52,3),(.join 36 56,3),(.present 0,149),(.upper 1,9),
  (.upper 2,6),(.upper 4,6),(.upper 9,5),(.upper 16,12),(.upper 32,5),
  (.present 63,29)
}
private theorem sevenSix2OrdLeaf0Valid :
    ∀ e∈sevenSix2OrdLeaf0Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2OrdLeaf0Yes sevenSix2OrdLeaf0No e.1=true := by decide
private theorem sevenSix2OrdLeaf0Offset : maskCertificateOffset sevenSix2OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix2OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2OrdLeaf0Rows a=(1:ℤ)*sevenSix2OrdScore a := by decide
private def sevenSix2OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix2OrdLeaf1No : Finset ℕ := {0}
private def sevenSix2OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,13),(.stable 1 23,11),(.stable 1 27,11),(.stable 1 29,11),(.stable 1 31,21),
  (.stable 1 39,11),(.stable 1 43,11),(.stable 1 45,11),(.stable 1 47,21),(.stable 1 55,19),
  (.stable 1 59,19),(.stable 1 61,19),(.join 1 12,3),(.join 1 20,1),(.join 1 40,1),
  (.join 1 56,3),(.join 2 8,12),(.join 2 9,1),(.join 2 28,1),(.join 2 32,2),
  (.join 3 4,3),(.join 3 48,4),(.join 4 10,2),(.join 4 33,1),(.join 4 34,4),
  (.join 4 50,3),(.join 5 48,7),(.join 6 24,8),(.join 6 40,2),(.join 8 16,6),
  (.join 9 10,2),(.join 9 16,1),(.join 10 20,3),(.join 10 36,10),(.join 10 48,2),
  (.join 10 52,2),(.join 12 18,6),(.join 14 32,2),(.join 16 38,4),(.join 16 42,1),
  (.join 17 18,1),(.join 17 34,5),(.join 17 36,1),(.join 18 46,4),(.join 20 40,7),
  (.join 22 40,1),(.join 24 33,6),(.join 24 34,4),(.join 26 44,1),(.join 30 32,8),
  (.join 33 34,1),(.join 49 52,1),(.absent 0,29),(.present 1,169),(.upper 2,3),
  (.upper 4,6),(.lower 6,1),(.upper 8,1),(.upper 9,3),(.lower 14,1),
  (.upper 16,9),(.upper 17,2),(.lower 24,1),(.upper 30,1),(.upper 32,9),
  (.upper 33,1),(.lower 34,1),(.upper 38,1),(.upper 46,1),(.lower 62,1),
  (.present 63,29)
}
private theorem sevenSix2OrdLeaf1Valid :
    ∀ e∈sevenSix2OrdLeaf1Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2OrdLeaf1Yes sevenSix2OrdLeaf1No e.1=true := by decide
private theorem sevenSix2OrdLeaf1Offset : maskCertificateOffset sevenSix2OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix2OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2OrdLeaf1Rows a=(1:ℤ)*sevenSix2OrdScore a := by decide
private def sevenSix2OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix2OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix2OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,13),(.stable 2 23,11),(.stable 2 27,11),(.stable 2 29,21),(.stable 2 39,11),
  (.stable 2 43,11),(.stable 2 45,21),(.stable 2 55,19),(.stable 2 59,19),(.stable 4 61,6),
  (.stable 8 61,6),(.stable 16 29,11),(.stable 16 45,2),(.stable 24 45,1),(.stable 32 29,3),
  (.stable 32 45,11),(.join 2 8,1),(.join 2 12,1),(.join 2 16,5),(.join 2 17,1),
  (.join 2 24,4),(.join 2 33,1),(.join 3 4,3),(.join 3 8,3),(.join 3 48,1),
  (.join 4 9,3),(.join 4 17,1),(.join 4 24,2),(.join 4 33,1),(.join 4 56,3),
  (.join 5 48,7),(.join 6 40,9),(.join 8 17,1),(.join 8 22,1),(.join 8 49,1),
  (.join 8 50,3),(.join 8 52,2),(.join 9 32,1),(.join 9 48,3),(.join 10 20,8),
  (.join 10 48,2),(.join 12 16,2),(.join 12 32,6),(.join 16 42,1),(.join 17 34,6),
  (.join 18 33,2),(.join 18 36,6),(.join 18 44,7),(.join 20 33,2),(.join 20 40,2),
  (.join 24 33,4),(.join 24 38,1),(.join 26 36,4),(.join 28 34,4),(.absent 0,29),
  (.absent 1,17),(.present 2,131),(.upper 8,1),(.upper 18,1),(.lower 20,1),
  (.lower 24,1),(.upper 26,1),(.upper 28,1),(.lower 33,1),(.upper 34,1),
  (.upper 36,1),(.upper 52,1),(.lower 54,1),(.lower 57,1),(.lower 58,1),
  (.lower 61,1),(.lower 62,1),(.present 63,29)
}
private theorem sevenSix2OrdLeaf2Valid :
    ∀ e∈sevenSix2OrdLeaf2Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2OrdLeaf2Yes sevenSix2OrdLeaf2No e.1=true := by decide
private theorem sevenSix2OrdLeaf2Offset : maskCertificateOffset sevenSix2OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix2OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2OrdLeaf2Rows a=(1:ℤ)*sevenSix2OrdScore a := by decide
private def sevenSix2OrdLeaf3Yes : Finset ℕ := {4,63}
private def sevenSix2OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix2OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 4 15,13),(.stable 4 23,11),(.stable 4 27,21),(.stable 4 29,11),(.stable 4 39,11),
  (.stable 4 43,21),(.stable 4 45,11),(.stable 4 55,19),(.stable 4 61,19),(.stable 8 59,8),
  (.stable 16 27,11),(.stable 24 43,11),(.stable 32 43,11),(.join 3 4,2),(.join 3 16,5),
  (.join 4 16,2),(.join 4 32,1),(.join 4 33,1),(.join 5 6,1),(.join 5 8,3),
  (.join 5 20,1),(.join 5 48,2),(.join 6 8,1),(.join 6 48,7),(.join 8 32,3),
  (.join 8 54,4),(.join 9 16,1),(.join 9 32,1),(.join 9 48,4),(.join 9 49,1),
  (.join 10 20,5),(.join 10 36,4),(.join 12 18,4),(.join 12 34,5),(.join 16 42,1),
  (.join 16 44,1),(.join 17 34,5),(.join 17 40,4),(.join 18 40,7),(.join 19 32,4),
  (.join 20 33,7),(.join 22 32,1),(.join 26 36,1),(.join 28 38,1),(.join 33 34,1),
  (.join 36 50,3),(.join 36 56,3),(.join 36 58,1),(.join 40 52,3),(.absent 0,29),
  (.absent 1,17),(.absent 2,19),(.present 4,124),(.lower 11,3),(.lower 62,10),
  (.present 63,29)
}
private theorem sevenSix2OrdLeaf3Valid :
    ∀ e∈sevenSix2OrdLeaf3Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2OrdLeaf3Yes sevenSix2OrdLeaf3No e.1=true := by decide
private theorem sevenSix2OrdLeaf3Offset : maskCertificateOffset sevenSix2OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix2OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2OrdLeaf3Rows a=(1:ℤ)*sevenSix2OrdScore a := by decide
private def sevenSix2OrdLeaf4Yes : Finset ℕ := {63}
private def sevenSix2OrdLeaf4No : Finset ℕ := {0,1,2,4}
private def sevenSix2OrdLeaf4Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 15,7),(.stable 5 15,6),(.stable 5 29,1),(.stable 6 39,9),(.stable 8 27,6),
  (.stable 8 29,10),(.stable 8 39,3),(.stable 9 43,3),(.stable 9 45,2),(.stable 10 43,7),
  (.stable 12 45,9),(.stable 16 15,21),(.stable 17 23,1),(.stable 17 27,5),(.stable 20 23,10),
  (.stable 24 45,9),(.stable 26 43,1),(.stable 32 15,18),(.stable 32 23,2),(.stable 33 27,4),
  (.stable 33 29,3),(.stable 33 39,2),(.stable 34 23,4),(.stable 34 27,7),(.stable 36 29,4),
  (.stable 40 27,5),(.stable 42 43,1),(.stable 44 29,1),(.stable 48 23,12),(.stable 49 23,1),
  (.stable 52 29,2),(.stable 56 27,2),(.join 9 10,1),(.join 9 32,1),(.join 10 48,1),
  (.join 17 18,1),(.join 17 20,1),(.join 17 24,1),(.join 18 36,4),(.join 18 40,6),
  (.join 22 28,1),(.join 24 52,1),(.join 36 50,3),(.join 38 56,1),(.absent 0,29),
  (.absent 1,17),(.absent 2,19),(.absent 4,19),(.lower 7,3),(.lower 11,2),
  (.lower 13,3),(.lower 14,1),(.lower 30,8),(.lower 35,1),(.lower 37,1),
  (.lower 46,9),(.lower 51,9),(.lower 53,9),(.lower 57,9),(.lower 60,6),
  (.lower 62,16),(.present 63,29)
}
private theorem sevenSix2OrdLeaf4Valid :
    ∀ e∈sevenSix2OrdLeaf4Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2OrdLeaf4Yes sevenSix2OrdLeaf4No e.1=true := by decide
private theorem sevenSix2OrdLeaf4Offset : maskCertificateOffset sevenSix2OrdLeaf4Rows<(1:ℤ) := by decide
private theorem sevenSix2OrdLeaf4Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2OrdLeaf4Rows a=(1:ℤ)*sevenSix2OrdScore a := by decide
private theorem sevenSix2_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix2Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix2OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix2_full_move
    rw [sevenSix2_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2OrdLeaf0Yes sevenSix2OrdLeaf0No
      sevenSix2OrdScore sevenSix2OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix2OrdLeaf0Valid (by decide) sevenSix2OrdLeaf0Offset sevenSix2OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix2OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix2OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2OrdLeaf1Yes sevenSix2OrdLeaf1No
        sevenSix2OrdScore sevenSix2OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix2OrdLeaf1Valid (by decide) sevenSix2OrdLeaf1Offset sevenSix2OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix2OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix2OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2OrdLeaf2Yes sevenSix2OrdLeaf2No
          sevenSix2OrdScore sevenSix2OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix2OrdLeaf2Valid (by decide) sevenSix2OrdLeaf2Offset sevenSix2OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix2OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix2OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        by_cases h_4 : 4∈S
        ·
          refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2OrdLeaf3Yes sevenSix2OrdLeaf3No
            sevenSix2OrdScore sevenSix2OrdLeaf3Rows 1 sub cl stable ?_ ?_
            sevenSix2OrdLeaf3Valid (by decide) sevenSix2OrdLeaf3Offset sevenSix2OrdLeaf3Coeff
          · intro a ha
            simp only [sevenSix2OrdLeaf3Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h_4
            · exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix2OrdLeaf3No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
        ·
          refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2OrdLeaf4Yes sevenSix2OrdLeaf4No
            sevenSix2OrdScore sevenSix2OrdLeaf4Rows 1 sub cl stable ?_ ?_
            sevenSix2OrdLeaf4Valid (by decide) sevenSix2OrdLeaf4Offset sevenSix2OrdLeaf4Coeff
          · intro a ha
            simp only [sevenSix2OrdLeaf4Yes,mem_singleton] at ha
            subst a; exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix2OrdLeaf4No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
            · exact h_4 aS

private def sevenSix2IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix2Weights (decodeSubset 6 a)
private def sevenSix2IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix2IntLeaf0No : Finset ℕ := ∅
private def sevenSix2IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,44),(.stable 0 23,35),(.stable 0 27,35),(.stable 0 29,35),(.stable 0 31,101),
  (.stable 0 39,35),(.stable 0 43,35),(.stable 0 45,35),(.stable 0 47,101),(.stable 0 55,90),
  (.stable 0 59,90),(.stable 0 61,90),(.join 3 48,1),(.join 4 56,10),(.join 6 24,26),
  (.join 6 56,11),(.join 9 48,15),(.join 10 36,26),(.join 14 48,11),(.join 16 41,11),
  (.join 16 42,13),(.join 18 44,18),(.join 20 37,8),(.join 20 42,1),(.join 22 40,18),
  (.join 24 38,1),(.join 26 36,16),(.join 28 34,3),(.join 33 50,25),(.join 38 48,17),
  (.join 40 52,7),(.join 42 56,4),(.join 49 52,18),(.present 0,697),(.upper 1,40),
  (.upper 2,43),(.upper 3,31),(.upper 4,33),(.upper 5,32),(.upper 7,4),
  (.upper 8,43),(.upper 9,17),(.upper 10,11),(.upper 11,4),(.upper 12,37),
  (.upper 13,4),(.upper 16,22),(.upper 17,37),(.upper 18,24),(.upper 19,11),
  (.upper 20,33),(.upper 21,11),(.upper 24,15),(.upper 25,11),(.upper 26,2),
  (.upper 28,15),(.upper 32,46),(.upper 33,12),(.upper 34,39),(.upper 35,11),
  (.upper 37,3),(.upper 40,17),(.upper 48,3),(.present 63,174)
}
private theorem sevenSix2IntLeaf0Valid :
    ∀ e∈sevenSix2IntLeaf0Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2IntLeaf0Yes sevenSix2IntLeaf0No e.1=true := by decide
private theorem sevenSix2IntLeaf0Offset : maskCertificateOffset sevenSix2IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix2IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2IntLeaf0Rows a=(1:ℤ)*sevenSix2IntScore a := by decide
private def sevenSix2IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix2IntLeaf1No : Finset ℕ := {0}
private def sevenSix2IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,44),(.stable 1 23,35),(.stable 1 27,35),(.stable 1 29,35),(.stable 1 31,101),
  (.stable 1 39,35),(.stable 1 43,35),(.stable 1 45,35),(.stable 1 47,101),(.stable 1 55,90),
  (.stable 1 59,90),(.stable 1 61,90),(.join 2 49,10),(.join 3 48,8),(.join 6 24,15),
  (.join 9 48,3),(.join 10 36,20),(.join 10 56,13),(.join 14 24,11),(.join 16 46,12),
  (.join 20 37,1),(.join 20 40,17),(.join 20 42,14),(.join 22 40,1),(.join 22 50,17),
  (.join 24 38,16),(.join 26 36,18),(.join 28 34,18),(.join 33 52,25),(.join 33 56,12),
  (.join 34 44,18),(.join 41 48,11),(.join 42 48,4),(.join 49 50,8),(.absent 0,29),
  (.present 1,686),(.upper 2,33),(.upper 3,24),(.upper 4,43),(.upper 5,32),
  (.upper 6,22),(.upper 7,4),(.upper 8,43),(.upper 9,29),(.upper 10,4),
  (.upper 11,4),(.upper 12,37),(.upper 13,4),(.upper 16,34),(.upper 17,37),
  (.upper 18,42),(.upper 19,11),(.upper 20,10),(.upper 21,11),(.upper 25,11),
  (.upper 32,46),(.upper 34,6),(.upper 35,11),(.upper 36,4),(.upper 37,10),
  (.upper 38,2),(.upper 40,24),(.upper 48,21),(.present 63,174)
}
private theorem sevenSix2IntLeaf1Valid :
    ∀ e∈sevenSix2IntLeaf1Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2IntLeaf1Yes sevenSix2IntLeaf1No e.1=true := by decide
private theorem sevenSix2IntLeaf1Offset : maskCertificateOffset sevenSix2IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix2IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2IntLeaf1Rows a=(1:ℤ)*sevenSix2IntScore a := by decide
private def sevenSix2IntLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix2IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix2IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,44),(.stable 2 23,35),(.stable 2 27,35),(.stable 2 29,101),(.stable 2 39,35),
  (.stable 2 43,35),(.stable 2 45,101),(.stable 2 55,90),(.stable 2 59,90),(.stable 4 29,20),
  (.stable 4 45,5),(.stable 4 61,7),(.stable 5 61,6),(.stable 8 61,25),(.stable 9 61,30),
  (.stable 16 45,12),(.join 2 28,8),(.join 2 44,18),(.join 4 41,11),(.join 5 48,26),
  (.join 6 40,22),(.join 8 21,11),(.join 8 52,7),(.join 9 48,2),(.join 10 32,24),
  (.join 10 48,14),(.join 12 26,18),(.join 12 33,19),(.join 13 16,4),(.join 14 48,5),
  (.join 16 38,17),(.join 16 46,14),(.join 17 40,2),(.join 18 33,1),(.join 20 42,24),
  (.join 22 40,18),(.join 24 33,8),(.join 24 34,4),(.join 25 56,11),(.join 28 32,10),
  (.join 33 50,7),(.join 33 56,2),(.join 37 56,11),(.join 38 56,1),(.join 42 52,18),
  (.join 49 50,18),(.absent 0,29),(.absent 1,40),(.present 2,549),(.upper 3,32),
  (.upper 6,15),(.upper 7,4),(.lower 10,1),(.upper 11,4),(.upper 14,6),
  (.lower 16,1),(.upper 17,35),(.upper 18,41),(.upper 19,11),(.upper 20,18),
  (.upper 24,30),(.upper 32,12),(.upper 34,38),(.upper 35,11),(.upper 36,42),
  (.lower 57,1),(.upper 58,1),(.upper 61,1),(.upper 62,1),(.present 63,174)
}
private theorem sevenSix2IntLeaf2Valid :
    ∀ e∈sevenSix2IntLeaf2Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2IntLeaf2Yes sevenSix2IntLeaf2No e.1=true := by decide
private theorem sevenSix2IntLeaf2Offset : maskCertificateOffset sevenSix2IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix2IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2IntLeaf2Rows a=(1:ℤ)*sevenSix2IntScore a := by decide
private def sevenSix2IntLeaf3Yes : Finset ℕ := {63}
private def sevenSix2IntLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix2IntLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 55,32),(.stable 4 15,28),(.stable 5 15,16),(.stable 5 23,16),(.stable 6 23,19),
  (.stable 6 27,18),(.stable 7 39,4),(.stable 8 29,35),(.stable 8 39,8),(.stable 9 27,24),
  (.stable 9 43,8),(.stable 10 43,14),(.stable 11 23,4),(.stable 12 23,20),(.stable 12 45,17),
  (.stable 13 39,4),(.stable 16 15,24),(.stable 17 15,34),(.stable 18 39,18),(.stable 18 43,24),
  (.stable 19 27,11),(.stable 20 39,28),(.stable 20 45,14),(.stable 21 45,11),(.stable 22 15,1),
  (.stable 24 43,27),(.stable 25 43,11),(.stable 26 43,3),(.stable 28 45,18),(.stable 32 15,34),
  (.stable 32 43,12),(.stable 33 15,2),(.stable 34 15,11),(.stable 34 39,12),(.stable 36 39,1),
  (.stable 37 29,11),(.stable 38 39,18),(.stable 40 15,42),(.stable 42 27,17),(.stable 42 43,1),
  (.stable 44 45,18),(.stable 48 29,36),(.stable 50 23,12),(.stable 56 27,8),(.join 4 26,15),
  (.join 10 36,23),(.join 14 16,11),(.join 16 41,11),(.join 17 34,2),(.join 17 36,1),
  (.join 22 36,17),(.join 24 49,15),(.join 33 50,10),(.join 33 52,25),(.join 34 56,17),
  (.join 35 48,11),(.join 49 50,3),(.absent 0,29),(.absent 1,40),(.absent 2,43),
  (.lower 46,3),(.lower 60,17),(.lower 62,79),(.present 63,174)
}
private theorem sevenSix2IntLeaf3Valid :
    ∀ e∈sevenSix2IntLeaf3Rows,validMaskRow (range 64) sevenSix2Moves sevenSix2IntLeaf3Yes sevenSix2IntLeaf3No e.1=true := by decide
private theorem sevenSix2IntLeaf3Offset : maskCertificateOffset sevenSix2IntLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix2IntLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix2IntLeaf3Rows a=(1:ℤ)*sevenSix2IntScore a := by decide
private theorem sevenSix2_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix2Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix2IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix2_full_move
    rw [sevenSix2_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2IntLeaf0Yes sevenSix2IntLeaf0No
      sevenSix2IntScore sevenSix2IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix2IntLeaf0Valid (by decide) sevenSix2IntLeaf0Offset sevenSix2IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix2IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix2IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2IntLeaf1Yes sevenSix2IntLeaf1No
        sevenSix2IntScore sevenSix2IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix2IntLeaf1Valid (by decide) sevenSix2IntLeaf1Offset sevenSix2IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix2IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix2IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2IntLeaf2Yes sevenSix2IntLeaf2No
          sevenSix2IntScore sevenSix2IntLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix2IntLeaf2Valid (by decide) sevenSix2IntLeaf2Offset sevenSix2IntLeaf2Coeff
        · intro a ha
          simp only [sevenSix2IntLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix2IntLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix2Moves sevenSix2IntLeaf3Yes sevenSix2IntLeaf3No
          sevenSix2IntScore sevenSix2IntLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix2IntLeaf3Valid (by decide) sevenSix2IntLeaf3Offset sevenSix2IntLeaf3Coeff
        · intro a ha
          simp only [sevenSix2IntLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix2IntLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

theorem sevenOnSixCase2_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 2),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix2Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix2Weights A) := by
  rw [sevenSix2_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix2Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix2Seeds one A a
    rw [sevenSix2_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix2Moves (maskWeightedIntrinsic sevenSix2Weights)
      sevenSix2_moves_bound sevenSix2_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix2Moves (maskWeightedOrdinary sevenSix2Weights)
      sevenSix2_moves_bound sevenSix2_ord_mask_law J cl stable⟩

def sevenSix3Weights (i : Fin 6) : ℕ := if i.val=0 then 11 else if i.val=1 then 8 else if i.val=2 then 8 else if i.val=3 then 8 else if i.val=4 then 8 else 7
private def sevenSix3Moves : Finset ℕ := {0,15,23,27,29,31,39,43,47,53,55,59,61,63}
private def sevenSix3Seeds : Finset (Finset (Fin 6)) :=
  ({53,29,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix3_moves_generated :
    generatedFamily sevenSix3Seeds=sevenSix3Moves.image (decodeSubset 6) := by decide
private theorem sevenSix3_moves_bound : ∀ t∈sevenSix3Moves,t<2^6 := by decide
private theorem sevenSix3_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix3_full_move : (63:ℕ)∈sevenSix3Moves := by decide
private theorem sevenSix3_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 3)=sevenSix3Seeds := by decide

private def sevenSix3OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix3Weights (decodeSubset 6 a)
private def sevenSix3OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix3OrdLeaf0No : Finset ℕ := ∅
private def sevenSix3OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,40),(.stable 0 23,40),(.stable 0 27,40),(.stable 0 29,40),(.stable 0 31,72),
  (.stable 0 39,36),(.stable 0 43,36),(.stable 0 47,68),(.stable 0 53,36),(.stable 0 55,68),
  (.stable 0 59,68),(.stable 0 61,68),(.join 1 8,33),(.join 1 20,8),(.join 1 24,7),
  (.join 1 34,4),(.join 1 36,4),(.join 2 17,8),(.join 2 28,4),(.join 3 4,8),
  (.join 3 8,8),(.join 3 48,8),(.join 4 8,1),(.join 4 42,8),(.join 5 8,8),
  (.join 5 40,16),(.join 6 24,9),(.join 6 40,13),(.join 6 48,13),(.join 8 22,4),
  (.join 9 17,1),(.join 9 32,4),(.join 9 36,20),(.join 9 48,32),(.join 10 20,7),
  (.join 10 52,29),(.join 12 48,16),(.join 12 50,21),(.join 14 16,4),(.join 16 32,37),
  (.join 16 34,13),(.join 16 38,8),(.join 17 40,11),(.join 17 48,4),(.join 18 33,28),
  (.join 18 36,8),(.join 20 32,21),(.join 24 34,20),(.join 26 48,4),(.join 34 44,3),
  (.join 36 56,8),(.join 44 54,5),(.present 0,512),(.upper 2,56),(.upper 4,51),
  (.upper 6,1),(.upper 8,14),(.upper 16,6),(.upper 32,10),(.upper 57,7),
  (.lower 62,1),(.present 63,100)
}
private theorem sevenSix3OrdLeaf0Valid :
    ∀ e∈sevenSix3OrdLeaf0Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3OrdLeaf0Yes sevenSix3OrdLeaf0No e.1=true := by decide
private theorem sevenSix3OrdLeaf0Offset : maskCertificateOffset sevenSix3OrdLeaf0Rows<(2:ℤ) := by decide
private theorem sevenSix3OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3OrdLeaf0Rows a=(2:ℤ)*sevenSix3OrdScore a := by decide
private def sevenSix3OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix3OrdLeaf1No : Finset ℕ := {0}
private def sevenSix3OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,20),(.stable 1 23,20),(.stable 1 27,20),(.stable 1 29,20),(.stable 1 31,36),
  (.stable 1 39,18),(.stable 1 43,18),(.stable 1 47,34),(.stable 1 53,18),(.stable 1 55,34),
  (.stable 1 59,34),(.stable 1 61,34),(.join 1 8,14),(.join 1 10,4),(.join 1 12,4),
  (.join 1 24,4),(.join 1 40,2),(.join 1 48,2),(.join 2 4,2),(.join 2 12,2),
  (.join 2 17,4),(.join 2 28,2),(.join 3 4,4),(.join 3 48,6),(.join 4 8,2),
  (.join 4 42,4),(.join 5 32,2),(.join 5 40,10),(.join 6 24,10),(.join 6 48,10),
  (.join 8 16,4),(.join 8 38,4),(.join 9 36,8),(.join 9 48,18),(.join 10 52,14),
  (.join 12 50,14),(.join 14 32,4),(.join 16 32,16),(.join 16 34,4),(.join 16 36,10),
  (.join 17 20,4),(.join 18 32,6),(.join 18 33,12),(.join 20 26,2),(.join 20 40,8),
  (.join 20 44,4),(.join 22 34,2),(.join 24 34,8),(.join 33 34,2),(.join 34 56,4),
  (.absent 0,50),(.present 1,308),(.upper 2,24),(.upper 3,2),(.upper 4,22),
  (.upper 8,10),(.upper 17,4),(.upper 32,8),(.upper 36,2),(.present 63,50)
}
private theorem sevenSix3OrdLeaf1Valid :
    ∀ e∈sevenSix3OrdLeaf1Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3OrdLeaf1Yes sevenSix3OrdLeaf1No e.1=true := by decide
private theorem sevenSix3OrdLeaf1Offset : maskCertificateOffset sevenSix3OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix3OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3OrdLeaf1Rows a=(1:ℤ)*sevenSix3OrdScore a := by decide
private def sevenSix3OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix3OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix3OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,20),(.stable 2 23,20),(.stable 2 27,20),(.stable 2 29,36),(.stable 2 39,18),
  (.stable 2 43,18),(.stable 2 47,34),(.stable 2 53,34),(.stable 2 59,34),(.stable 4 29,8),
  (.stable 4 53,18),(.stable 8 29,12),(.stable 8 53,2),(.stable 16 61,6),(.stable 24 53,18),
  (.stable 32 29,8),(.join 2 5,4),(.join 2 8,2),(.join 2 9,4),(.join 2 12,10),
  (.join 2 17,4),(.join 2 33,2),(.join 2 44,4),(.join 3 48,12),(.join 4 9,4),
  (.join 4 17,4),(.join 5 40,8),(.join 6 8,12),(.join 6 40,4),(.join 8 17,4),
  (.join 8 33,2),(.join 9 36,4),(.join 10 20,14),(.join 10 48,6),(.join 12 33,2),
  (.join 12 48,6),(.join 14 48,24),(.join 16 32,28),(.join 18 33,6),(.join 18 36,6),
  (.join 18 40,6),(.join 20 34,2),(.join 20 40,2),(.join 22 26,2),(.join 28 38,2),
  (.join 30 38,2),(.join 33 36,2),(.join 36 42,4),(.join 36 56,4),(.join 50 52,4),
  (.absent 0,50),(.absent 1,28),(.present 2,230),(.upper 6,2),(.upper 34,18),
  (.lower 45,4),(.lower 49,2),(.lower 57,18),(.present 63,50)
}
private theorem sevenSix3OrdLeaf2Valid :
    ∀ e∈sevenSix3OrdLeaf2Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3OrdLeaf2Yes sevenSix3OrdLeaf2No e.1=true := by decide
private theorem sevenSix3OrdLeaf2Offset : maskCertificateOffset sevenSix3OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix3OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3OrdLeaf2Rows a=(1:ℤ)*sevenSix3OrdScore a := by decide
private def sevenSix3OrdLeaf3Yes : Finset ℕ := {4,63}
private def sevenSix3OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix3OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 4 15,20),(.stable 4 23,20),(.stable 4 27,36),(.stable 4 29,20),(.stable 4 39,18),
  (.stable 4 43,34),(.stable 4 53,18),(.stable 4 55,34),(.stable 4 61,34),(.stable 8 27,20),
  (.stable 16 43,12),(.stable 24 43,8),(.stable 32 43,18),(.stable 48 27,14),(.join 3 8,4),
  (.join 3 16,6),(.join 3 32,2),(.join 4 10,6),(.join 4 32,2),(.join 4 33,2),
  (.join 4 56,4),(.join 5 6,4),(.join 5 8,4),(.join 5 20,4),(.join 6 24,4),
  (.join 6 40,10),(.join 8 52,6),(.join 9 32,2),(.join 9 36,10),(.join 10 16,12),
  (.join 12 18,10),(.join 12 33,8),(.join 14 32,2),(.join 14 48,6),(.join 16 42,4),
  (.join 17 32,2),(.join 17 34,6),(.join 17 40,4),(.join 18 33,4),(.join 18 44,4),
  (.join 19 32,2),(.join 20 32,2),(.join 20 34,12),(.join 22 40,2),(.join 24 34,2),
  (.join 24 38,4),(.join 26 32,2),(.join 26 36,12),(.join 28 32,2),(.join 40 50,4),
  (.absent 0,50),(.absent 1,28),(.absent 2,34),(.present 4,214),(.lower 25,4),
  (.lower 51,6),(.lower 57,14),(.present 63,50)
}
private theorem sevenSix3OrdLeaf3Valid :
    ∀ e∈sevenSix3OrdLeaf3Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3OrdLeaf3Yes sevenSix3OrdLeaf3No e.1=true := by decide
private theorem sevenSix3OrdLeaf3Offset : maskCertificateOffset sevenSix3OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix3OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3OrdLeaf3Rows a=(1:ℤ)*sevenSix3OrdScore a := by decide
private def sevenSix3OrdLeaf4Yes : Finset ℕ := {63}
private def sevenSix3OrdLeaf4No : Finset ℕ := {0,1,2,4}
private def sevenSix3OrdLeaf4Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 15,12),(.stable 5 15,8),(.stable 6 39,18),(.stable 8 23,30),(.stable 9 43,12),
  (.stable 10 43,6),(.stable 12 29,2),(.stable 12 53,16),(.stable 14 23,2),(.stable 16 15,4),
  (.stable 16 23,8),(.stable 16 39,22),(.stable 17 29,12),(.stable 18 27,10),(.stable 20 23,12),
  (.stable 20 53,4),(.stable 24 27,8),(.stable 24 29,6),(.stable 26 27,2),(.stable 32 15,34),
  (.stable 32 53,2),(.stable 33 29,2),(.stable 33 53,12),(.stable 34 27,16),(.stable 36 29,12),
  (.stable 40 27,14),(.stable 40 29,4),(.stable 42 27,4),(.stable 48 23,8),(.stable 50 23,4),
  (.join 5 8,4),(.join 10 48,12),(.join 18 36,8),(.join 20 40,2),(.join 22 28,2),
  (.join 24 44,4),(.join 34 52,4),(.join 38 56,4),(.absent 0,50),(.absent 1,28),
  (.absent 2,34),(.absent 4,34),(.lower 7,4),(.lower 11,4),(.lower 19,4),
  (.lower 21,4),(.lower 25,4),(.lower 30,12),(.lower 35,2),(.lower 37,2),
  (.lower 41,2),(.lower 45,18),(.lower 46,12),(.lower 49,2),(.lower 51,18),
  (.lower 57,18),(.lower 60,6),(.lower 62,24),(.present 63,50)
}
private theorem sevenSix3OrdLeaf4Valid :
    ∀ e∈sevenSix3OrdLeaf4Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3OrdLeaf4Yes sevenSix3OrdLeaf4No e.1=true := by decide
private theorem sevenSix3OrdLeaf4Offset : maskCertificateOffset sevenSix3OrdLeaf4Rows<(1:ℤ) := by decide
private theorem sevenSix3OrdLeaf4Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3OrdLeaf4Rows a=(1:ℤ)*sevenSix3OrdScore a := by decide
private theorem sevenSix3_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix3Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix3OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix3_full_move
    rw [sevenSix3_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3OrdLeaf0Yes sevenSix3OrdLeaf0No
      sevenSix3OrdScore sevenSix3OrdLeaf0Rows 2 sub cl stable ?_ ?_
      sevenSix3OrdLeaf0Valid (by decide) sevenSix3OrdLeaf0Offset sevenSix3OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix3OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix3OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3OrdLeaf1Yes sevenSix3OrdLeaf1No
        sevenSix3OrdScore sevenSix3OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix3OrdLeaf1Valid (by decide) sevenSix3OrdLeaf1Offset sevenSix3OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix3OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix3OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3OrdLeaf2Yes sevenSix3OrdLeaf2No
          sevenSix3OrdScore sevenSix3OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix3OrdLeaf2Valid (by decide) sevenSix3OrdLeaf2Offset sevenSix3OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix3OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix3OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        by_cases h_4 : 4∈S
        ·
          refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3OrdLeaf3Yes sevenSix3OrdLeaf3No
            sevenSix3OrdScore sevenSix3OrdLeaf3Rows 1 sub cl stable ?_ ?_
            sevenSix3OrdLeaf3Valid (by decide) sevenSix3OrdLeaf3Offset sevenSix3OrdLeaf3Coeff
          · intro a ha
            simp only [sevenSix3OrdLeaf3Yes,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl
            · exact h_4
            · exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix3OrdLeaf3No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
        ·
          refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3OrdLeaf4Yes sevenSix3OrdLeaf4No
            sevenSix3OrdScore sevenSix3OrdLeaf4Rows 1 sub cl stable ?_ ?_
            sevenSix3OrdLeaf4Valid (by decide) sevenSix3OrdLeaf4Offset sevenSix3OrdLeaf4Coeff
          · intro a ha
            simp only [sevenSix3OrdLeaf4Yes,mem_singleton] at ha
            subst a; exact top
          · apply disjoint_left.mpr
            intro a ha aS
            simp only [sevenSix3OrdLeaf4No,mem_insert,mem_singleton] at ha
            rcases ha with rfl|rfl|rfl|rfl
            · exact h_0 aS
            · exact h_1 aS
            · exact h_2 aS
            · exact h_4 aS

private def sevenSix3IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix3Weights (decodeSubset 6 a)
private def sevenSix3IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix3IntLeaf0No : Finset ℕ := ∅
private def sevenSix3IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,65),(.stable 0 23,65),(.stable 0 27,65),(.stable 0 29,65),(.stable 0 31,173),
  (.stable 0 39,56),(.stable 0 43,56),(.stable 0 47,162),(.stable 0 53,56),(.stable 0 55,162),
  (.stable 0 59,162),(.stable 0 61,162),(.join 3 48,38),(.join 5 40,17),(.join 6 24,38),
  (.join 6 40,29),(.join 8 16,10),(.join 8 50,21),(.join 9 56,39),(.join 10 52,10),
  (.join 14 48,32),(.join 16 41,17),(.join 18 36,24),(.join 20 42,39),(.join 24 34,8),
  (.join 24 38,34),(.join 26 36,14),(.join 33 44,39),(.join 38 48,5),(.join 40 52,29),
  (.join 49 50,18),(.present 0,1199),(.upper 1,67),(.upper 2,76),(.upper 3,17),
  (.upper 4,76),(.upper 5,38),(.upper 6,3),(.upper 7,11),(.upper 8,45),
  (.upper 9,16),(.upper 10,60),(.upper 11,11),(.upper 12,70),(.upper 13,11),
  (.upper 16,49),(.upper 17,55),(.upper 18,46),(.upper 19,11),(.upper 20,31),
  (.upper 21,11),(.upper 22,32),(.upper 25,11),(.upper 26,18),(.upper 28,32),
  (.upper 32,79),(.upper 33,21),(.upper 34,67),(.upper 35,18),(.upper 36,37),
  (.upper 37,18),(.upper 41,1),(.present 63,300)
}
private theorem sevenSix3IntLeaf0Valid :
    ∀ e∈sevenSix3IntLeaf0Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3IntLeaf0Yes sevenSix3IntLeaf0No e.1=true := by decide
private theorem sevenSix3IntLeaf0Offset : maskCertificateOffset sevenSix3IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix3IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3IntLeaf0Rows a=(1:ℤ)*sevenSix3IntScore a := by decide
private def sevenSix3IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix3IntLeaf1No : Finset ℕ := {0}
private def sevenSix3IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,65),(.stable 1 23,65),(.stable 1 27,65),(.stable 1 29,65),(.stable 1 31,173),
  (.stable 1 39,56),(.stable 1 43,56),(.stable 1 47,162),(.stable 1 53,56),(.stable 1 55,162),
  (.stable 1 59,162),(.stable 1 61,162),(.join 1 56,18),(.join 3 48,29),(.join 6 24,38),
  (.join 8 37,17),(.join 10 36,29),(.join 10 48,29),(.join 12 52,29),(.join 19 34,9),
  (.join 20 42,29),(.join 22 40,3),(.join 22 50,29),(.join 24 38,32),(.join 26 36,32),
  (.join 28 34,23),(.join 33 44,39),(.join 33 56,21),(.join 34 49,8),(.join 41 48,17),
  (.join 42 52,10),(.join 49 50,10),(.absent 0,50),(.present 1,1200),(.upper 2,76),
  (.upper 3,26),(.upper 4,76),(.upper 5,55),(.upper 6,32),(.upper 7,11),
  (.upper 8,59),(.upper 9,55),(.upper 10,12),(.upper 11,11),(.upper 12,41),
  (.upper 13,11),(.upper 14,32),(.upper 16,76),(.upper 17,55),(.upper 18,70),
  (.upper 19,2),(.upper 20,41),(.upper 21,11),(.upper 25,11),(.upper 28,9),
  (.upper 32,79),(.upper 34,35),(.upper 35,18),(.upper 36,14),(.upper 37,1),
  (.upper 38,7),(.upper 40,72),(.upper 41,1),(.present 63,300)
}
private theorem sevenSix3IntLeaf1Valid :
    ∀ e∈sevenSix3IntLeaf1Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3IntLeaf1Yes sevenSix3IntLeaf1No e.1=true := by decide
private theorem sevenSix3IntLeaf1Offset : maskCertificateOffset sevenSix3IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix3IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3IntLeaf1Rows a=(1:ℤ)*sevenSix3IntScore a := by decide
private def sevenSix3IntLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix3IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix3IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,65),(.stable 2 23,65),(.stable 2 27,65),(.stable 2 29,173),(.stable 2 39,56),
  (.stable 2 43,56),(.stable 2 47,162),(.stable 2 53,162),(.stable 2 59,162),(.stable 4 29,54),
  (.stable 4 53,1),(.stable 4 61,3),(.stable 8 53,47),(.stable 9 53,38),(.stable 12 53,25),
  (.stable 16 61,31),(.join 2 28,6),(.join 2 44,29),(.join 4 41,18),(.join 5 48,55),
  (.join 6 56,10),(.join 8 21,11),(.join 8 49,18),(.join 9 36,17),(.join 10 52,39),
  (.join 12 26,32),(.join 12 48,3),(.join 12 50,10),(.join 13 32,11),(.join 14 48,11),
  (.join 16 38,29),(.join 17 40,27),(.join 18 33,50),(.join 20 42,39),(.join 22 40,10),
  (.join 24 38,10),(.join 25 56,11),(.join 28 32,26),(.join 33 44,10),(.join 35 48,6),
  (.join 37 56,18),(.join 40 50,29),(.absent 0,50),(.absent 1,67),(.present 2,925),
  (.upper 3,55),(.upper 6,60),(.upper 7,11),(.upper 10,31),(.upper 11,11),
  (.upper 14,21),(.upper 16,16),(.upper 17,28),(.upper 18,20),(.upper 19,11),
  (.upper 20,31),(.upper 22,22),(.upper 24,60),(.upper 32,42),(.upper 34,75),
  (.upper 35,12),(.upper 36,58),(.upper 40,9),(.present 63,300)
}
private theorem sevenSix3IntLeaf2Valid :
    ∀ e∈sevenSix3IntLeaf2Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3IntLeaf2Yes sevenSix3IntLeaf2No e.1=true := by decide
private theorem sevenSix3IntLeaf2Offset : maskCertificateOffset sevenSix3IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix3IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3IntLeaf2Rows a=(1:ℤ)*sevenSix3IntScore a := by decide
private def sevenSix3IntLeaf3Yes : Finset ℕ := {63}
private def sevenSix3IntLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix3IntLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 53,55),(.stable 4 15,65),(.stable 4 23,11),(.stable 5 23,38),(.stable 5 29,16),
  (.stable 6 23,16),(.stable 6 27,54),(.stable 7 39,11),(.stable 8 29,38),(.stable 8 43,20),
  (.stable 9 53,35),(.stable 10 23,64),(.stable 11 23,11),(.stable 12 23,22),(.stable 12 39,48),
  (.stable 13 29,11),(.stable 16 27,44),(.stable 17 43,55),(.stable 18 15,21),(.stable 18 27,21),
  (.stable 18 39,28),(.stable 20 39,22),(.stable 21 53,11),(.stable 24 43,18),(.stable 24 53,52),
  (.stable 25 53,11),(.stable 26 43,32),(.stable 32 15,74),(.stable 32 29,4),(.stable 33 39,15),
  (.stable 33 53,45),(.stable 36 29,20),(.stable 36 39,30),(.stable 40 15,40),(.stable 42 43,36),
  (.stable 48 23,57),(.stable 49 27,18),(.stable 50 27,39),(.stable 52 29,39),(.join 8 37,18),
  (.join 9 36,20),(.join 10 20,6),(.join 14 16,32),(.join 19 34,11),(.join 20 34,18),
  (.join 20 40,14),(.join 20 56,10),(.join 22 38,12),(.join 22 40,20),(.join 28 36,4),
  (.join 28 38,28),(.join 34 44,18),(.join 34 56,29),(.join 35 48,18),(.join 41 44,18),
  (.join 42 44,4),(.absent 0,50),(.absent 1,67),(.absent 2,76),(.upper 5,1),
  (.lower 31,1),(.upper 32,1),(.lower 34,1),(.upper 36,1),(.lower 38,1),
  (.upper 40,1),(.lower 42,1),(.lower 44,1),(.lower 46,7),(.lower 51,27),
  (.upper 54,1),(.lower 57,56),(.lower 60,1),(.lower 61,1),(.lower 62,81),
  (.present 63,300)
}
private theorem sevenSix3IntLeaf3Valid :
    ∀ e∈sevenSix3IntLeaf3Rows,validMaskRow (range 64) sevenSix3Moves sevenSix3IntLeaf3Yes sevenSix3IntLeaf3No e.1=true := by decide
private theorem sevenSix3IntLeaf3Offset : maskCertificateOffset sevenSix3IntLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix3IntLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix3IntLeaf3Rows a=(1:ℤ)*sevenSix3IntScore a := by decide
private theorem sevenSix3_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix3Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix3IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix3_full_move
    rw [sevenSix3_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3IntLeaf0Yes sevenSix3IntLeaf0No
      sevenSix3IntScore sevenSix3IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix3IntLeaf0Valid (by decide) sevenSix3IntLeaf0Offset sevenSix3IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix3IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix3IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3IntLeaf1Yes sevenSix3IntLeaf1No
        sevenSix3IntScore sevenSix3IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix3IntLeaf1Valid (by decide) sevenSix3IntLeaf1Offset sevenSix3IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix3IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix3IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3IntLeaf2Yes sevenSix3IntLeaf2No
          sevenSix3IntScore sevenSix3IntLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix3IntLeaf2Valid (by decide) sevenSix3IntLeaf2Offset sevenSix3IntLeaf2Coeff
        · intro a ha
          simp only [sevenSix3IntLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix3IntLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix3Moves sevenSix3IntLeaf3Yes sevenSix3IntLeaf3No
          sevenSix3IntScore sevenSix3IntLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix3IntLeaf3Valid (by decide) sevenSix3IntLeaf3Offset sevenSix3IntLeaf3Coeff
        · intro a ha
          simp only [sevenSix3IntLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix3IntLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

theorem sevenOnSixCase3_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 3),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix3Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix3Weights A) := by
  rw [sevenSix3_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix3Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix3Seeds one A a
    rw [sevenSix3_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix3Moves (maskWeightedIntrinsic sevenSix3Weights)
      sevenSix3_moves_bound sevenSix3_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix3Moves (maskWeightedOrdinary sevenSix3Weights)
      sevenSix3_moves_bound sevenSix3_ord_mask_law J cl stable⟩

#print axioms sevenOnSixCase0_law
#print axioms sevenOnSixCase1_law
#print axioms sevenOnSixCase2_law
#print axioms sevenOnSixCase3_law
end UnionClosedBoundary
