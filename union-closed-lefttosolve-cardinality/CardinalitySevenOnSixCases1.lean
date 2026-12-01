import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace
import CardinalitySevenOnSixCases0

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def sevenSix4Weights (i : Fin 6) : ℕ := if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 2 else if i.val=3 then 2 else if i.val=4 then 2 else 1
private def sevenSix4Moves : Finset ℕ := {0,15,23,27,29,30,31,39,43,47,55,59,63}
private def sevenSix4Seeds : Finset (Finset (Fin 6)) :=
  ({30,29,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix4_moves_generated :
    generatedFamily sevenSix4Seeds=sevenSix4Moves.image (decodeSubset 6) := by decide
private theorem sevenSix4_moves_bound : ∀ t∈sevenSix4Moves,t<2^6 := by decide
private theorem sevenSix4_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix4_full_move : (63:ℕ)∈sevenSix4Moves := by decide
private theorem sevenSix4_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 4)=sevenSix4Seeds := by decide

private def sevenSix4OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix4Weights (decodeSubset 6 a)
private def sevenSix4OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix4OrdLeaf0No : Finset ℕ := ∅
private def sevenSix4OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,5),(.stable 0 23,5),(.stable 0 27,5),(.stable 0 29,5),(.stable 0 30,5),
  (.stable 0 31,9),(.stable 0 39,3),(.stable 0 43,3),(.stable 0 47,7),(.stable 0 55,7),
  (.stable 0 59,7),(.stable 32 29,6),(.stable 32 30,3),(.stable 34 30,4),(.join 1 12,1),
  (.join 1 18,1),(.join 1 20,1),(.join 2 5,1),(.join 2 9,1),(.join 2 12,1),
  (.join 2 16,2),(.join 2 20,1),(.join 4 33,1),(.join 4 40,1),(.join 5 52,1),
  (.join 5 56,1),(.join 6 48,3),(.join 8 17,1),(.join 8 18,1),(.join 8 20,1),
  (.join 8 37,2),(.join 10 36,1),(.join 10 48,1),(.join 12 40,1),(.join 16 44,3),
  (.join 17 36,2),(.join 18 33,1),(.join 18 40,2),(.join 24 33,3),(.join 35 48,1),
  (.join 36 41,1),(.join 36 42,1),(.join 38 40,1),(.join 49 50,1),(.present 0,50),
  (.upper 1,4),(.upper 2,1),(.upper 3,3),(.upper 4,5),(.upper 8,2),
  (.upper 9,2),(.upper 10,1),(.upper 16,2),(.upper 34,1),(.present 63,11)
}
private theorem sevenSix4OrdLeaf0Valid :
    ∀ e∈sevenSix4OrdLeaf0Rows,validMaskRow (range 64) sevenSix4Moves sevenSix4OrdLeaf0Yes sevenSix4OrdLeaf0No e.1=true := by decide
private theorem sevenSix4OrdLeaf0Offset : maskCertificateOffset sevenSix4OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix4OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix4OrdLeaf0Rows a=(1:ℤ)*sevenSix4OrdScore a := by decide
private def sevenSix4OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix4OrdLeaf1No : Finset ℕ := {0}
private def sevenSix4OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,5),(.stable 1 23,5),(.stable 1 27,5),(.stable 1 29,5),(.stable 1 30,9),
  (.stable 1 39,3),(.stable 1 43,3),(.stable 1 47,7),(.stable 1 55,7),(.stable 1 59,7),
  (.stable 2 30,6),(.stable 32 29,3),(.stable 32 30,6),(.stable 40 29,2),(.stable 44 29,1),
  (.stable 48 29,1),(.join 1 6,1),(.join 1 8,1),(.join 1 12,1),(.join 2 9,1),
  (.join 4 8,2),(.join 4 10,1),(.join 4 17,1),(.join 4 34,1),(.join 6 40,2),
  (.join 8 17,1),(.join 8 20,1),(.join 9 36,3),(.join 10 48,1),(.join 12 42,1),
  (.join 12 48,2),(.join 16 33,2),(.join 16 35,1),(.join 16 38,2),(.join 16 41,1),
  (.join 17 18,1),(.join 18 20,1),(.join 18 52,1),(.join 20 37,1),(.join 24 34,2),
  (.join 30 34,1),(.join 33 50,1),(.join 33 56,2),(.join 34 49,1),(.join 36 49,2),
  (.absent 0,11),(.present 1,52),(.upper 3,3),(.upper 4,2),(.upper 5,3),
  (.upper 8,2),(.upper 10,1),(.upper 12,1),(.upper 16,1),(.upper 24,1),
  (.lower 26,1),(.upper 40,1),(.upper 48,1),(.lower 56,1),(.lower 60,1),
  (.present 63,11)
}
private theorem sevenSix4OrdLeaf1Valid :
    ∀ e∈sevenSix4OrdLeaf1Rows,validMaskRow (range 64) sevenSix4Moves sevenSix4OrdLeaf1Yes sevenSix4OrdLeaf1No e.1=true := by decide
private theorem sevenSix4OrdLeaf1Offset : maskCertificateOffset sevenSix4OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix4OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix4OrdLeaf1Rows a=(1:ℤ)*sevenSix4OrdScore a := by decide
private def sevenSix4OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix4OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix4OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,5),(.stable 2 23,5),(.stable 2 27,5),(.stable 2 29,9),(.stable 2 30,5),
  (.stable 2 39,3),(.stable 2 43,3),(.stable 2 47,7),(.stable 2 55,7),(.stable 2 59,7),
  (.stable 4 29,5),(.stable 32 29,6),(.stable 32 30,3),(.stable 37 29,1),(.stable 48 30,4),
  (.join 2 12,1),(.join 2 36,1),(.join 2 49,1),(.join 3 4,1),(.join 3 16,1),
  (.join 4 41,1),(.join 5 8,1),(.join 5 16,1),(.join 5 40,1),(.join 6 16,1),
  (.join 6 40,2),(.join 8 18,3),(.join 8 20,2),(.join 9 10,1),(.join 9 16,1),
  (.join 12 42,1),(.join 16 36,1),(.join 16 38,2),(.join 17 36,3),(.join 20 34,1),
  (.join 24 33,3),(.join 26 34,2),(.join 28 36,1),(.join 33 44,1),(.join 33 50,1),
  (.join 34 56,1),(.join 35 48,1),(.join 40 52,2),(.absent 0,11),(.absent 1,7),
  (.present 2,52),(.upper 3,1),(.upper 8,1),(.upper 9,1),(.upper 10,2),
  (.upper 12,1),(.upper 34,1),(.lower 36,1),(.present 63,11)
}
private theorem sevenSix4OrdLeaf2Valid :
    ∀ e∈sevenSix4OrdLeaf2Rows,validMaskRow (range 64) sevenSix4Moves sevenSix4OrdLeaf2Yes sevenSix4OrdLeaf2No e.1=true := by decide
private theorem sevenSix4OrdLeaf2Offset : maskCertificateOffset sevenSix4OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix4OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix4OrdLeaf2Rows a=(1:ℤ)*sevenSix4OrdScore a := by decide
private def sevenSix4OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix4OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix4OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 55,3),(.stable 4 15,4),(.stable 4 30,3),(.stable 5 15,1),(.stable 5 23,2),
  (.stable 6 23,3),(.stable 8 39,5),(.stable 9 27,2),(.stable 10 23,2),(.stable 10 30,1),
  (.stable 12 29,3),(.stable 16 15,7),(.stable 20 29,2),(.stable 20 30,1),(.stable 24 27,3),
  (.stable 32 15,2),(.stable 32 23,4),(.stable 32 27,3),(.stable 33 39,2),(.stable 33 43,2),
  (.stable 34 27,3),(.stable 35 39,1),(.stable 36 29,2),(.stable 38 30,1),(.stable 40 30,5),
  (.stable 42 43,1),(.stable 48 29,5),(.stable 50 27,1),(.stable 52 30,1),(.join 8 17,1),
  (.join 8 37,1),(.join 9 49,1),(.join 17 18,1),(.join 17 34,1),(.join 18 36,2),
  (.join 33 44,1),(.join 34 56,1),(.join 36 41,1),(.absent 0,11),(.absent 1,7),
  (.absent 2,7),(.lower 7,1),(.lower 11,1),(.lower 13,1),(.lower 14,1),
  (.lower 21,1),(.lower 22,1),(.lower 26,1),(.lower 28,1),(.lower 46,3),
  (.lower 51,2),(.lower 53,3),(.lower 54,1),(.lower 57,2),(.lower 58,2),
  (.lower 60,3),(.present 63,11)
}
private theorem sevenSix4OrdLeaf3Valid :
    ∀ e∈sevenSix4OrdLeaf3Rows,validMaskRow (range 64) sevenSix4Moves sevenSix4OrdLeaf3Yes sevenSix4OrdLeaf3No e.1=true := by decide
private theorem sevenSix4OrdLeaf3Offset : maskCertificateOffset sevenSix4OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix4OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix4OrdLeaf3Rows a=(1:ℤ)*sevenSix4OrdScore a := by decide
private theorem sevenSix4_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix4Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix4OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix4_full_move
    rw [sevenSix4_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix4Moves sevenSix4OrdLeaf0Yes sevenSix4OrdLeaf0No
      sevenSix4OrdScore sevenSix4OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix4OrdLeaf0Valid (by decide) sevenSix4OrdLeaf0Offset sevenSix4OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix4OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix4OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix4Moves sevenSix4OrdLeaf1Yes sevenSix4OrdLeaf1No
        sevenSix4OrdScore sevenSix4OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix4OrdLeaf1Valid (by decide) sevenSix4OrdLeaf1Offset sevenSix4OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix4OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix4OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix4Moves sevenSix4OrdLeaf2Yes sevenSix4OrdLeaf2No
          sevenSix4OrdScore sevenSix4OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix4OrdLeaf2Valid (by decide) sevenSix4OrdLeaf2Offset sevenSix4OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix4OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix4OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix4Moves sevenSix4OrdLeaf3Yes sevenSix4OrdLeaf3No
          sevenSix4OrdScore sevenSix4OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix4OrdLeaf3Valid (by decide) sevenSix4OrdLeaf3Offset sevenSix4OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix4OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix4OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix4IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix4Weights (decodeSubset 6 a)
private def sevenSix4IntLeaf0Yes : Finset ℕ := {63}
private def sevenSix4IntLeaf0No : Finset ℕ := ∅
private def sevenSix4IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,8),(.stable 0 29,14),(.stable 1 23,24),(.stable 1 27,8),(.stable 2 27,18),
  (.stable 3 29,26),(.stable 4 27,32),(.stable 5 43,16),(.stable 6 15,16),(.stable 6 23,10),
  (.stable 7 43,4),(.stable 8 23,4),(.stable 8 30,22),(.stable 9 29,20),(.stable 9 43,6),
  (.stable 10 59,15),(.stable 11 27,4),(.stable 12 15,10),(.stable 13 39,4),(.stable 16 30,12),
  (.stable 16 39,17),(.stable 17 39,7),(.stable 18 39,19),(.stable 18 43,7),(.stable 20 39,10),
  (.stable 22 39,4),(.stable 24 15,26),(.stable 25 27,4),(.stable 32 15,30),(.stable 33 29,36),
  (.stable 34 15,12),(.stable 35 27,18),(.stable 36 30,36),(.stable 37 39,9),(.stable 38 39,7),
  (.stable 40 29,12),(.stable 40 30,8),(.stable 41 29,18),(.stable 42 30,7),(.stable 42 43,10),
  (.stable 44 30,7),(.stable 48 27,20),(.stable 50 30,4),(.stable 52 23,9),(.stable 56 27,6),
  (.join 2 49,2),(.join 2 56,12),(.join 5 44,10),(.join 8 37,6),(.join 10 38,11),
  (.join 12 48,16),(.join 14 34,4),(.join 16 37,3),(.join 17 50,10),(.join 17 52,9),
  (.join 19 32,4),(.join 20 34,16),(.join 21 32,4),(.join 26 50,4),(.join 28 34,4),
  (.join 40 49,16),(.join 42 44,1),(.present 63,132)
}
private theorem sevenSix4IntLeaf0Valid :
    ∀ e∈sevenSix4IntLeaf0Rows,validMaskRow (range 64) sevenSix4Moves sevenSix4IntLeaf0Yes sevenSix4IntLeaf0No e.1=true := by decide
private theorem sevenSix4IntLeaf0Offset : maskCertificateOffset sevenSix4IntLeaf0Rows<(2:ℤ) := by decide
private theorem sevenSix4IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix4IntLeaf0Rows a=(2:ℤ)*sevenSix4IntScore a := by decide
private theorem sevenSix4_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix4Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix4IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix4_full_move
    rw [sevenSix4_top_mask a (sub h)] at m; exact m
  refine linear_mask_certificate (range 64) S sevenSix4Moves sevenSix4IntLeaf0Yes sevenSix4IntLeaf0No
    sevenSix4IntScore sevenSix4IntLeaf0Rows 2 sub cl stable ?_ ?_
    sevenSix4IntLeaf0Valid (by decide) sevenSix4IntLeaf0Offset sevenSix4IntLeaf0Coeff
  · intro a ha
    simp only [sevenSix4IntLeaf0Yes,mem_singleton] at ha
    subst a; exact top
  · apply disjoint_left.mpr
    intro a ha aS
    simp only [sevenSix4IntLeaf0No,notMem_empty] at ha

theorem sevenOnSixCase4_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 4),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix4Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix4Weights A) := by
  rw [sevenSix4_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix4Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix4Seeds one A a
    rw [sevenSix4_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix4Moves (maskWeightedIntrinsic sevenSix4Weights)
      sevenSix4_moves_bound sevenSix4_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix4Moves (maskWeightedOrdinary sevenSix4Weights)
      sevenSix4_moves_bound sevenSix4_ord_mask_law J cl stable⟩

def sevenSix5Weights (i : Fin 6) : ℕ := if i.val=0 then 4 else if i.val=1 then 4 else if i.val=2 then 4 else if i.val=3 then 4 else if i.val=4 then 3 else 3
private def sevenSix5Moves : Finset ℕ := {0,15,23,27,29,31,39,43,46,47,55,59,63}
private def sevenSix5Seeds : Finset (Finset (Fin 6)) :=
  ({46,29,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix5_moves_generated :
    generatedFamily sevenSix5Seeds=sevenSix5Moves.image (decodeSubset 6) := by decide
private theorem sevenSix5_moves_bound : ∀ t∈sevenSix5Moves,t<2^6 := by decide
private theorem sevenSix5_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix5_full_move : (63:ℕ)∈sevenSix5Moves := by decide
private theorem sevenSix5_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 5)=sevenSix5Seeds := by decide

private def sevenSix5OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix5Weights (decodeSubset 6 a)
private def sevenSix5OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix5OrdLeaf0No : Finset ℕ := ∅
private def sevenSix5OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,10),(.stable 0 23,8),(.stable 0 27,8),(.stable 0 29,8),(.stable 0 31,16),
  (.stable 0 39,8),(.stable 0 43,8),(.stable 0 46,8),(.stable 0 47,16),(.stable 0 55,14),
  (.stable 0 59,14),(.stable 16 46,14),(.stable 32 29,14),(.join 1 6,2),(.join 1 12,2),
  (.join 2 9,2),(.join 2 12,2),(.join 2 52,2),(.join 2 56,2),(.join 4 56,6),
  (.join 5 40,6),(.join 6 48,4),(.join 8 48,6),(.join 9 36,2),(.join 10 20,6),
  (.join 12 18,2),(.join 17 34,4),(.join 17 36,4),(.join 18 33,2),(.join 24 33,6),
  (.join 24 34,2),(.join 36 49,2),(.join 40 50,2),(.present 0,96),(.upper 1,10),
  (.upper 2,6),(.upper 3,6),(.upper 4,8),(.upper 8,8),(.upper 9,2),
  (.upper 16,2),(.upper 18,4),(.upper 20,2),(.upper 32,2),(.upper 34,2),
  (.present 63,22)
}
private theorem sevenSix5OrdLeaf0Valid :
    ∀ e∈sevenSix5OrdLeaf0Rows,validMaskRow (range 64) sevenSix5Moves sevenSix5OrdLeaf0Yes sevenSix5OrdLeaf0No e.1=true := by decide
private theorem sevenSix5OrdLeaf0Offset : maskCertificateOffset sevenSix5OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix5OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix5OrdLeaf0Rows a=(1:ℤ)*sevenSix5OrdScore a := by decide
private def sevenSix5OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix5OrdLeaf1No : Finset ℕ := {0}
private def sevenSix5OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,10),(.stable 1 23,8),(.stable 1 27,8),(.stable 1 29,8),(.stable 1 31,16),
  (.stable 1 39,8),(.stable 1 43,8),(.stable 1 46,16),(.stable 1 55,14),(.stable 1 59,14),
  (.stable 2 46,8),(.stable 16 46,6),(.stable 24 46,8),(.stable 32 29,7),(.stable 48 29,7),
  (.join 1 6,2),(.join 1 12,2),(.join 2 9,2),(.join 2 32,3),(.join 2 52,1),
  (.join 4 8,3),(.join 4 10,2),(.join 4 50,3),(.join 4 56,2),(.join 5 40,4),
  (.join 8 49,6),(.join 8 50,3),(.join 9 36,4),(.join 10 20,1),(.join 10 48,3),
  (.join 12 18,7),(.join 16 33,4),(.join 16 34,6),(.join 17 34,5),(.join 17 36,3),
  (.join 18 36,1),(.join 18 52,1),(.join 20 33,3),(.join 20 40,4),(.join 33 50,1),
  (.absent 0,22),(.present 1,100),(.upper 3,6),(.upper 4,4),(.upper 5,2),
  (.upper 6,4),(.upper 8,2),(.lower 18,1),(.upper 32,6),(.upper 50,1),
  (.present 63,22)
}
private theorem sevenSix5OrdLeaf1Valid :
    ∀ e∈sevenSix5OrdLeaf1Rows,validMaskRow (range 64) sevenSix5Moves sevenSix5OrdLeaf1Yes sevenSix5OrdLeaf1No e.1=true := by decide
private theorem sevenSix5OrdLeaf1Offset : maskCertificateOffset sevenSix5OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix5OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix5OrdLeaf1Rows a=(1:ℤ)*sevenSix5OrdScore a := by decide
private def sevenSix5OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix5OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix5OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,10),(.stable 2 23,8),(.stable 2 27,8),(.stable 2 29,16),(.stable 2 39,8),
  (.stable 2 43,8),(.stable 2 46,8),(.stable 2 47,16),(.stable 2 55,14),(.stable 2 59,14),
  (.stable 4 29,8),(.stable 16 46,14),(.stable 32 29,6),(.stable 48 29,8),(.join 2 16,2),
  (.join 2 49,2),(.join 3 4,2),(.join 4 9,2),(.join 4 41,2),(.join 5 32,6),
  (.join 6 10,2),(.join 6 48,2),(.join 8 37,6),(.join 9 10,2),(.join 9 32,2),
  (.join 10 20,2),(.join 12 18,6),(.join 17 34,2),(.join 17 36,6),(.join 18 36,2),
  (.join 18 40,2),(.join 20 40,6),(.join 24 33,6),(.join 24 34,2),(.join 33 50,2),
  (.join 34 52,2),(.join 34 56,2),(.absent 0,22),(.absent 1,14),(.present 2,100),
  (.upper 3,4),(.upper 6,2),(.upper 8,8),(.upper 32,2),(.present 63,22)
}
private theorem sevenSix5OrdLeaf2Valid :
    ∀ e∈sevenSix5OrdLeaf2Rows,validMaskRow (range 64) sevenSix5Moves sevenSix5OrdLeaf2Yes sevenSix5OrdLeaf2No e.1=true := by decide
private theorem sevenSix5OrdLeaf2Offset : maskCertificateOffset sevenSix5OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix5OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix5OrdLeaf2Rows a=(1:ℤ)*sevenSix5OrdScore a := by decide
private def sevenSix5OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix5OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix5OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 55,6),(.stable 4 15,10),(.stable 4 23,2),(.stable 5 23,4),(.stable 5 29,2),
  (.stable 6 23,2),(.stable 6 39,4),(.stable 8 27,6),(.stable 8 43,8),(.stable 10 27,2),
  (.stable 10 39,4),(.stable 12 29,6),(.stable 16 15,16),(.stable 17 43,8),(.stable 18 39,4),
  (.stable 18 46,4),(.stable 20 46,2),(.stable 24 46,6),(.stable 32 15,12),(.stable 32 27,4),
  (.stable 33 23,4),(.stable 34 46,8),(.stable 36 29,2),(.stable 36 39,4),(.stable 40 27,2),
  (.stable 48 29,10),(.stable 50 46,2),(.stable 56 29,2),(.join 4 9,2),(.join 9 36,2),
  (.join 9 49,2),(.join 20 40,6),(.join 24 33,2),(.join 33 52,2),(.absent 0,22),
  (.absent 1,14),(.absent 2,14),(.lower 7,2),(.lower 11,2),(.lower 14,2),
  (.lower 30,8),(.lower 45,6),(.lower 51,6),(.lower 53,4),(.lower 54,6),
  (.lower 57,2),(.lower 58,6),(.present 63,22)
}
private theorem sevenSix5OrdLeaf3Valid :
    ∀ e∈sevenSix5OrdLeaf3Rows,validMaskRow (range 64) sevenSix5Moves sevenSix5OrdLeaf3Yes sevenSix5OrdLeaf3No e.1=true := by decide
private theorem sevenSix5OrdLeaf3Offset : maskCertificateOffset sevenSix5OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix5OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix5OrdLeaf3Rows a=(1:ℤ)*sevenSix5OrdScore a := by decide
private theorem sevenSix5_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix5Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix5OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix5_full_move
    rw [sevenSix5_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix5Moves sevenSix5OrdLeaf0Yes sevenSix5OrdLeaf0No
      sevenSix5OrdScore sevenSix5OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix5OrdLeaf0Valid (by decide) sevenSix5OrdLeaf0Offset sevenSix5OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix5OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix5OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix5Moves sevenSix5OrdLeaf1Yes sevenSix5OrdLeaf1No
        sevenSix5OrdScore sevenSix5OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix5OrdLeaf1Valid (by decide) sevenSix5OrdLeaf1Offset sevenSix5OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix5OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix5OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix5Moves sevenSix5OrdLeaf2Yes sevenSix5OrdLeaf2No
          sevenSix5OrdScore sevenSix5OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix5OrdLeaf2Valid (by decide) sevenSix5OrdLeaf2Offset sevenSix5OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix5OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix5OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix5Moves sevenSix5OrdLeaf3Yes sevenSix5OrdLeaf3No
          sevenSix5OrdScore sevenSix5OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix5OrdLeaf3Valid (by decide) sevenSix5OrdLeaf3Offset sevenSix5OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix5OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix5OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix5IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix5Weights (decodeSubset 6 a)
private def sevenSix5IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix5IntLeaf0No : Finset ℕ := ∅
private def sevenSix5IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,34),(.stable 0 23,25),(.stable 0 27,25),(.stable 0 29,25),(.stable 0 31,77),
  (.stable 0 39,25),(.stable 0 43,25),(.stable 0 46,25),(.stable 0 47,77),(.stable 0 55,66),
  (.stable 0 59,66),(.stable 16 46,35),(.stable 32 29,13),(.stable 33 29,4),(.stable 36 29,21),
  (.join 1 50,16),(.join 6 24,25),(.join 6 48,1),(.join 8 50,2),(.join 9 56,5),
  (.join 10 48,7),(.join 12 33,25),(.join 12 48,1),(.join 13 56,4),(.join 14 48,4),
  (.join 18 40,1),(.join 20 34,8),(.join 20 41,11),(.join 20 49,5),(.join 21 48,11),
  (.join 22 40,11),(.join 24 37,2),(.join 25 32,11),(.join 26 44,5),(.join 26 48,6),
  (.join 28 32,11),(.join 33 60,2),(.join 34 52,7),(.join 37 56,9),(.join 42 52,11),
  (.join 44 48,6),(.present 0,448),(.upper 1,16),(.upper 2,32),(.upper 3,26),
  (.upper 4,32),(.upper 5,26),(.upper 7,4),(.upper 8,30),(.upper 9,21),
  (.upper 10,19),(.upper 11,4),(.upper 17,31),(.upper 18,30),(.upper 19,11),
  (.upper 20,7),(.upper 24,4),(.upper 34,16),(.upper 35,11),(.upper 36,10),
  (.upper 38,11),(.upper 40,19),(.upper 49,13),(.present 63,132)
}
private theorem sevenSix5IntLeaf0Valid :
    ∀ e∈sevenSix5IntLeaf0Rows,validMaskRow (range 64) sevenSix5Moves sevenSix5IntLeaf0Yes sevenSix5IntLeaf0No e.1=true := by decide
private theorem sevenSix5IntLeaf0Offset : maskCertificateOffset sevenSix5IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix5IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix5IntLeaf0Rows a=(1:ℤ)*sevenSix5IntScore a := by decide
private def sevenSix5IntLeaf1Yes : Finset ℕ := {63}
private def sevenSix5IntLeaf1No : Finset ℕ := {0}
private def sevenSix5IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 43,25),(.stable 2 15,30),(.stable 3 23,10),(.stable 4 23,15),(.stable 4 27,2),
  (.stable 4 46,15),(.stable 5 27,26),(.stable 6 39,14),(.stable 7 55,4),(.stable 8 23,21),
  (.stable 9 23,19),(.stable 10 27,25),(.stable 11 15,4),(.stable 12 46,10),(.stable 13 29,4),
  (.stable 16 43,25),(.stable 17 29,15),(.stable 18 39,28),(.stable 19 43,11),(.stable 20 39,22),
  (.stable 20 46,8),(.stable 21 29,4),(.stable 24 46,31),(.stable 25 15,9),(.stable 25 29,2),
  (.stable 26 46,11),(.stable 28 46,6),(.stable 32 15,35),(.stable 33 29,18),(.stable 34 15,31),
  (.stable 35 39,11),(.stable 36 29,22),(.stable 38 23,11),(.stable 40 15,11),(.stable 41 29,8),
  (.stable 42 27,4),(.stable 48 27,8),(.stable 49 27,18),(.stable 52 46,9),(.stable 56 29,18),
  (.join 1 44,7),(.join 2 28,2),(.join 3 50,16),(.join 6 48,12),(.join 8 22,11),
  (.join 9 36,7),(.join 10 50,1),(.join 12 48,16),(.join 14 16,4),(.join 16 42,6),
  (.join 17 40,16),(.join 18 28,2),(.join 21 37,7),(.join 33 44,4),(.join 33 52,9),
  (.join 36 41,2),(.join 37 40,4),(.join 42 50,1),(.absent 0,22),(.upper 18,1),
  (.upper 20,1),(.upper 28,1),(.lower 30,6),(.upper 41,1),(.lower 45,1),
  (.lower 54,4),(.lower 55,1),(.lower 58,8),(.lower 62,1),(.present 63,132)
}
private theorem sevenSix5IntLeaf1Valid :
    ∀ e∈sevenSix5IntLeaf1Rows,validMaskRow (range 64) sevenSix5Moves sevenSix5IntLeaf1Yes sevenSix5IntLeaf1No e.1=true := by decide
private theorem sevenSix5IntLeaf1Offset : maskCertificateOffset sevenSix5IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix5IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix5IntLeaf1Rows a=(1:ℤ)*sevenSix5IntScore a := by decide
private theorem sevenSix5_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix5Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix5IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix5_full_move
    rw [sevenSix5_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix5Moves sevenSix5IntLeaf0Yes sevenSix5IntLeaf0No
      sevenSix5IntScore sevenSix5IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix5IntLeaf0Valid (by decide) sevenSix5IntLeaf0Offset sevenSix5IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix5IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix5IntLeaf0No,notMem_empty] at ha
  ·
    refine linear_mask_certificate (range 64) S sevenSix5Moves sevenSix5IntLeaf1Yes sevenSix5IntLeaf1No
      sevenSix5IntScore sevenSix5IntLeaf1Rows 1 sub cl stable ?_ ?_
      sevenSix5IntLeaf1Valid (by decide) sevenSix5IntLeaf1Offset sevenSix5IntLeaf1Coeff
    · intro a ha
      simp only [sevenSix5IntLeaf1Yes,mem_singleton] at ha
      subst a; exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix5IntLeaf1No,mem_singleton] at ha
      subst a; exact h_0 aS

theorem sevenOnSixCase5_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 5),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix5Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix5Weights A) := by
  rw [sevenSix5_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix5Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix5Seeds one A a
    rw [sevenSix5_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix5Moves (maskWeightedIntrinsic sevenSix5Weights)
      sevenSix5_moves_bound sevenSix5_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix5Moves (maskWeightedOrdinary sevenSix5Weights)
      sevenSix5_moves_bound sevenSix5_ord_mask_law J cl stable⟩

def sevenSix6Weights (i : Fin 6) : ℕ := if i.val=0 then 4 else if i.val=1 then 4 else if i.val=2 then 4 else if i.val=3 then 3 else if i.val=4 then 3 else 3
private def sevenSix6Moves : Finset ℕ := {0,15,23,27,29,31,39,43,47,54,55,59,63}
private def sevenSix6Seeds : Finset (Finset (Fin 6)) :=
  ({54,29,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix6_moves_generated :
    generatedFamily sevenSix6Seeds=sevenSix6Moves.image (decodeSubset 6) := by decide
private theorem sevenSix6_moves_bound : ∀ t∈sevenSix6Moves,t<2^6 := by decide
private theorem sevenSix6_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix6_full_move : (63:ℕ)∈sevenSix6Moves := by decide
private theorem sevenSix6_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 6)=sevenSix6Seeds := by decide

private def sevenSix6OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix6Weights (decodeSubset 6 a)
private def sevenSix6OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix6OrdLeaf0No : Finset ℕ := ∅
private def sevenSix6OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,9),(.stable 0 23,9),(.stable 0 27,7),(.stable 0 29,7),(.stable 0 31,15),
  (.stable 0 39,9),(.stable 0 43,7),(.stable 0 47,15),(.stable 0 54,7),(.stable 0 55,15),
  (.stable 0 59,13),(.stable 8 54,13),(.stable 32 29,13),(.join 1 4,2),(.join 1 6,3),
  (.join 1 12,1),(.join 1 18,1),(.join 1 20,1),(.join 2 4,3),(.join 2 9,1),
  (.join 2 12,1),(.join 2 56,3),(.join 3 48,5),(.join 4 34,4),(.join 5 40,6),
  (.join 5 52,1),(.join 6 24,2),(.join 6 40,3),(.join 8 38,2),(.join 10 20,4),
  (.join 10 38,1),(.join 12 18,1),(.join 12 48,4),(.join 17 34,2),(.join 17 36,5),
  (.join 18 20,1),(.join 20 49,1),(.join 24 33,5),(.join 24 50,1),(.join 26 32,1),
  (.join 28 32,1),(.join 33 34,1),(.join 33 36,1),(.join 36 41,1),(.join 42 44,1),
  (.present 0,92),(.upper 1,5),(.upper 2,5),(.upper 4,4),(.upper 9,6),
  (.upper 10,2),(.upper 16,15),(.upper 18,4),(.upper 24,1),(.upper 25,1),
  (.present 63,21)
}
private theorem sevenSix6OrdLeaf0Valid :
    ∀ e∈sevenSix6OrdLeaf0Rows,validMaskRow (range 64) sevenSix6Moves sevenSix6OrdLeaf0Yes sevenSix6OrdLeaf0No e.1=true := by decide
private theorem sevenSix6OrdLeaf0Offset : maskCertificateOffset sevenSix6OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix6OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix6OrdLeaf0Rows a=(1:ℤ)*sevenSix6OrdScore a := by decide
private def sevenSix6OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix6OrdLeaf1No : Finset ℕ := {0}
private def sevenSix6OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,9),(.stable 1 23,9),(.stable 1 27,7),(.stable 1 29,7),(.stable 1 31,15),
  (.stable 1 39,9),(.stable 1 43,7),(.stable 1 47,15),(.stable 1 54,15),(.stable 1 59,13),
  (.stable 2 54,7),(.stable 24 54,12),(.stable 32 29,4),(.stable 40 54,1),(.stable 48 29,9),
  (.join 1 6,3),(.join 1 12,1),(.join 1 50,1),(.join 2 4,3),(.join 2 9,1),
  (.join 2 16,1),(.join 2 33,1),(.join 3 16,1),(.join 4 10,3),(.join 4 34,1),
  (.join 4 49,1),(.join 5 32,5),(.join 6 32,3),(.join 6 40,2),(.join 8 16,6),
  (.join 8 38,3),(.join 9 36,6),(.join 10 28,1),(.join 10 56,3),(.join 12 18,5),
  (.join 12 26,1),(.join 14 32,2),(.join 16 37,5),(.join 16 41,1),(.join 17 20,1),
  (.join 17 34,6),(.join 18 20,1),(.join 18 40,1),(.join 18 42,1),(.join 20 40,5),
  (.join 24 33,3),(.join 25 32,1),(.join 33 36,1),(.join 33 44,1),(.join 33 52,1),
  (.absent 0,21),(.present 1,98),(.upper 3,4),(.upper 4,5),(.upper 8,6),
  (.upper 16,1),(.present 63,21)
}
private theorem sevenSix6OrdLeaf1Valid :
    ∀ e∈sevenSix6OrdLeaf1Rows,validMaskRow (range 64) sevenSix6Moves sevenSix6OrdLeaf1Yes sevenSix6OrdLeaf1No e.1=true := by decide
private theorem sevenSix6OrdLeaf1Offset : maskCertificateOffset sevenSix6OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix6OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix6OrdLeaf1Rows a=(1:ℤ)*sevenSix6OrdScore a := by decide
private def sevenSix6OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix6OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix6OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,9),(.stable 2 23,9),(.stable 2 27,7),(.stable 2 29,15),(.stable 2 39,9),
  (.stable 2 43,7),(.stable 2 47,15),(.stable 2 54,7),(.stable 2 55,15),(.stable 2 59,13),
  (.stable 4 29,4),(.stable 8 54,13),(.stable 24 29,3),(.stable 32 29,4),(.stable 48 29,9),
  (.join 2 4,1),(.join 2 5,3),(.join 2 20,1),(.join 3 16,1),(.join 3 32,3),
  (.join 3 34,1),(.join 4 34,1),(.join 4 41,6),(.join 4 49,1),(.join 5 32,1),
  (.join 5 40,1),(.join 6 40,6),(.join 8 52,1),(.join 9 10,1),(.join 9 12,1),
  (.join 9 32,5),(.join 10 12,2),(.join 10 20,4),(.join 12 18,3),(.join 14 32,1),
  (.join 16 35,3),(.join 16 42,1),(.join 17 20,1),(.join 17 34,2),(.join 17 36,4),
  (.join 18 33,1),(.join 20 33,1),(.join 24 33,3),(.join 24 36,3),(.join 25 40,2),
  (.join 26 32,1),(.join 28 44,1),(.join 33 50,1),(.join 34 56,3),(.absent 0,21),
  (.absent 1,13),(.present 2,98),(.upper 8,1),(.upper 12,1),(.upper 16,10),
  (.upper 18,3),(.lower 25,1),(.upper 33,1),(.lower 53,1),(.present 63,21)
}
private theorem sevenSix6OrdLeaf2Valid :
    ∀ e∈sevenSix6OrdLeaf2Rows,validMaskRow (range 64) sevenSix6Moves sevenSix6OrdLeaf2Yes sevenSix6OrdLeaf2No e.1=true := by decide
private theorem sevenSix6OrdLeaf2Offset : maskCertificateOffset sevenSix6OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix6OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix6OrdLeaf2Rows a=(1:ℤ)*sevenSix6OrdScore a := by decide
private def sevenSix6OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix6OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix6OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 54,5),(.stable 4 15,9),(.stable 4 23,3),(.stable 5 23,5),(.stable 6 23,1),
  (.stable 6 39,4),(.stable 8 27,6),(.stable 8 43,7),(.stable 9 27,1),(.stable 10 39,5),
  (.stable 12 29,6),(.stable 16 15,14),(.stable 16 54,1),(.stable 17 39,6),(.stable 18 39,3),
  (.stable 18 43,3),(.stable 20 29,1),(.stable 20 54,2),(.stable 24 43,1),(.stable 24 54,8),
  (.stable 25 15,1),(.stable 26 54,1),(.stable 32 15,6),(.stable 32 29,10),(.stable 33 29,4),
  (.stable 33 39,2),(.stable 34 39,2),(.stable 34 54,4),(.stable 40 15,4),(.stable 42 54,1),
  (.stable 48 27,9),(.stable 52 23,1),(.stable 56 54,2),(.join 4 9,1),(.join 8 49,1),
  (.join 8 50,1),(.join 9 10,1),(.join 9 36,4),(.join 10 12,1),(.join 17 18,1),
  (.join 20 40,4),(.join 28 40,1),(.join 33 36,1),(.join 34 36,1),(.join 36 41,1),
  (.absent 0,21),(.absent 1,13),(.absent 2,13),(.lower 7,3),(.lower 21,1),
  (.lower 22,1),(.lower 30,7),(.lower 32,1),(.lower 35,1),(.lower 39,1),
  (.upper 44,1),(.lower 45,2),(.lower 46,7),(.lower 51,7),(.lower 53,7),
  (.upper 56,1),(.lower 57,4),(.lower 58,4),(.upper 61,1),(.lower 62,1),
  (.present 63,21)
}
private theorem sevenSix6OrdLeaf3Valid :
    ∀ e∈sevenSix6OrdLeaf3Rows,validMaskRow (range 64) sevenSix6Moves sevenSix6OrdLeaf3Yes sevenSix6OrdLeaf3No e.1=true := by decide
private theorem sevenSix6OrdLeaf3Offset : maskCertificateOffset sevenSix6OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix6OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix6OrdLeaf3Rows a=(1:ℤ)*sevenSix6OrdScore a := by decide
private theorem sevenSix6_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix6Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix6OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix6_full_move
    rw [sevenSix6_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix6Moves sevenSix6OrdLeaf0Yes sevenSix6OrdLeaf0No
      sevenSix6OrdScore sevenSix6OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix6OrdLeaf0Valid (by decide) sevenSix6OrdLeaf0Offset sevenSix6OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix6OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix6OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix6Moves sevenSix6OrdLeaf1Yes sevenSix6OrdLeaf1No
        sevenSix6OrdScore sevenSix6OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix6OrdLeaf1Valid (by decide) sevenSix6OrdLeaf1Offset sevenSix6OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix6OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix6OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix6Moves sevenSix6OrdLeaf2Yes sevenSix6OrdLeaf2No
          sevenSix6OrdScore sevenSix6OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix6OrdLeaf2Valid (by decide) sevenSix6OrdLeaf2Offset sevenSix6OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix6OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix6OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix6Moves sevenSix6OrdLeaf3Yes sevenSix6OrdLeaf3No
          sevenSix6OrdScore sevenSix6OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix6OrdLeaf3Valid (by decide) sevenSix6OrdLeaf3Offset sevenSix6OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix6OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix6OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix6IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix6Weights (decodeSubset 6 a)
private def sevenSix6IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix6IntLeaf0No : Finset ℕ := ∅
private def sevenSix6IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,30),(.stable 0 23,30),(.stable 0 27,21),(.stable 0 29,21),(.stable 0 31,72),
  (.stable 0 39,30),(.stable 0 43,21),(.stable 0 47,72),(.stable 0 54,21),(.stable 0 55,72),
  (.stable 0 59,61),(.stable 8 54,33),(.stable 32 29,14),(.stable 40 29,26),(.join 1 50,14),
  (.join 2 4,3),(.join 6 24,21),(.join 6 40,5),(.join 9 36,12),(.join 10 36,16),
  (.join 10 56,12),(.join 12 33,9),(.join 12 48,12),(.join 13 48,7),(.join 20 33,7),
  (.join 20 37,7),(.join 21 32,7),(.join 25 32,12),(.join 26 44,14),(.join 28 33,12),
  (.join 28 41,2),(.join 34 49,7),(.join 42 52,14),(.present 0,430),(.upper 1,16),
  (.upper 2,27),(.upper 3,23),(.upper 4,27),(.upper 5,23),(.upper 9,16),
  (.upper 11,7),(.upper 12,7),(.upper 14,7),(.upper 16,33),(.upper 17,28),
  (.upper 18,28),(.upper 19,7),(.upper 20,14),(.upper 22,7),(.upper 24,12),
  (.upper 25,2),(.upper 34,21),(.upper 35,7),(.upper 38,7),(.upper 40,2),
  (.upper 41,12),(.upper 48,14),(.upper 49,7),(.upper 56,9),(.present 63,126)
}
private theorem sevenSix6IntLeaf0Valid :
    ∀ e∈sevenSix6IntLeaf0Rows,validMaskRow (range 64) sevenSix6Moves sevenSix6IntLeaf0Yes sevenSix6IntLeaf0No e.1=true := by decide
private theorem sevenSix6IntLeaf0Offset : maskCertificateOffset sevenSix6IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix6IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix6IntLeaf0Rows a=(1:ℤ)*sevenSix6IntScore a := by decide
private def sevenSix6IntLeaf1Yes : Finset ℕ := {63}
private def sevenSix6IntLeaf1No : Finset ℕ := {0}
private def sevenSix6IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,9),(.stable 1 43,21),(.stable 2 15,21),(.stable 2 23,9),(.stable 3 23,13),
  (.stable 4 23,8),(.stable 4 27,20),(.stable 4 39,2),(.stable 5 39,21),(.stable 6 39,7),
  (.stable 6 54,16),(.stable 8 23,24),(.stable 9 23,28),(.stable 10 27,3),(.stable 10 54,5),
  (.stable 11 59,7),(.stable 12 54,19),(.stable 16 39,25),(.stable 17 27,18),(.stable 17 29,7),
  (.stable 18 39,28),(.stable 19 43,7),(.stable 20 39,7),(.stable 21 39,7),(.stable 22 54,5),
  (.stable 24 43,4),(.stable 24 54,29),(.stable 25 29,14),(.stable 32 15,33),(.stable 33 27,7),
  (.stable 34 15,28),(.stable 35 27,7),(.stable 36 29,23),(.stable 40 15,11),(.stable 40 27,8),
  (.stable 42 54,8),(.stable 48 29,24),(.stable 49 23,5),(.stable 52 29,14),(.stable 56 27,21),
  (.join 3 50,10),(.join 5 40,2),(.join 8 22,2),(.join 8 37,7),(.join 10 38,7),
  (.join 10 44,13),(.join 12 48,9),(.join 13 40,7),(.join 14 16,7),(.join 16 44,1),
  (.join 17 40,3),(.join 20 33,21),(.join 26 28,12),(.join 26 42,2),(.join 28 40,2),
  (.join 36 41,5),(.join 41 49,9),(.join 42 50,4),(.absent 0,21),(.lower 46,1),
  (.lower 51,11),(.lower 58,6),(.present 63,126)
}
private theorem sevenSix6IntLeaf1Valid :
    ∀ e∈sevenSix6IntLeaf1Rows,validMaskRow (range 64) sevenSix6Moves sevenSix6IntLeaf1Yes sevenSix6IntLeaf1No e.1=true := by decide
private theorem sevenSix6IntLeaf1Offset : maskCertificateOffset sevenSix6IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix6IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix6IntLeaf1Rows a=(1:ℤ)*sevenSix6IntScore a := by decide
private theorem sevenSix6_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix6Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix6IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix6_full_move
    rw [sevenSix6_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix6Moves sevenSix6IntLeaf0Yes sevenSix6IntLeaf0No
      sevenSix6IntScore sevenSix6IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix6IntLeaf0Valid (by decide) sevenSix6IntLeaf0Offset sevenSix6IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix6IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix6IntLeaf0No,notMem_empty] at ha
  ·
    refine linear_mask_certificate (range 64) S sevenSix6Moves sevenSix6IntLeaf1Yes sevenSix6IntLeaf1No
      sevenSix6IntScore sevenSix6IntLeaf1Rows 1 sub cl stable ?_ ?_
      sevenSix6IntLeaf1Valid (by decide) sevenSix6IntLeaf1Offset sevenSix6IntLeaf1Coeff
    · intro a ha
      simp only [sevenSix6IntLeaf1Yes,mem_singleton] at ha
      subst a; exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix6IntLeaf1No,mem_singleton] at ha
      subst a; exact h_0 aS

theorem sevenOnSixCase6_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 6),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix6Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix6Weights A) := by
  rw [sevenSix6_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix6Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix6Seeds one A a
    rw [sevenSix6_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix6Moves (maskWeightedIntrinsic sevenSix6Weights)
      sevenSix6_moves_bound sevenSix6_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix6Moves (maskWeightedOrdinary sevenSix6Weights)
      sevenSix6_moves_bound sevenSix6_ord_mask_law J cl stable⟩

def sevenSix7Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix7Moves : Finset ℕ := {0,15,23,27,29,31,39,43,47,55,59,60,61,63}
private def sevenSix7Seeds : Finset (Finset (Fin 6)) :=
  ({60,29,43,27,39,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix7_moves_generated :
    generatedFamily sevenSix7Seeds=sevenSix7Moves.image (decodeSubset 6) := by decide
private theorem sevenSix7_moves_bound : ∀ t∈sevenSix7Moves,t<2^6 := by decide
private theorem sevenSix7_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix7_full_move : (63:ℕ)∈sevenSix7Moves := by decide
private theorem sevenSix7_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 7)=sevenSix7Seeds := by decide

private def sevenSix7OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix7Weights (decodeSubset 6 a)
private def sevenSix7OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix7OrdLeaf0No : Finset ℕ := ∅
private def sevenSix7OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 29,2),(.stable 0 31,4),
  (.stable 0 39,2),(.stable 0 43,2),(.stable 0 47,4),(.stable 0 55,4),(.stable 0 59,4),
  (.stable 0 60,2),(.stable 0 61,4),(.stable 2 60,4),(.join 3 49,2),(.join 4 50,2),
  (.join 5 48,2),(.join 6 32,2),(.join 8 38,2),(.join 9 36,2),(.join 10 20,2),
  (.join 16 34,2),(.join 17 32,2),(.join 18 40,2),(.join 24 33,2),(.present 0,28),
  (.upper 1,4),(.upper 4,2),(.upper 8,2),(.upper 12,2),(.upper 16,2),
  (.present 63,6)
}
private theorem sevenSix7OrdLeaf0Valid :
    ∀ e∈sevenSix7OrdLeaf0Rows,validMaskRow (range 64) sevenSix7Moves sevenSix7OrdLeaf0Yes sevenSix7OrdLeaf0No e.1=true := by decide
private theorem sevenSix7OrdLeaf0Offset : maskCertificateOffset sevenSix7OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix7OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix7OrdLeaf0Rows a=(1:ℤ)*sevenSix7OrdScore a := by decide
private def sevenSix7OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix7OrdLeaf1No : Finset ℕ := {0}
private def sevenSix7OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 29,2),(.stable 1 31,4),
  (.stable 1 39,2),(.stable 1 43,2),(.stable 1 47,4),(.stable 1 55,4),(.stable 1 59,4),
  (.stable 1 60,4),(.stable 2 60,4),(.stable 4 60,2),(.join 3 16,2),(.join 4 34,2),
  (.join 5 40,2),(.join 6 16,2),(.join 8 38,2),(.join 10 48,2),(.join 12 18,2),
  (.join 17 36,2),(.join 19 32,2),(.join 22 32,2),(.join 24 33,2),(.absent 0,6),
  (.present 1,28),(.upper 8,2),(.upper 9,2),(.upper 20,2),(.present 63,6)
}
private theorem sevenSix7OrdLeaf1Valid :
    ∀ e∈sevenSix7OrdLeaf1Rows,validMaskRow (range 64) sevenSix7Moves sevenSix7OrdLeaf1Yes sevenSix7OrdLeaf1No e.1=true := by decide
private theorem sevenSix7OrdLeaf1Offset : maskCertificateOffset sevenSix7OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix7OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix7OrdLeaf1Rows a=(1:ℤ)*sevenSix7OrdScore a := by decide
private def sevenSix7OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix7OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix7OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 27,2),(.stable 4 29,2),(.stable 4 61,2),
  (.stable 5 39,2),(.stable 6 43,2),(.stable 8 39,2),(.stable 8 60,2),(.stable 10 60,2),
  (.stable 16 15,4),(.stable 20 39,2),(.stable 24 61,2),(.stable 32 23,2),(.stable 32 27,2),
  (.stable 33 27,2),(.stable 34 60,2),(.stable 40 43,2),(.join 9 48,2),(.join 12 18,2),
  (.join 17 36,2),(.absent 0,6),(.absent 1,4),(.lower 45,2),(.lower 46,2),
  (.lower 51,2),(.lower 54,2),(.lower 58,2),(.present 63,6)
}
private theorem sevenSix7OrdLeaf2Valid :
    ∀ e∈sevenSix7OrdLeaf2Rows,validMaskRow (range 64) sevenSix7Moves sevenSix7OrdLeaf2Yes sevenSix7OrdLeaf2No e.1=true := by decide
private theorem sevenSix7OrdLeaf2Offset : maskCertificateOffset sevenSix7OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix7OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix7OrdLeaf2Rows a=(1:ℤ)*sevenSix7OrdScore a := by decide
private theorem sevenSix7_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix7Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix7OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix7_full_move
    rw [sevenSix7_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix7Moves sevenSix7OrdLeaf0Yes sevenSix7OrdLeaf0No
      sevenSix7OrdScore sevenSix7OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix7OrdLeaf0Valid (by decide) sevenSix7OrdLeaf0Offset sevenSix7OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix7OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix7OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix7Moves sevenSix7OrdLeaf1Yes sevenSix7OrdLeaf1No
        sevenSix7OrdScore sevenSix7OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix7OrdLeaf1Valid (by decide) sevenSix7OrdLeaf1Offset sevenSix7OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix7OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix7OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix7Moves sevenSix7OrdLeaf2Yes sevenSix7OrdLeaf2No
        sevenSix7OrdScore sevenSix7OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix7OrdLeaf2Valid (by decide) sevenSix7OrdLeaf2Offset sevenSix7OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix7OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix7OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix7IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix7Weights (decodeSubset 6 a)
private def sevenSix7IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix7IntLeaf0No : Finset ℕ := ∅
private def sevenSix7IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 29,6),(.stable 0 31,19),
  (.stable 0 39,6),(.stable 0 43,6),(.stable 0 47,19),(.stable 0 55,19),(.stable 0 59,19),
  (.stable 0 60,6),(.stable 0 61,19),(.stable 2 60,2),(.stable 18 60,8),(.stable 34 60,3),
  (.join 2 33,2),(.join 2 48,1),(.join 3 32,1),(.join 4 49,3),(.join 4 50,3),
  (.join 6 24,3),(.join 8 37,3),(.join 10 44,3),(.join 12 33,3),(.join 14 32,3),
  (.join 16 35,6),(.join 16 41,3),(.join 20 26,3),(.join 21 48,3),(.join 22 32,3),
  (.join 24 34,5),(.join 28 38,3),(.join 33 56,3),(.join 40 50,1),(.join 42 52,3),
  (.present 0,131),(.upper 1,9),(.upper 2,4),(.upper 3,7),(.upper 4,3),
  (.upper 5,8),(.upper 6,5),(.upper 7,3),(.upper 8,6),(.upper 9,8),
  (.upper 10,5),(.upper 11,3),(.upper 12,5),(.upper 13,3),(.upper 17,8),
  (.upper 19,3),(.upper 20,5),(.upper 25,3),(.upper 32,2),(.upper 36,8),
  (.upper 40,7),(.upper 48,4),(.present 63,36)
}
private theorem sevenSix7IntLeaf0Valid :
    ∀ e∈sevenSix7IntLeaf0Rows,validMaskRow (range 64) sevenSix7Moves sevenSix7IntLeaf0Yes sevenSix7IntLeaf0No e.1=true := by decide
private theorem sevenSix7IntLeaf0Offset : maskCertificateOffset sevenSix7IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix7IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix7IntLeaf0Rows a=(1:ℤ)*sevenSix7IntScore a := by decide
private def sevenSix7IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix7IntLeaf1No : Finset ℕ := {0}
private def sevenSix7IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 29,6),(.stable 1 31,19),
  (.stable 1 39,6),(.stable 1 43,6),(.stable 1 47,19),(.stable 1 55,19),(.stable 1 59,19),
  (.stable 1 60,19),(.stable 2 60,4),(.stable 10 60,7),(.stable 50 60,2),(.join 2 44,3),
  (.join 4 26,3),(.join 5 41,6),(.join 6 40,3),(.join 8 22,3),(.join 8 32,2),
  (.join 9 32,3),(.join 10 56,1),(.join 14 48,2),(.join 14 50,1),(.join 17 34,6),
  (.join 17 40,1),(.join 18 36,6),(.join 20 40,6),(.join 24 34,2),(.join 24 38,3),
  (.join 25 33,3),(.join 33 52,3),(.join 33 56,2),(.join 37 48,3),(.join 42 48,3),
  (.absent 0,6),(.present 1,122),(.upper 2,2),(.upper 3,8),(.upper 4,6),
  (.upper 5,2),(.upper 6,5),(.upper 7,3),(.upper 8,4),(.upper 9,5),
  (.upper 11,3),(.upper 12,8),(.upper 13,3),(.upper 16,9),(.upper 17,1),
  (.upper 18,2),(.upper 19,3),(.upper 20,2),(.upper 21,3),(.upper 24,3),
  (.upper 28,3),(.upper 32,4),(.upper 35,3),(.upper 36,2),(.upper 49,3),
  (.present 63,36)
}
private theorem sevenSix7IntLeaf1Valid :
    ∀ e∈sevenSix7IntLeaf1Rows,validMaskRow (range 64) sevenSix7Moves sevenSix7IntLeaf1Yes sevenSix7IntLeaf1No e.1=true := by decide
private theorem sevenSix7IntLeaf1Offset : maskCertificateOffset sevenSix7IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix7IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix7IntLeaf1Rows a=(1:ℤ)*sevenSix7IntScore a := by decide
private def sevenSix7IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix7IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix7IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 43,6),(.stable 3 29,5),(.stable 3 39,3),(.stable 4 15,6),(.stable 4 27,1),
  (.stable 4 61,2),(.stable 5 27,8),(.stable 6 55,4),(.stable 7 55,3),(.stable 8 61,6),
  (.stable 9 23,5),(.stable 9 29,3),(.stable 10 60,2),(.stable 11 59,3),(.stable 12 39,3),
  (.stable 13 29,3),(.stable 14 60,3),(.stable 16 39,3),(.stable 17 27,6),(.stable 18 60,3),
  (.stable 19 23,2),(.stable 20 39,8),(.stable 21 23,2),(.stable 22 23,2),(.stable 24 61,8),
  (.stable 25 43,3),(.stable 26 43,2),(.stable 28 61,3),(.stable 32 15,8),(.stable 33 15,5),
  (.stable 33 39,3),(.stable 34 60,8),(.stable 36 15,3),(.stable 40 27,5),(.stable 41 27,3),
  (.stable 42 60,3),(.stable 44 60,3),(.stable 49 27,3),(.stable 56 60,3),(.join 2 52,3),
  (.join 6 26,1),(.join 6 48,3),(.join 8 50,3),(.join 10 36,3),(.join 10 48,3),
  (.join 12 18,5),(.join 16 35,3),(.join 16 37,3),(.join 17 36,2),(.join 19 48,2),
  (.join 21 32,1),(.join 38 40,3),(.absent 0,6),(.absent 1,9),(.lower 19,1),
  (.upper 22,1),(.lower 45,6),(.lower 51,1),(.lower 55,1),(.lower 57,6),
  (.present 63,36)
}
private theorem sevenSix7IntLeaf2Valid :
    ∀ e∈sevenSix7IntLeaf2Rows,validMaskRow (range 64) sevenSix7Moves sevenSix7IntLeaf2Yes sevenSix7IntLeaf2No e.1=true := by decide
private theorem sevenSix7IntLeaf2Offset : maskCertificateOffset sevenSix7IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix7IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix7IntLeaf2Rows a=(1:ℤ)*sevenSix7IntScore a := by decide
private theorem sevenSix7_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix7Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix7IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix7_full_move
    rw [sevenSix7_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix7Moves sevenSix7IntLeaf0Yes sevenSix7IntLeaf0No
      sevenSix7IntScore sevenSix7IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix7IntLeaf0Valid (by decide) sevenSix7IntLeaf0Offset sevenSix7IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix7IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix7IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix7Moves sevenSix7IntLeaf1Yes sevenSix7IntLeaf1No
        sevenSix7IntScore sevenSix7IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix7IntLeaf1Valid (by decide) sevenSix7IntLeaf1Offset sevenSix7IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix7IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix7IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix7Moves sevenSix7IntLeaf2Yes sevenSix7IntLeaf2No
        sevenSix7IntScore sevenSix7IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix7IntLeaf2Valid (by decide) sevenSix7IntLeaf2Offset sevenSix7IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix7IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix7IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase7_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 7),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix7Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix7Weights A) := by
  rw [sevenSix7_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix7Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix7Seeds one A a
    rw [sevenSix7_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix7Moves (maskWeightedIntrinsic sevenSix7Weights)
      sevenSix7_moves_bound sevenSix7_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix7Moves (maskWeightedOrdinary sevenSix7Weights)
      sevenSix7_moves_bound sevenSix7_ord_mask_law J cl stable⟩

#print axioms sevenOnSixCase4_law
#print axioms sevenOnSixCase5_law
#print axioms sevenOnSixCase6_law
#print axioms sevenOnSixCase7_law
end UnionClosedBoundary
