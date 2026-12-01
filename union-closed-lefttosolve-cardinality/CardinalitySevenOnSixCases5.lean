import CardinalityRankFourOrbitData
import CardinalityWeightedModuleTrace
import CardinalitySevenOnSixCases0

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def sevenSix20Weights (i : Fin 6) : ℕ := if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 2 else if i.val=3 then 2 else if i.val=4 then 2 else 1
private def sevenSix20Moves : Finset ℕ := {0,15,23,27,29,31,46,47,54,55,58,59,62,63}
private def sevenSix20Seeds : Finset (Finset (Fin 6)) :=
  ({58,54,46,29,27,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix20_moves_generated :
    generatedFamily sevenSix20Seeds=sevenSix20Moves.image (decodeSubset 6) := by decide
private theorem sevenSix20_moves_bound : ∀ t∈sevenSix20Moves,t<2^6 := by decide
private theorem sevenSix20_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix20_full_move : (63:ℕ)∈sevenSix20Moves := by decide
private theorem sevenSix20_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 20)=sevenSix20Seeds := by decide

private def sevenSix20OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix20Weights (decodeSubset 6 a)
private def sevenSix20OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix20OrdLeaf0No : Finset ℕ := ∅
private def sevenSix20OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,10),(.stable 0 23,10),(.stable 0 27,10),(.stable 0 29,10),(.stable 0 31,18),
  (.stable 0 46,6),(.stable 0 47,14),(.stable 0 54,6),(.stable 0 55,14),(.stable 0 58,6),
  (.stable 0 59,14),(.stable 0 62,14),(.stable 32 29,5),(.stable 36 29,7),(.stable 56 29,2),
  (.join 1 10,2),(.join 1 38,2),(.join 1 52,2),(.join 2 4,3),(.join 2 5,2),
  (.join 2 20,2),(.join 3 16,2),(.join 3 40,4),(.join 4 8,5),(.join 4 26,2),
  (.join 4 33,2),(.join 4 41,2),(.join 5 8,2),(.join 5 44,2),(.join 6 8,2),
  (.join 6 24,3),(.join 6 33,4),(.join 8 49,2),(.join 9 16,2),(.join 9 36,2),
  (.join 9 48,2),(.join 10 16,4),(.join 12 18,6),(.join 12 48,5),(.join 16 35,2),
  (.join 16 37,4),(.join 17 20,2),(.join 17 34,2),(.join 17 40,2),(.join 20 24,2),
  (.join 24 36,1),(.join 33 42,2),(.join 33 50,2),(.present 0,110),(.upper 1,8),
  (.upper 2,7),(.upper 8,3),(.upper 30,1),(.upper 32,13),(.upper 34,8),
  (.upper 40,4),(.upper 48,3),(.present 63,22)
}
private theorem sevenSix20OrdLeaf0Valid :
    ∀ e∈sevenSix20OrdLeaf0Rows,validMaskRow (range 64) sevenSix20Moves sevenSix20OrdLeaf0Yes sevenSix20OrdLeaf0No e.1=true := by decide
private theorem sevenSix20OrdLeaf0Offset : maskCertificateOffset sevenSix20OrdLeaf0Rows<(2:ℤ) := by decide
private theorem sevenSix20OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix20OrdLeaf0Rows a=(2:ℤ)*sevenSix20OrdScore a := by decide
private def sevenSix20OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix20OrdLeaf1No : Finset ℕ := {0}
private def sevenSix20OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,5),(.stable 1 23,5),(.stable 1 27,5),(.stable 1 29,5),(.stable 1 31,9),
  (.stable 1 46,7),(.stable 1 54,7),(.stable 1 58,7),(.stable 2 54,3),(.stable 2 58,1),
  (.stable 32 29,2),(.stable 32 62,7),(.stable 34 46,2),(.stable 40 58,2),(.stable 48 29,4),
  (.join 1 6,1),(.join 1 8,4),(.join 1 24,1),(.join 2 8,1),(.join 2 9,1),
  (.join 2 37,1),(.join 3 16,1),(.join 3 48,1),(.join 4 9,1),(.join 4 10,1),
  (.join 4 35,1),(.join 4 42,1),(.join 4 56,1),(.join 5 16,2),(.join 6 16,2),
  (.join 8 22,1),(.join 9 34,2),(.join 9 36,2),(.join 10 16,1),(.join 10 20,2),
  (.join 12 16,1),(.join 12 18,2),(.join 17 40,3),(.join 18 33,1),(.join 20 49,1),
  (.join 21 36,1),(.join 24 36,2),(.join 33 38,1),(.join 33 50,1),(.join 33 52,1),
  (.absent 0,11),(.present 1,49),(.upper 3,1),(.upper 4,2),(.upper 5,1),
  (.upper 8,1),(.upper 9,1),(.upper 33,1),(.upper 34,1),(.upper 41,1),
  (.lower 43,1),(.upper 44,1),(.lower 45,1),(.lower 61,1),(.present 63,11)
}
private theorem sevenSix20OrdLeaf1Valid :
    ∀ e∈sevenSix20OrdLeaf1Rows,validMaskRow (range 64) sevenSix20Moves sevenSix20OrdLeaf1Yes sevenSix20OrdLeaf1No e.1=true := by decide
private theorem sevenSix20OrdLeaf1Offset : maskCertificateOffset sevenSix20OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix20OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix20OrdLeaf1Rows a=(1:ℤ)*sevenSix20OrdScore a := by decide
private def sevenSix20OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix20OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix20OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,5),(.stable 2 23,5),(.stable 2 27,5),(.stable 2 29,9),(.stable 2 46,3),
  (.stable 2 47,7),(.stable 2 54,3),(.stable 2 55,7),(.stable 2 58,3),(.stable 2 59,7),
  (.stable 2 62,7),(.stable 4 29,2),(.stable 8 29,4),(.stable 32 29,7),(.join 2 37,1),
  (.join 3 4,1),(.join 3 8,1),(.join 3 16,1),(.join 3 40,1),(.join 4 8,2),
  (.join 4 24,2),(.join 5 44,1),(.join 5 48,2),(.join 6 16,1),(.join 6 33,1),
  (.join 9 48,3),(.join 10 16,2),(.join 10 20,1),(.join 12 18,3),(.join 12 33,2),
  (.join 16 35,1),(.join 17 20,1),(.join 17 34,1),(.join 17 50,1),(.join 20 49,1),
  (.join 24 36,2),(.join 33 38,1),(.join 33 42,1),(.join 34 41,1),(.join 36 56,1),
  (.absent 0,11),(.absent 1,7),(.present 2,55),(.lower 3,1),(.upper 6,1),
  (.lower 13,1),(.lower 14,1),(.upper 16,2),(.lower 24,1),(.lower 25,1),
  (.upper 26,1),(.upper 28,1),(.upper 29,1),(.lower 30,1),(.upper 32,2),
  (.upper 34,3),(.upper 36,2),(.upper 40,4),(.upper 52,1),(.present 63,11)
}
private theorem sevenSix20OrdLeaf2Valid :
    ∀ e∈sevenSix20OrdLeaf2Rows,validMaskRow (range 64) sevenSix20Moves sevenSix20OrdLeaf2Yes sevenSix20OrdLeaf2No e.1=true := by decide
private theorem sevenSix20OrdLeaf2Offset : maskCertificateOffset sevenSix20OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix20OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix20OrdLeaf2Rows a=(1:ℤ)*sevenSix20OrdScore a := by decide
private def sevenSix20OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix20OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix20OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 15,2),(.stable 3 23,1),(.stable 4 23,4),(.stable 4 27,1),(.stable 4 58,1),
  (.stable 5 27,3),(.stable 6 54,3),(.stable 8 23,3),(.stable 8 46,3),(.stable 9 29,2),
  (.stable 10 15,3),(.stable 12 23,2),(.stable 16 27,2),(.stable 16 29,2),(.stable 16 46,1),
  (.stable 17 27,3),(.stable 18 46,3),(.stable 20 29,1),(.stable 32 15,7),(.stable 32 23,2),
  (.stable 33 27,1),(.stable 34 23,4),(.stable 36 23,1),(.stable 36 29,4),(.stable 37 29,1),
  (.stable 38 58,1),(.stable 40 27,1),(.stable 40 58,2),(.stable 41 29,1),(.stable 42 54,1),
  (.stable 44 29,1),(.stable 48 27,5),(.stable 56 58,1),(.join 4 9,1),(.join 8 52,1),
  (.join 12 16,1),(.join 16 35,1),(.join 20 40,2),(.join 24 33,3),(.join 33 50,1),
  (.join 34 49,1),(.absent 0,11),(.absent 1,7),(.absent 2,7),(.lower 7,1),
  (.lower 11,1),(.lower 14,1),(.lower 19,1),(.lower 21,1),(.lower 22,1),
  (.lower 25,1),(.lower 26,1),(.lower 30,5),(.lower 39,3),(.lower 43,3),
  (.lower 45,3),(.lower 53,3),(.present 63,11)
}
private theorem sevenSix20OrdLeaf3Valid :
    ∀ e∈sevenSix20OrdLeaf3Rows,validMaskRow (range 64) sevenSix20Moves sevenSix20OrdLeaf3Yes sevenSix20OrdLeaf3No e.1=true := by decide
private theorem sevenSix20OrdLeaf3Offset : maskCertificateOffset sevenSix20OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix20OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix20OrdLeaf3Rows a=(1:ℤ)*sevenSix20OrdScore a := by decide
private theorem sevenSix20_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix20Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix20OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix20_full_move
    rw [sevenSix20_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix20Moves sevenSix20OrdLeaf0Yes sevenSix20OrdLeaf0No
      sevenSix20OrdScore sevenSix20OrdLeaf0Rows 2 sub cl stable ?_ ?_
      sevenSix20OrdLeaf0Valid (by decide) sevenSix20OrdLeaf0Offset sevenSix20OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix20OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix20OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix20Moves sevenSix20OrdLeaf1Yes sevenSix20OrdLeaf1No
        sevenSix20OrdScore sevenSix20OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix20OrdLeaf1Valid (by decide) sevenSix20OrdLeaf1Offset sevenSix20OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix20OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix20OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix20Moves sevenSix20OrdLeaf2Yes sevenSix20OrdLeaf2No
          sevenSix20OrdScore sevenSix20OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix20OrdLeaf2Valid (by decide) sevenSix20OrdLeaf2Offset sevenSix20OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix20OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix20OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix20Moves sevenSix20OrdLeaf3Yes sevenSix20OrdLeaf3No
          sevenSix20OrdScore sevenSix20OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix20OrdLeaf3Valid (by decide) sevenSix20OrdLeaf3Offset sevenSix20OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix20OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix20OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix20IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix20Weights (decodeSubset 6 a)
private def sevenSix20IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix20IntLeaf0No : Finset ℕ := ∅
private def sevenSix20IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,17),(.stable 0 23,17),(.stable 0 27,17),(.stable 0 29,17),(.stable 0 31,44),
  (.stable 0 46,8),(.stable 0 47,33),(.stable 0 54,8),(.stable 0 55,33),(.stable 0 58,8),
  (.stable 0 59,33),(.stable 0 62,33),(.stable 36 29,18),(.stable 56 29,9),(.join 1 38,8),
  (.join 1 50,8),(.join 2 28,2),(.join 3 40,8),(.join 5 48,8),(.join 8 52,8),
  (.join 9 52,1),(.join 10 20,13),(.join 12 49,4),(.join 14 26,2),(.join 17 44,1),
  (.join 24 41,8),(.join 33 44,8),(.present 0,257),(.upper 2,14),(.upper 3,5),
  (.upper 4,16),(.upper 5,5),(.upper 6,13),(.upper 7,2),(.upper 8,8),
  (.upper 9,12),(.upper 11,2),(.upper 12,9),(.upper 13,2),(.upper 16,16),
  (.upper 17,12),(.upper 18,13),(.upper 19,2),(.upper 21,2),(.upper 22,2),
  (.upper 24,5),(.upper 25,2),(.upper 32,19),(.upper 33,10),(.upper 34,18),
  (.upper 35,9),(.upper 37,9),(.upper 38,1),(.upper 40,10),(.upper 41,1),
  (.upper 42,9),(.upper 48,10),(.upper 49,5),(.upper 50,1),(.present 63,66)
}
private theorem sevenSix20IntLeaf0Valid :
    ∀ e∈sevenSix20IntLeaf0Rows,validMaskRow (range 64) sevenSix20Moves sevenSix20IntLeaf0Yes sevenSix20IntLeaf0No e.1=true := by decide
private theorem sevenSix20IntLeaf0Offset : maskCertificateOffset sevenSix20IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix20IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix20IntLeaf0Rows a=(1:ℤ)*sevenSix20IntScore a := by decide
private def sevenSix20IntLeaf1Yes : Finset ℕ := {63}
private def sevenSix20IntLeaf1No : Finset ℕ := {0}
private def sevenSix20IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,10),(.stable 2 15,7),(.stable 2 23,9),(.stable 3 23,8),(.stable 3 27,5),
  (.stable 4 27,14),(.stable 5 27,13),(.stable 6 27,13),(.stable 7 46,2),(.stable 8 23,4),
  (.stable 8 27,5),(.stable 9 27,7),(.stable 9 46,6),(.stable 11 58,2),(.stable 12 46,8),
  (.stable 12 54,1),(.stable 16 46,14),(.stable 17 29,5),(.stable 18 55,9),(.stable 19 58,2),
  (.stable 20 29,7),(.stable 21 54,2),(.stable 24 29,5),(.stable 24 58,8),(.stable 25 58,2),
  (.stable 26 59,2),(.stable 32 15,19),(.stable 33 23,6),(.stable 33 29,10),(.stable 34 15,3),
  (.stable 34 23,8),(.stable 36 29,12),(.stable 37 23,7),(.stable 38 15,3),(.stable 40 27,16),
  (.stable 40 29,2),(.stable 42 27,9),(.stable 44 29,9),(.stable 48 46,18),(.stable 50 54,8),
  (.stable 52 23,1),(.join 1 38,6),(.join 4 49,2),(.join 8 52,7),(.join 10 20,5),
  (.join 10 35,7),(.join 10 41,1),(.join 12 18,4),(.join 13 41,2),(.join 14 16,2),
  (.join 17 56,8),(.join 20 56,1),(.join 22 28,2),(.join 33 50,1),(.join 33 52,1),
  (.join 34 49,7),(.join 35 37,2),(.join 36 41,6),(.absent 0,11),(.lower 30,4),
  (.lower 53,5),(.present 63,66)
}
private theorem sevenSix20IntLeaf1Valid :
    ∀ e∈sevenSix20IntLeaf1Rows,validMaskRow (range 64) sevenSix20Moves sevenSix20IntLeaf1Yes sevenSix20IntLeaf1No e.1=true := by decide
private theorem sevenSix20IntLeaf1Offset : maskCertificateOffset sevenSix20IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix20IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix20IntLeaf1Rows a=(1:ℤ)*sevenSix20IntScore a := by decide
private theorem sevenSix20_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix20Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix20IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix20_full_move
    rw [sevenSix20_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix20Moves sevenSix20IntLeaf0Yes sevenSix20IntLeaf0No
      sevenSix20IntScore sevenSix20IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix20IntLeaf0Valid (by decide) sevenSix20IntLeaf0Offset sevenSix20IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix20IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix20IntLeaf0No,notMem_empty] at ha
  ·
    refine linear_mask_certificate (range 64) S sevenSix20Moves sevenSix20IntLeaf1Yes sevenSix20IntLeaf1No
      sevenSix20IntScore sevenSix20IntLeaf1Rows 1 sub cl stable ?_ ?_
      sevenSix20IntLeaf1Valid (by decide) sevenSix20IntLeaf1Offset sevenSix20IntLeaf1Coeff
    · intro a ha
      simp only [sevenSix20IntLeaf1Yes,mem_singleton] at ha
      subst a; exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix20IntLeaf1No,mem_singleton] at ha
      subst a; exact h_0 aS

theorem sevenOnSixCase20_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 20),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix20Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix20Weights A) := by
  rw [sevenSix20_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix20Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix20Seeds one A a
    rw [sevenSix20_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix20Moves (maskWeightedIntrinsic sevenSix20Weights)
      sevenSix20_moves_bound sevenSix20_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix20Moves (maskWeightedOrdinary sevenSix20Weights)
      sevenSix20_moves_bound sevenSix20_ord_mask_law J cl stable⟩

def sevenSix21Weights (i : Fin 6) : ℕ := if i.val=0 then 4 else if i.val=1 then 3 else if i.val=2 then 4 else if i.val=3 then 4 else if i.val=4 then 3 else 3
private def sevenSix21Moves : Finset ℕ := {0,15,23,27,31,45,46,47,53,55,57,59,61,63}
private def sevenSix21Seeds : Finset (Finset (Fin 6)) :=
  ({46,57,53,45,27,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix21_moves_generated :
    generatedFamily sevenSix21Seeds=sevenSix21Moves.image (decodeSubset 6) := by decide
private theorem sevenSix21_moves_bound : ∀ t∈sevenSix21Moves,t<2^6 := by decide
private theorem sevenSix21_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix21_full_move : (63:ℕ)∈sevenSix21Moves := by decide
private theorem sevenSix21_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 21)=sevenSix21Seeds := by decide

private def sevenSix21OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix21Weights (decodeSubset 6 a)
private def sevenSix21OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix21OrdLeaf0No : Finset ℕ := ∅
private def sevenSix21OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,18),(.stable 0 23,14),(.stable 0 27,14),(.stable 0 31,30),(.stable 0 45,18),
  (.stable 0 46,14),(.stable 0 47,30),(.stable 0 53,14),(.stable 0 55,26),(.stable 0 57,14),
  (.stable 0 59,26),(.stable 0 61,30),(.stable 16 46,19),(.stable 18 46,3),(.join 1 6,2),
  (.join 1 8,3),(.join 1 16,5),(.join 1 28,1),(.join 1 36,2),(.join 1 40,2),
  (.join 2 9,2),(.join 3 18,1),(.join 3 36,8),(.join 3 40,5),(.join 4 17,9),
  (.join 4 24,3),(.join 4 48,10),(.join 4 56,2),(.join 5 8,6),(.join 5 34,4),
  (.join 6 8,2),(.join 6 48,10),(.join 8 21,7),(.join 8 36,2),(.join 8 50,6),
  (.join 9 16,2),(.join 9 34,9),(.join 10 20,14),(.join 12 17,10),(.join 16 32,2),
  (.join 16 35,2),(.join 18 33,3),(.join 18 40,2),(.join 19 34,3),(.join 22 40,2),
  (.join 24 42,2),(.join 24 52,9),(.join 26 36,2),(.join 33 38,2),(.join 34 49,2),
  (.join 40 52,3),(.present 0,206),(.upper 1,11),(.upper 2,28),(.upper 4,2),
  (.upper 18,9),(.upper 32,28),(.upper 33,9),(.present 63,42)
}
private theorem sevenSix21OrdLeaf0Valid :
    ∀ e∈sevenSix21OrdLeaf0Rows,validMaskRow (range 64) sevenSix21Moves sevenSix21OrdLeaf0Yes sevenSix21OrdLeaf0No e.1=true := by decide
private theorem sevenSix21OrdLeaf0Offset : maskCertificateOffset sevenSix21OrdLeaf0Rows<(2:ℤ) := by decide
private theorem sevenSix21OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix21OrdLeaf0Rows a=(2:ℤ)*sevenSix21OrdScore a := by decide
private def sevenSix21OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix21OrdLeaf1No : Finset ℕ := {0}
private def sevenSix21OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,9),(.stable 1 23,7),(.stable 1 27,7),(.stable 1 31,15),(.stable 1 45,9),
  (.stable 1 46,15),(.stable 1 53,7),(.stable 1 55,13),(.stable 1 57,7),(.stable 1 59,13),
  (.stable 1 61,15),(.stable 2 46,7),(.stable 16 46,4),(.stable 48 46,9),(.join 1 4,1),
  (.join 1 20,1),(.join 1 36,1),(.join 1 42,1),(.join 2 8,1),(.join 3 4,1),
  (.join 3 40,6),(.join 4 9,1),(.join 4 10,1),(.join 4 24,5),(.join 4 40,1),
  (.join 5 24,6),(.join 6 33,7),(.join 8 16,5),(.join 8 17,1),(.join 8 22,1),
  (.join 8 36,3),(.join 8 50,2),(.join 9 10,1),(.join 9 12,2),(.join 9 32,1),
  (.join 10 20,6),(.join 12 17,3),(.join 16 35,1),(.join 16 38,1),(.join 16 44,3),
  (.join 17 34,3),(.join 18 36,3),(.join 18 56,1),(.join 24 34,1),(.join 26 32,1),
  (.join 28 32,4),(.join 34 52,1),(.join 49 50,1),(.absent 0,21),(.present 1,108),
  (.upper 2,7),(.upper 4,3),(.upper 16,1),(.upper 18,5),(.upper 19,1),
  (.upper 32,9),(.upper 34,4),(.present 63,21)
}
private theorem sevenSix21OrdLeaf1Valid :
    ∀ e∈sevenSix21OrdLeaf1Rows,validMaskRow (range 64) sevenSix21Moves sevenSix21OrdLeaf1Yes sevenSix21OrdLeaf1No e.1=true := by decide
private theorem sevenSix21OrdLeaf1Offset : maskCertificateOffset sevenSix21OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix21OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix21OrdLeaf1Rows a=(1:ℤ)*sevenSix21OrdScore a := by decide
private def sevenSix21OrdLeaf2Yes : Finset ℕ := {2,63}
private def sevenSix21OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix21OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,9),(.stable 2 23,7),(.stable 2 27,7),(.stable 2 31,15),(.stable 2 45,15),
  (.stable 2 46,7),(.stable 2 53,13),(.stable 2 57,13),(.stable 4 57,6),(.stable 8 57,6),
  (.stable 16 45,1),(.stable 16 46,4),(.stable 16 53,7),(.stable 18 46,9),(.stable 32 45,9),
  (.stable 32 57,1),(.stable 32 61,5),(.stable 48 45,3),(.join 2 5,1),(.join 2 49,1),
  (.join 2 52,1),(.join 3 10,1),(.join 3 36,4),(.join 3 40,1),(.join 3 42,1),
  (.join 4 10,1),(.join 4 17,3),(.join 4 26,1),(.join 4 35,1),(.join 4 56,1),
  (.join 5 8,3),(.join 5 16,1),(.join 6 24,5),(.join 6 33,2),(.join 8 17,1),
  (.join 8 21,3),(.join 9 34,5),(.join 10 48,5),(.join 12 16,1),(.join 12 17,3),
  (.join 12 48,1),(.join 16 38,1),(.join 19 34,1),(.join 20 34,3),(.join 20 40,4),
  (.join 22 24,1),(.join 24 36,1),(.join 33 36,1),(.join 33 40,1),(.join 33 50,3),
  (.join 36 40,1),(.absent 0,21),(.absent 1,13),(.present 2,74),(.lower 29,3),
  (.present 63,21)
}
private theorem sevenSix21OrdLeaf2Valid :
    ∀ e∈sevenSix21OrdLeaf2Rows,validMaskRow (range 64) sevenSix21Moves sevenSix21OrdLeaf2Yes sevenSix21OrdLeaf2No e.1=true := by decide
private theorem sevenSix21OrdLeaf2Offset : maskCertificateOffset sevenSix21OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix21OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix21OrdLeaf2Rows a=(1:ℤ)*sevenSix21OrdScore a := by decide
private def sevenSix21OrdLeaf3Yes : Finset ℕ := {63}
private def sevenSix21OrdLeaf3No : Finset ℕ := {0,1,2}
private def sevenSix21OrdLeaf3Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 3 23,2),(.stable 4 23,4),(.stable 4 27,4),(.stable 4 53,2),(.stable 5 45,4),
  (.stable 6 45,7),(.stable 8 15,9),(.stable 8 46,4),(.stable 9 57,2),(.stable 10 23,7),
  (.stable 12 23,4),(.stable 16 27,6),(.stable 16 45,7),(.stable 17 53,5),(.stable 18 46,9),
  (.stable 19 23,1),(.stable 20 45,6),(.stable 24 27,1),(.stable 24 57,5),(.stable 26 46,1),
  (.stable 32 15,8),(.stable 32 23,7),(.stable 33 45,5),(.stable 34 27,4),(.stable 34 46,2),
  (.stable 40 27,6),(.stable 42 46,1),(.stable 48 23,6),(.stable 48 46,3),(.stable 50 27,3),
  (.stable 52 45,1),(.stable 56 45,1),(.join 3 36,5),(.join 4 9,3),(.join 5 34,1),
  (.join 12 16,1),(.join 16 35,1),(.join 17 20,1),(.join 17 34,1),(.join 22 24,1),
  (.join 33 36,1),(.join 33 38,1),(.join 34 49,1),(.join 36 40,1),(.absent 0,21),
  (.absent 1,13),(.absent 2,15),(.lower 7,1),(.lower 11,1),(.lower 14,1),
  (.lower 25,1),(.lower 29,9),(.lower 30,6),(.lower 41,1),(.lower 43,7),
  (.lower 51,2),(.lower 54,5),(.lower 58,5),(.lower 60,7),(.present 63,21)
}
private theorem sevenSix21OrdLeaf3Valid :
    ∀ e∈sevenSix21OrdLeaf3Rows,validMaskRow (range 64) sevenSix21Moves sevenSix21OrdLeaf3Yes sevenSix21OrdLeaf3No e.1=true := by decide
private theorem sevenSix21OrdLeaf3Offset : maskCertificateOffset sevenSix21OrdLeaf3Rows<(1:ℤ) := by decide
private theorem sevenSix21OrdLeaf3Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix21OrdLeaf3Rows a=(1:ℤ)*sevenSix21OrdScore a := by decide
private theorem sevenSix21_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix21Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix21OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix21_full_move
    rw [sevenSix21_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix21Moves sevenSix21OrdLeaf0Yes sevenSix21OrdLeaf0No
      sevenSix21OrdScore sevenSix21OrdLeaf0Rows 2 sub cl stable ?_ ?_
      sevenSix21OrdLeaf0Valid (by decide) sevenSix21OrdLeaf0Offset sevenSix21OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix21OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix21OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix21Moves sevenSix21OrdLeaf1Yes sevenSix21OrdLeaf1No
        sevenSix21OrdScore sevenSix21OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix21OrdLeaf1Valid (by decide) sevenSix21OrdLeaf1Offset sevenSix21OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix21OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix21OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      by_cases h_2 : 2∈S
      ·
        refine linear_mask_certificate (range 64) S sevenSix21Moves sevenSix21OrdLeaf2Yes sevenSix21OrdLeaf2No
          sevenSix21OrdScore sevenSix21OrdLeaf2Rows 1 sub cl stable ?_ ?_
          sevenSix21OrdLeaf2Valid (by decide) sevenSix21OrdLeaf2Offset sevenSix21OrdLeaf2Coeff
        · intro a ha
          simp only [sevenSix21OrdLeaf2Yes,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_2
          · exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix21OrdLeaf2No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
      ·
        refine linear_mask_certificate (range 64) S sevenSix21Moves sevenSix21OrdLeaf3Yes sevenSix21OrdLeaf3No
          sevenSix21OrdScore sevenSix21OrdLeaf3Rows 1 sub cl stable ?_ ?_
          sevenSix21OrdLeaf3Valid (by decide) sevenSix21OrdLeaf3Offset sevenSix21OrdLeaf3Coeff
        · intro a ha
          simp only [sevenSix21OrdLeaf3Yes,mem_singleton] at ha
          subst a; exact top
        · apply disjoint_left.mpr
          intro a ha aS
          simp only [sevenSix21OrdLeaf3No,mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact h_0 aS
          · exact h_1 aS
          · exact h_2 aS

private def sevenSix21IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix21Weights (decodeSubset 6 a)
private def sevenSix21IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix21IntLeaf0No : Finset ℕ := ∅
private def sevenSix21IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,30),(.stable 0 23,21),(.stable 0 27,21),(.stable 0 31,72),(.stable 0 45,30),
  (.stable 0 46,21),(.stable 0 47,72),(.stable 0 53,21),(.stable 0 55,61),(.stable 0 57,21),
  (.stable 0 59,61),(.stable 0 61,72),(.stable 20 46,14),(.stable 56 46,14),(.join 1 38,14),
  (.join 2 28,7),(.join 3 36,7),(.join 4 25,7),(.join 5 24,14),(.join 6 48,12),
  (.join 8 50,12),(.join 10 20,14),(.join 10 33,7),(.join 12 17,2),(.join 14 48,7),
  (.join 16 35,12),(.join 21 24,7),(.join 22 40,14),(.join 24 44,7),(.join 26 36,12),
  (.join 33 42,14),(.join 40 52,14),(.present 0,482),(.upper 1,16),(.upper 2,26),
  (.upper 3,21),(.upper 4,23),(.upper 5,9),(.upper 6,16),(.upper 7,7),
  (.upper 8,18),(.upper 9,23),(.upper 10,7),(.upper 11,7),(.upper 12,21),
  (.upper 16,21),(.upper 17,26),(.upper 18,33),(.upper 19,14),(.upper 26,2),
  (.upper 32,33),(.upper 33,7),(.upper 34,33),(.upper 35,2),(.upper 36,9),
  (.upper 37,7),(.upper 41,7),(.upper 48,14),(.upper 49,14),(.upper 50,9),
  (.present 63,126)
}
private theorem sevenSix21IntLeaf0Valid :
    ∀ e∈sevenSix21IntLeaf0Rows,validMaskRow (range 64) sevenSix21Moves sevenSix21IntLeaf0Yes sevenSix21IntLeaf0No e.1=true := by decide
private theorem sevenSix21IntLeaf0Offset : maskCertificateOffset sevenSix21IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix21IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix21IntLeaf0Rows a=(1:ℤ)*sevenSix21IntScore a := by decide
private def sevenSix21IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix21IntLeaf1No : Finset ℕ := {0}
private def sevenSix21IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,30),(.stable 1 23,21),(.stable 1 27,21),(.stable 1 31,72),(.stable 1 45,30),
  (.stable 1 46,72),(.stable 1 53,21),(.stable 1 55,61),(.stable 1 57,21),(.stable 1 59,61),
  (.stable 1 61,72),(.stable 16 46,5),(.stable 48 46,33),(.stable 56 46,2),(.join 1 28,7),
  (.join 3 38,14),(.join 4 26,7),(.join 5 24,16),(.join 6 33,7),(.join 6 40,7),
  (.join 8 22,14),(.join 10 52,14),(.join 14 34,7),(.join 16 35,12),(.join 18 36,12),
  (.join 20 25,7),(.join 20 40,21),(.join 26 36,7),(.join 33 42,14),(.join 34 41,7),
  (.join 34 44,7),(.join 34 56,12),(.absent 0,21),(.present 1,459),(.upper 2,33),
  (.upper 3,14),(.upper 4,23),(.upper 5,7),(.upper 6,14),(.upper 7,7),
  (.upper 8,16),(.upper 9,23),(.upper 10,14),(.upper 11,7),(.upper 12,23),
  (.upper 16,16),(.upper 17,28),(.upper 18,21),(.upper 19,14),(.upper 21,7),
  (.upper 24,12),(.upper 32,33),(.upper 33,7),(.upper 35,2),(.upper 36,9),
  (.upper 37,7),(.upper 49,14),(.upper 50,21),(.present 63,126)
}
private theorem sevenSix21IntLeaf1Valid :
    ∀ e∈sevenSix21IntLeaf1Rows,validMaskRow (range 64) sevenSix21Moves sevenSix21IntLeaf1Yes sevenSix21IntLeaf1No e.1=true := by decide
private theorem sevenSix21IntLeaf1Offset : maskCertificateOffset sevenSix21IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix21IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix21IntLeaf1Rows a=(1:ℤ)*sevenSix21IntScore a := by decide
private def sevenSix21IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix21IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix21IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,21),(.stable 3 15,9),(.stable 3 31,19),(.stable 4 27,18),(.stable 4 46,7),
  (.stable 5 45,23),(.stable 6 23,21),(.stable 6 53,2),(.stable 7 53,7),(.stable 8 23,16),
  (.stable 9 46,15),(.stable 10 46,14),(.stable 12 45,7),(.stable 12 53,16),(.stable 16 45,21),
  (.stable 17 45,14),(.stable 17 57,14),(.stable 18 46,33),(.stable 19 53,14),(.stable 20 45,2),
  (.stable 20 53,14),(.stable 21 53,7),(.stable 22 15,4),(.stable 24 27,16),(.stable 24 45,12),
  (.stable 25 27,4),(.stable 26 15,14),(.stable 32 15,26),(.stable 33 27,3),(.stable 34 15,26),
  (.stable 36 23,28),(.stable 37 23,7),(.stable 40 27,28),(.stable 41 53,7),(.stable 44 15,5),
  (.stable 48 23,3),(.stable 48 46,28),(.stable 49 27,14),(.stable 50 27,9),(.stable 56 27,7),
  (.stable 56 57,7),(.join 2 52,12),(.join 4 25,2),(.join 4 35,2),(.join 6 33,5),
  (.join 8 50,12),(.join 8 52,2),(.join 9 42,8),(.join 10 20,12),(.join 10 22,2),
  (.join 11 34,7),(.join 14 22,7),(.join 16 35,12),(.join 28 32,7),(.join 33 38,14),
  (.join 33 42,6),(.join 44 48,2),(.absent 0,21),(.absent 1,30),(.upper 4,1),
  (.upper 22,1),(.upper 25,1),(.lower 27,1),(.lower 29,28),(.lower 31,1),
  (.lower 60,10),(.present 63,126)
}
private theorem sevenSix21IntLeaf2Valid :
    ∀ e∈sevenSix21IntLeaf2Rows,validMaskRow (range 64) sevenSix21Moves sevenSix21IntLeaf2Yes sevenSix21IntLeaf2No e.1=true := by decide
private theorem sevenSix21IntLeaf2Offset : maskCertificateOffset sevenSix21IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix21IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix21IntLeaf2Rows a=(1:ℤ)*sevenSix21IntScore a := by decide
private theorem sevenSix21_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix21Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix21IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix21_full_move
    rw [sevenSix21_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix21Moves sevenSix21IntLeaf0Yes sevenSix21IntLeaf0No
      sevenSix21IntScore sevenSix21IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix21IntLeaf0Valid (by decide) sevenSix21IntLeaf0Offset sevenSix21IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix21IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix21IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix21Moves sevenSix21IntLeaf1Yes sevenSix21IntLeaf1No
        sevenSix21IntScore sevenSix21IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix21IntLeaf1Valid (by decide) sevenSix21IntLeaf1Offset sevenSix21IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix21IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix21IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix21Moves sevenSix21IntLeaf2Yes sevenSix21IntLeaf2No
        sevenSix21IntScore sevenSix21IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix21IntLeaf2Valid (by decide) sevenSix21IntLeaf2Offset sevenSix21IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix21IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix21IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase21_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 21),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix21Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix21Weights A) := by
  rw [sevenSix21_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix21Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix21Seeds one A a
    rw [sevenSix21_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix21Moves (maskWeightedIntrinsic sevenSix21Weights)
      sevenSix21_moves_bound sevenSix21_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix21Moves (maskWeightedOrdinary sevenSix21Weights)
      sevenSix21_moves_bound sevenSix21_ord_mask_law J cl stable⟩

def sevenSix22Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix22Moves : Finset ℕ := {0,15,23,27,31,45,46,47,53,55,58,59,61,62,63}
private def sevenSix22Seeds : Finset (Finset (Fin 6)) :=
  ({58,46,53,45,27,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix22_moves_generated :
    generatedFamily sevenSix22Seeds=sevenSix22Moves.image (decodeSubset 6) := by decide
private theorem sevenSix22_moves_bound : ∀ t∈sevenSix22Moves,t<2^6 := by decide
private theorem sevenSix22_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix22_full_move : (63:ℕ)∈sevenSix22Moves := by decide
private theorem sevenSix22_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 22)=sevenSix22Seeds := by decide

private def sevenSix22OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix22Weights (decodeSubset 6 a)
private def sevenSix22OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix22OrdLeaf0No : Finset ℕ := ∅
private def sevenSix22OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 31,4),(.stable 0 45,2),
  (.stable 0 46,2),(.stable 0 47,4),(.stable 0 53,2),(.stable 0 55,4),(.stable 0 58,2),
  (.stable 0 59,4),(.stable 0 61,4),(.stable 0 62,4),(.join 1 16,2),(.join 2 49,2),
  (.join 3 36,2),(.join 4 18,2),(.join 4 56,2),(.join 6 48,2),(.join 8 17,2),
  (.join 9 34,2),(.join 10 22,2),(.join 12 17,2),(.join 16 33,2),(.join 20 40,2),
  (.join 24 32,2),(.join 25 32,2),(.present 0,32),(.upper 1,2),(.upper 2,2),
  (.upper 5,2),(.upper 8,2),(.upper 60,2),(.present 63,6)
}
private theorem sevenSix22OrdLeaf0Valid :
    ∀ e∈sevenSix22OrdLeaf0Rows,validMaskRow (range 64) sevenSix22Moves sevenSix22OrdLeaf0Yes sevenSix22OrdLeaf0No e.1=true := by decide
private theorem sevenSix22OrdLeaf0Offset : maskCertificateOffset sevenSix22OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix22OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix22OrdLeaf0Rows a=(1:ℤ)*sevenSix22OrdScore a := by decide
private def sevenSix22OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix22OrdLeaf1No : Finset ℕ := {0}
private def sevenSix22OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 31,4),(.stable 1 45,2),
  (.stable 1 46,4),(.stable 1 53,2),(.stable 1 55,4),(.stable 1 58,4),(.stable 1 61,4),
  (.stable 2 46,2),(.stable 2 58,1),(.stable 2 62,1),(.stable 4 58,1),(.stable 18 58,1),
  (.stable 24 58,1),(.stable 32 62,2),(.join 1 18,1),(.join 1 40,1),(.join 1 50,1),
  (.join 2 33,1),(.join 3 36,2),(.join 4 16,1),(.join 4 56,1),(.join 6 48,2),
  (.join 8 20,1),(.join 8 35,1),(.join 9 20,1),(.join 9 34,1),(.join 10 20,2),
  (.join 12 17,1),(.join 12 56,1),(.join 16 34,1),(.join 16 40,1),(.join 16 41,1),
  (.join 17 18,1),(.join 19 32,1),(.join 24 33,1),(.join 28 32,1),(.absent 0,6),
  (.present 1,29),(.lower 2,1),(.upper 4,1),(.upper 5,2),(.upper 8,2),
  (.lower 18,1),(.upper 19,1),(.lower 20,1),(.lower 56,1),(.upper 58,1),
  (.upper 60,1),(.present 63,6)
}
private theorem sevenSix22OrdLeaf1Valid :
    ∀ e∈sevenSix22OrdLeaf1Rows,validMaskRow (range 64) sevenSix22Moves sevenSix22OrdLeaf1Yes sevenSix22OrdLeaf1No e.1=true := by decide
private theorem sevenSix22OrdLeaf1Offset : maskCertificateOffset sevenSix22OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix22OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix22OrdLeaf1Rows a=(1:ℤ)*sevenSix22OrdScore a := by decide
private def sevenSix22OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix22OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix22OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 27,2),(.stable 4 27,2),(.stable 4 45,2),
  (.stable 5 46,2),(.stable 8 47,2),(.stable 8 59,2),(.stable 9 58,2),(.stable 12 58,2),
  (.stable 16 45,4),(.stable 17 53,2),(.stable 24 15,2),(.stable 32 23,4),(.stable 34 62,2),
  (.stable 36 46,2),(.stable 40 58,2),(.join 6 48,2),(.join 10 20,2),(.join 18 33,2),
  (.absent 0,6),(.absent 1,4),(.lower 29,2),(.lower 39,2),(.lower 43,2),
  (.lower 57,2),(.lower 60,2),(.present 63,6)
}
private theorem sevenSix22OrdLeaf2Valid :
    ∀ e∈sevenSix22OrdLeaf2Rows,validMaskRow (range 64) sevenSix22Moves sevenSix22OrdLeaf2Yes sevenSix22OrdLeaf2No e.1=true := by decide
private theorem sevenSix22OrdLeaf2Offset : maskCertificateOffset sevenSix22OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix22OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix22OrdLeaf2Rows a=(1:ℤ)*sevenSix22OrdScore a := by decide
private theorem sevenSix22_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix22Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix22OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix22_full_move
    rw [sevenSix22_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix22Moves sevenSix22OrdLeaf0Yes sevenSix22OrdLeaf0No
      sevenSix22OrdScore sevenSix22OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix22OrdLeaf0Valid (by decide) sevenSix22OrdLeaf0Offset sevenSix22OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix22OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix22OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix22Moves sevenSix22OrdLeaf1Yes sevenSix22OrdLeaf1No
        sevenSix22OrdScore sevenSix22OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix22OrdLeaf1Valid (by decide) sevenSix22OrdLeaf1Offset sevenSix22OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix22OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix22OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix22Moves sevenSix22OrdLeaf2Yes sevenSix22OrdLeaf2No
        sevenSix22OrdScore sevenSix22OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix22OrdLeaf2Valid (by decide) sevenSix22OrdLeaf2Offset sevenSix22OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix22OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix22OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix22IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix22Weights (decodeSubset 6 a)
private def sevenSix22IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix22IntLeaf0No : Finset ℕ := ∅
private def sevenSix22IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 31,19),(.stable 0 45,6),
  (.stable 0 46,6),(.stable 0 47,19),(.stable 0 53,6),(.stable 0 55,19),(.stable 0 58,6),
  (.stable 0 59,19),(.stable 0 61,19),(.stable 0 62,19),(.join 1 28,3),(.join 1 38,3),
  (.join 1 56,1),(.join 2 49,3),(.join 4 35,3),(.join 4 56,2),(.join 6 26,3),
  (.join 10 41,3),(.join 17 34,3),(.join 20 25,3),(.join 20 40,4),(.join 22 24,3),
  (.join 24 33,5),(.join 33 42,3),(.join 34 52,3),(.join 36 50,3),(.present 0,150),
  (.upper 1,2),(.upper 2,6),(.upper 3,8),(.upper 4,4),(.upper 5,8),
  (.upper 6,5),(.upper 7,3),(.upper 8,9),(.upper 9,8),(.upper 10,5),
  (.upper 11,3),(.upper 12,8),(.upper 13,3),(.upper 14,3),(.upper 16,9),
  (.upper 17,5),(.upper 18,8),(.upper 19,3),(.upper 20,1),(.upper 21,3),
  (.upper 32,9),(.upper 34,2),(.upper 36,5),(.upper 37,3),(.upper 40,4),
  (.upper 44,3),(.upper 48,8),(.present 63,36)
}
private theorem sevenSix22IntLeaf0Valid :
    ∀ e∈sevenSix22IntLeaf0Rows,validMaskRow (range 64) sevenSix22Moves sevenSix22IntLeaf0Yes sevenSix22IntLeaf0No e.1=true := by decide
private theorem sevenSix22IntLeaf0Offset : maskCertificateOffset sevenSix22IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix22IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix22IntLeaf0Rows a=(1:ℤ)*sevenSix22IntScore a := by decide
private def sevenSix22IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix22IntLeaf1No : Finset ℕ := {0}
private def sevenSix22IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 31,19),(.stable 1 45,6),
  (.stable 1 46,19),(.stable 1 53,6),(.stable 1 55,19),(.stable 1 58,19),(.stable 1 61,19),
  (.stable 20 46,7),(.stable 32 62,9),(.stable 36 46,4),(.stable 40 46,2),(.join 1 50,3),
  (.join 2 41,1),(.join 4 26,3),(.join 5 24,6),(.join 6 48,6),(.join 8 22,1),
  (.join 8 35,3),(.join 8 52,3),(.join 16 44,3),(.join 17 34,3),(.join 18 40,6),
  (.join 22 24,2),(.join 25 33,3),(.join 28 42,3),(.join 33 38,3),(.join 34 37,3),
  (.join 34 41,2),(.join 49 56,3),(.absent 0,6),(.present 1,119),(.upper 2,8),
  (.upper 3,8),(.upper 4,6),(.upper 5,2),(.upper 6,2),(.upper 7,3),
  (.upper 8,2),(.upper 9,8),(.upper 10,8),(.upper 11,3),(.upper 12,8),
  (.upper 13,3),(.upper 14,3),(.upper 16,6),(.upper 17,5),(.upper 18,2),
  (.upper 19,3),(.upper 20,1),(.upper 21,3),(.upper 33,2),(.upper 36,4),
  (.upper 48,2),(.present 63,36)
}
private theorem sevenSix22IntLeaf1Valid :
    ∀ e∈sevenSix22IntLeaf1Rows,validMaskRow (range 64) sevenSix22Moves sevenSix22IntLeaf1Yes sevenSix22IntLeaf1No e.1=true := by decide
private theorem sevenSix22IntLeaf1Offset : maskCertificateOffset sevenSix22IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix22IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix22IntLeaf1Rows a=(1:ℤ)*sevenSix22IntScore a := by decide
private def sevenSix22IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix22IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix22IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,6),(.stable 2 23,3),(.stable 3 23,3),(.stable 3 31,4),(.stable 4 27,9),
  (.stable 5 45,2),(.stable 5 46,6),(.stable 6 45,4),(.stable 6 46,4),(.stable 7 53,3),
  (.stable 8 53,9),(.stable 9 53,2),(.stable 9 58,6),(.stable 10 59,4),(.stable 10 62,4),
  (.stable 11 27,3),(.stable 12 58,5),(.stable 14 58,3),(.stable 16 45,8),(.stable 16 53,1),
  (.stable 17 27,3),(.stable 17 58,2),(.stable 18 46,2),(.stable 20 46,1),(.stable 21 15,3),
  (.stable 24 46,2),(.stable 26 15,3),(.stable 32 15,9),(.stable 33 53,2),(.stable 34 58,6),
  (.stable 34 62,2),(.stable 36 23,2),(.stable 36 46,2),(.stable 37 53,3),(.stable 40 27,4),
  (.stable 44 45,3),(.stable 48 23,5),(.stable 49 23,3),(.stable 50 23,3),(.stable 52 23,3),
  (.stable 56 27,3),(.join 3 36,1),(.join 12 22,3),(.join 13 25,3),(.join 17 35,3),
  (.join 18 28,3),(.join 18 36,3),(.join 19 48,3),(.join 20 38,3),(.join 20 40,4),
  (.join 24 33,6),(.join 41 42,2),(.absent 0,6),(.absent 1,9),(.lower 29,3),
  (.lower 39,5),(.upper 41,1),(.upper 42,1),(.lower 43,4),(.lower 45,1),
  (.lower 60,2),(.present 63,36)
}
private theorem sevenSix22IntLeaf2Valid :
    ∀ e∈sevenSix22IntLeaf2Rows,validMaskRow (range 64) sevenSix22Moves sevenSix22IntLeaf2Yes sevenSix22IntLeaf2No e.1=true := by decide
private theorem sevenSix22IntLeaf2Offset : maskCertificateOffset sevenSix22IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix22IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix22IntLeaf2Rows a=(1:ℤ)*sevenSix22IntScore a := by decide
private theorem sevenSix22_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix22Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix22IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix22_full_move
    rw [sevenSix22_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix22Moves sevenSix22IntLeaf0Yes sevenSix22IntLeaf0No
      sevenSix22IntScore sevenSix22IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix22IntLeaf0Valid (by decide) sevenSix22IntLeaf0Offset sevenSix22IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix22IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix22IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix22Moves sevenSix22IntLeaf1Yes sevenSix22IntLeaf1No
        sevenSix22IntScore sevenSix22IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix22IntLeaf1Valid (by decide) sevenSix22IntLeaf1Offset sevenSix22IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix22IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix22IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix22Moves sevenSix22IntLeaf2Yes sevenSix22IntLeaf2No
        sevenSix22IntScore sevenSix22IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix22IntLeaf2Valid (by decide) sevenSix22IntLeaf2Offset sevenSix22IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix22IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix22IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase22_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 22),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix22Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix22Weights A) := by
  rw [sevenSix22_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix22Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix22Seeds one A a
    rw [sevenSix22_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix22Moves (maskWeightedIntrinsic sevenSix22Weights)
      sevenSix22_moves_bound sevenSix22_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix22Moves (maskWeightedOrdinary sevenSix22Weights)
      sevenSix22_moves_bound sevenSix22_ord_mask_law J cl stable⟩

def sevenSix23Weights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
private def sevenSix23Moves : Finset ℕ := {0,15,23,27,31,45,47,53,55,58,59,60,61,62,63}
private def sevenSix23Seeds : Finset (Finset (Fin 6)) :=
  ({60,58,53,45,27,23,15}:Finset ℕ).image (decodeSubset 6)
private theorem sevenSix23_moves_generated :
    generatedFamily sevenSix23Seeds=sevenSix23Moves.image (decodeSubset 6) := by decide
private theorem sevenSix23_moves_bound : ∀ t∈sevenSix23Moves,t<2^6 := by decide
private theorem sevenSix23_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
private theorem sevenSix23_full_move : (63:ℕ)∈sevenSix23Moves := by decide
private theorem sevenSix23_seeds_eq :
    rankFourRootFamily (sevenOnSixOrbitCode 23)=sevenSix23Seeds := by decide

private def sevenSix23OrdScore (a : ℕ) : ℤ := maskWeightedOrdinary sevenSix23Weights (decodeSubset 6 a)
private def sevenSix23OrdLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix23OrdLeaf0No : Finset ℕ := ∅
private def sevenSix23OrdLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,2),(.stable 0 23,2),(.stable 0 27,2),(.stable 0 31,4),(.stable 0 45,2),
  (.stable 0 47,4),(.stable 0 53,2),(.stable 0 55,4),(.stable 0 58,2),(.stable 0 59,4),
  (.stable 0 60,2),(.stable 0 61,4),(.stable 0 62,4),(.join 1 2,2),(.join 3 40,2),
  (.join 3 48,2),(.join 5 34,2),(.join 6 40,2),(.join 8 32,2),(.join 10 20,2),
  (.join 12 17,2),(.join 18 36,2),(.join 24 33,2),(.present 0,32),(.upper 1,2),
  (.upper 2,2),(.upper 4,4),(.upper 8,2),(.upper 9,2),(.upper 16,4),
  (.upper 32,2),(.present 63,6)
}
private theorem sevenSix23OrdLeaf0Valid :
    ∀ e∈sevenSix23OrdLeaf0Rows,validMaskRow (range 64) sevenSix23Moves sevenSix23OrdLeaf0Yes sevenSix23OrdLeaf0No e.1=true := by decide
private theorem sevenSix23OrdLeaf0Offset : maskCertificateOffset sevenSix23OrdLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix23OrdLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix23OrdLeaf0Rows a=(1:ℤ)*sevenSix23OrdScore a := by decide
private def sevenSix23OrdLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix23OrdLeaf1No : Finset ℕ := {0}
private def sevenSix23OrdLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,2),(.stable 1 23,2),(.stable 1 27,2),(.stable 1 31,4),(.stable 1 45,2),
  (.stable 1 47,4),(.stable 1 53,2),(.stable 1 55,4),(.stable 1 58,4),(.stable 1 60,4),
  (.stable 4 58,3),(.stable 24 60,2),(.join 1 16,2),(.join 2 12,1),(.join 2 44,1),
  (.join 2 49,2),(.join 3 36,1),(.join 3 41,1),(.join 4 26,1),(.join 5 34,1),
  (.join 6 48,2),(.join 8 17,2),(.join 8 36,1),(.join 9 20,2),(.join 10 16,1),
  (.join 10 33,1),(.join 12 34,1),(.join 14 16,1),(.join 17 32,2),(.join 18 40,2),
  (.join 25 32,2),(.absent 0,6),(.present 1,28),(.upper 5,1),(.upper 8,1),
  (.upper 33,1),(.lower 41,1),(.lower 62,1),(.present 63,6)
}
private theorem sevenSix23OrdLeaf1Valid :
    ∀ e∈sevenSix23OrdLeaf1Rows,validMaskRow (range 64) sevenSix23Moves sevenSix23OrdLeaf1Yes sevenSix23OrdLeaf1No e.1=true := by decide
private theorem sevenSix23OrdLeaf1Offset : maskCertificateOffset sevenSix23OrdLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix23OrdLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix23OrdLeaf1Rows a=(1:ℤ)*sevenSix23OrdScore a := by decide
private def sevenSix23OrdLeaf2Yes : Finset ℕ := {63}
private def sevenSix23OrdLeaf2No : Finset ℕ := {0,1}
private def sevenSix23OrdLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,2),(.stable 2 23,2),(.stable 3 27,2),(.stable 4 27,2),(.stable 4 45,2),
  (.stable 5 53,2),(.stable 6 58,2),(.stable 8 47,2),(.stable 8 53,2),(.stable 9 53,2),
  (.stable 16 59,4),(.stable 20 58,2),(.stable 24 15,2),(.stable 32 23,4),(.stable 34 58,2),
  (.stable 40 15,2),(.stable 48 60,2),(.join 10 36,2),(.join 12 17,2),(.join 18 33,2),
  (.absent 0,6),(.absent 1,4),(.lower 30,2),(.lower 39,2),(.lower 43,2),
  (.lower 54,2),(.lower 57,2),(.present 63,6)
}
private theorem sevenSix23OrdLeaf2Valid :
    ∀ e∈sevenSix23OrdLeaf2Rows,validMaskRow (range 64) sevenSix23Moves sevenSix23OrdLeaf2Yes sevenSix23OrdLeaf2No e.1=true := by decide
private theorem sevenSix23OrdLeaf2Offset : maskCertificateOffset sevenSix23OrdLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix23OrdLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix23OrdLeaf2Rows a=(1:ℤ)*sevenSix23OrdScore a := by decide
private theorem sevenSix23_ord_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix23Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix23OrdScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix23_full_move
    rw [sevenSix23_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix23Moves sevenSix23OrdLeaf0Yes sevenSix23OrdLeaf0No
      sevenSix23OrdScore sevenSix23OrdLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix23OrdLeaf0Valid (by decide) sevenSix23OrdLeaf0Offset sevenSix23OrdLeaf0Coeff
    · intro a ha
      simp only [sevenSix23OrdLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix23OrdLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix23Moves sevenSix23OrdLeaf1Yes sevenSix23OrdLeaf1No
        sevenSix23OrdScore sevenSix23OrdLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix23OrdLeaf1Valid (by decide) sevenSix23OrdLeaf1Offset sevenSix23OrdLeaf1Coeff
      · intro a ha
        simp only [sevenSix23OrdLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix23OrdLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix23Moves sevenSix23OrdLeaf2Yes sevenSix23OrdLeaf2No
        sevenSix23OrdScore sevenSix23OrdLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix23OrdLeaf2Valid (by decide) sevenSix23OrdLeaf2Offset sevenSix23OrdLeaf2Coeff
      · intro a ha
        simp only [sevenSix23OrdLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix23OrdLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

private def sevenSix23IntScore (a : ℕ) : ℤ := maskWeightedIntrinsic sevenSix23Weights (decodeSubset 6 a)
private def sevenSix23IntLeaf0Yes : Finset ℕ := {0,63}
private def sevenSix23IntLeaf0No : Finset ℕ := ∅
private def sevenSix23IntLeaf0Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 0 15,6),(.stable 0 23,6),(.stable 0 27,6),(.stable 0 31,19),(.stable 0 45,6),
  (.stable 0 47,19),(.stable 0 53,6),(.stable 0 55,19),(.stable 0 58,6),(.stable 0 59,19),
  (.stable 0 60,6),(.stable 0 61,19),(.stable 0 62,19),(.join 1 28,3),(.join 1 38,3),
  (.join 1 50,3),(.join 2 37,3),(.join 4 26,1),(.join 4 42,1),(.join 6 24,2),
  (.join 9 48,3),(.join 10 33,6),(.join 14 32,3),(.join 16 35,3),(.join 18 36,6),
  (.join 20 25,3),(.join 22 24,3),(.join 24 49,3),(.join 36 42,2),(.present 0,150),
  (.upper 2,6),(.upper 3,8),(.upper 4,7),(.upper 5,8),(.upper 6,6),
  (.upper 7,3),(.upper 8,9),(.upper 9,5),(.upper 10,2),(.upper 11,3),
  (.upper 12,8),(.upper 13,3),(.upper 16,6),(.upper 17,8),(.upper 18,2),
  (.upper 19,3),(.upper 20,5),(.upper 21,3),(.upper 26,2),(.upper 32,6),
  (.upper 33,2),(.upper 34,8),(.upper 40,8),(.upper 41,3),(.upper 44,3),
  (.upper 48,5),(.upper 52,3),(.upper 56,3),(.present 63,36)
}
private theorem sevenSix23IntLeaf0Valid :
    ∀ e∈sevenSix23IntLeaf0Rows,validMaskRow (range 64) sevenSix23Moves sevenSix23IntLeaf0Yes sevenSix23IntLeaf0No e.1=true := by decide
private theorem sevenSix23IntLeaf0Offset : maskCertificateOffset sevenSix23IntLeaf0Rows<(1:ℤ) := by decide
private theorem sevenSix23IntLeaf0Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix23IntLeaf0Rows a=(1:ℤ)*sevenSix23IntScore a := by decide
private def sevenSix23IntLeaf1Yes : Finset ℕ := {1,63}
private def sevenSix23IntLeaf1No : Finset ℕ := {0}
private def sevenSix23IntLeaf1Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 1 15,6),(.stable 1 23,6),(.stable 1 27,6),(.stable 1 31,19),(.stable 1 45,6),
  (.stable 1 47,19),(.stable 1 53,6),(.stable 1 55,19),(.stable 1 58,19),(.stable 1 60,19),
  (.stable 10 60,4),(.stable 20 60,3),(.stable 22 58,1),(.stable 32 62,9),(.stable 40 62,2),
  (.join 1 50,3),(.join 2 28,3),(.join 2 41,1),(.join 5 24,6),(.join 6 48,6),
  (.join 8 35,3),(.join 10 20,1),(.join 10 36,3),(.join 16 44,3),(.join 17 34,3),
  (.join 18 40,6),(.join 22 24,2),(.join 25 33,3),(.join 26 52,3),(.join 33 38,3),
  (.join 34 37,3),(.join 34 41,2),(.join 36 42,3),(.join 49 56,3),(.absent 0,6),
  (.present 1,119),(.upper 2,5),(.upper 3,8),(.upper 4,9),(.upper 5,2),
  (.upper 6,2),(.upper 7,3),(.upper 8,6),(.upper 9,8),(.upper 11,3),
  (.upper 12,8),(.upper 13,3),(.upper 14,3),(.upper 16,6),(.upper 17,5),
  (.upper 18,2),(.upper 19,3),(.upper 20,4),(.upper 21,3),(.upper 33,2),
  (.upper 36,2),(.upper 48,2),(.present 63,36)
}
private theorem sevenSix23IntLeaf1Valid :
    ∀ e∈sevenSix23IntLeaf1Rows,validMaskRow (range 64) sevenSix23Moves sevenSix23IntLeaf1Yes sevenSix23IntLeaf1No e.1=true := by decide
private theorem sevenSix23IntLeaf1Offset : maskCertificateOffset sevenSix23IntLeaf1Rows<(1:ℤ) := by decide
private theorem sevenSix23IntLeaf1Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix23IntLeaf1Rows a=(1:ℤ)*sevenSix23IntScore a := by decide
private def sevenSix23IntLeaf2Yes : Finset ℕ := {63}
private def sevenSix23IntLeaf2No : Finset ℕ := {0,1}
private def sevenSix23IntLeaf2Rows : Finset (LocalMaskRow×ℕ) := {
  (.stable 2 15,6),(.stable 2 23,3),(.stable 3 23,3),(.stable 3 31,3),(.stable 4 27,9),
  (.stable 5 45,6),(.stable 5 47,2),(.stable 6 45,8),(.stable 7 53,3),(.stable 8 53,9),
  (.stable 9 53,7),(.stable 10 58,4),(.stable 10 59,1),(.stable 11 58,3),(.stable 12 58,5),
  (.stable 16 59,9),(.stable 17 53,3),(.stable 17 58,2),(.stable 18 53,1),(.stable 19 27,3),
  (.stable 20 15,7),(.stable 20 55,1),(.stable 21 45,3),(.stable 24 58,2),(.stable 25 27,3),
  (.stable 28 58,3),(.stable 32 15,9),(.stable 34 27,1),(.stable 34 60,6),(.stable 37 53,3),
  (.stable 40 60,3),(.stable 41 27,3),(.stable 44 58,3),(.stable 48 23,8),(.stable 49 23,3),
  (.stable 50 23,3),(.stable 52 58,2),(.stable 56 60,3),(.join 3 40,2),(.join 9 34,1),
  (.join 10 35,3),(.join 12 22,3),(.join 13 17,3),(.join 14 26,3),(.join 18 33,2),
  (.join 18 36,5),(.join 24 33,6),(.join 36 42,3),(.join 38 40,3),(.absent 0,6),
  (.absent 1,9),(.lower 29,3),(.lower 39,6),(.lower 51,4),(.upper 52,1),
  (.lower 54,1),(.present 63,36)
}
private theorem sevenSix23IntLeaf2Valid :
    ∀ e∈sevenSix23IntLeaf2Rows,validMaskRow (range 64) sevenSix23Moves sevenSix23IntLeaf2Yes sevenSix23IntLeaf2No e.1=true := by decide
private theorem sevenSix23IntLeaf2Offset : maskCertificateOffset sevenSix23IntLeaf2Rows<(1:ℤ) := by decide
private theorem sevenSix23IntLeaf2Coeff :
    ∀ a∈range 64,maskCertificateCoeff sevenSix23IntLeaf2Rows a=(1:ℤ)*sevenSix23IntScore a := by decide
private theorem sevenSix23_int_mask_law (S : Finset ℕ) (sub : S⊆range 64)
    (sn : S.Nonempty) (cl : ∀ a∈S,∀ b∈S,a|||b∈S)
    (stable : ∀ a∈S,∀ b∈sevenSix23Moves,a|||b∈S) :
    0≤∑ a∈S,sevenSix23IntScore a := by
  have top : 63∈S := by
    obtain ⟨a,h⟩ := sn
    have m := stable a h 63 sevenSix23_full_move
    rw [sevenSix23_top_mask a (sub h)] at m; exact m
  by_cases h_0 : 0∈S
  ·
    refine linear_mask_certificate (range 64) S sevenSix23Moves sevenSix23IntLeaf0Yes sevenSix23IntLeaf0No
      sevenSix23IntScore sevenSix23IntLeaf0Rows 1 sub cl stable ?_ ?_
      sevenSix23IntLeaf0Valid (by decide) sevenSix23IntLeaf0Offset sevenSix23IntLeaf0Coeff
    · intro a ha
      simp only [sevenSix23IntLeaf0Yes,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact h_0
      · exact top
    · apply disjoint_left.mpr
      intro a ha aS
      simp only [sevenSix23IntLeaf0No,notMem_empty] at ha
  ·
    by_cases h_1 : 1∈S
    ·
      refine linear_mask_certificate (range 64) S sevenSix23Moves sevenSix23IntLeaf1Yes sevenSix23IntLeaf1No
        sevenSix23IntScore sevenSix23IntLeaf1Rows 1 sub cl stable ?_ ?_
        sevenSix23IntLeaf1Valid (by decide) sevenSix23IntLeaf1Offset sevenSix23IntLeaf1Coeff
      · intro a ha
        simp only [sevenSix23IntLeaf1Yes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_1
        · exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix23IntLeaf1No,mem_singleton] at ha
        subst a; exact h_0 aS
    ·
      refine linear_mask_certificate (range 64) S sevenSix23Moves sevenSix23IntLeaf2Yes sevenSix23IntLeaf2No
        sevenSix23IntScore sevenSix23IntLeaf2Rows 1 sub cl stable ?_ ?_
        sevenSix23IntLeaf2Valid (by decide) sevenSix23IntLeaf2Offset sevenSix23IntLeaf2Coeff
      · intro a ha
        simp only [sevenSix23IntLeaf2Yes,mem_singleton] at ha
        subst a; exact top
      · apply disjoint_left.mpr
        intro a ha aS
        simp only [sevenSix23IntLeaf2No,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact h_0 aS
        · exact h_1 aS

theorem sevenOnSixCase23_law (J : Finset (Finset (Fin 6)))
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈rankFourRootFamily (sevenOnSixOrbitCode 23),A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic sevenSix23Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary sevenSix23Weights A) := by
  rw [sevenSix23_seeds_eq] at one
  have stable : ∀ A∈J,∀ b∈sevenSix23Moves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J sevenSix23Seeds one A a
    rw [sevenSix23_moves_generated]; exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 sevenSix23Moves (maskWeightedIntrinsic sevenSix23Weights)
      sevenSix23_moves_bound sevenSix23_int_mask_law J cl stable,
    stable_local_mask_lift 6 sevenSix23Moves (maskWeightedOrdinary sevenSix23Weights)
      sevenSix23_moves_bound sevenSix23_ord_mask_law J cl stable⟩

#print axioms sevenOnSixCase20_law
#print axioms sevenOnSixCase21_law
#print axioms sevenOnSixCase22_law
#print axioms sevenOnSixCase23_law
end UnionClosedBoundary
