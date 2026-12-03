import OuterRainbowThreeCounter
import OuterTreeSize
import Mathlib.Data.Fin.VecNotation

namespace CubicDiamondRainbowExact
open SimpleGraph MatchingTotal Finset RainbowExtension OuterRainbowThreeCounter
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open MaximumMatchingAugment.OuterConnectedIndependence (dominates_card_bound)
open private chooseMin from OuterTreeSize

private def r : V→Option (Fin 3) :=
  ![some 0,some 1,none,some 2,none,none,some 0,some 2,
    some 1,some 2,none,some 0,none,none,some 0,some 1,
    some 2,some 0,none,some 1,none,none,some 1,some 2]

theorem rainbow_exact : rainbowNumber graph 3=15 := by
  have good : Rainbow graph r := by unfold Rainbow; decide +kernel
  have wt : weight r=15 := by decide
  exact (Nat.sInf_le (s:={n | ∃ l : V→Option (Fin 3),Rainbow graph l ∧ weight l=n})
    ⟨r,good,wt⟩).antisymm rainbow_lower

theorem outer_exact : outerNumber graph=6 := by
  have ex : ∃ S,OuterConnected graph S := ⟨D,outer⟩
  obtain ⟨S,eq,h⟩ := chooseMin graph ex
  have b := dominates_card_bound graph (fun v=>(cubic v).le) h.1
  rw [card_compl,Fintype.card_fin] at b
  have cap := card_le_univ S
  rw [Fintype.card_fin] at cap
  have up : outerNumber graph≤6 :=
    Nat.sInf_le (s:={n | ∃ S : Finset V,S.card=n ∧ OuterConnected graph S})
      ⟨D,by decide,outer⟩
  omega

#print axioms rainbow_exact
#print axioms outer_exact
end CubicDiamondRainbowExact
