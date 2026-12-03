import Normalized1816
import OuterTreeSize
import Mathlib.Combinatorics.SimpleGraph.Diam

namespace OuterCographDiameter
open SimpleGraph MatchingTotal Finset
open MaximumMatchingAugment.NonplanarOrderRowsFurther
open private chooseMin from OuterTreeSize

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
set_option linter.unusedSectionVars false

theorem row5395 (valid : ∃ D,OuterConnected G D)
    (h : outerNumber G+4≤2*G.diam) : ¬CographResidue1816.Cograph G := by
  classical
  intro cog
  have co : G.Connected := by
    by_contra nc
    rw [diam_eq_zero_of_not_connected nc] at h
    omega
  have size : 2≤Fintype.card V := by
    have d : G.diam≠0 := by omega
    let := nontrivial_of_diam_ne_zero d
    exact Fintype.one_lt_card
  have : Nonempty V := co.nonempty
  obtain ⟨x,y,d⟩ := G.exists_dist_eq_diam
  have cap := CographResidue1816.dist_le_two G size co cog x y
  rw [d] at cap
  obtain ⟨D,s,ok⟩ := chooseMin G valid
  obtain ⟨a⟩ := ok.2.nonempty
  obtain ⟨b,bd,_⟩ := (ok.1 a.val).resolve_left a.prop
  have pos := card_pos.mpr (show D.Nonempty from ⟨b,bd⟩)
  omega

#print axioms row5395
end OuterCographDiameter
