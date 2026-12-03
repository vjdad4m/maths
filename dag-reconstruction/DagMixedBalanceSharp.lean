import DagMixedFourBase

namespace DagMixedBalanceSharp
open Finset DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails
open DagBalanced

def triangle : Graph 3 := fun a b=>decide ((a.val+1)%3=b.val)
def transitiveTriangle : Graph 3 := fun a b=>decide (a.val<b.val)

theorem cycle_loopless : Loopless triangle := by unfold Loopless; decide +kernel
theorem transitive_loopless : Loopless transitiveTriangle := by unfold Loopless; decide +kernel

theorem cycle_balanced : Balanced triangle := by unfold Balanced; decide +kernel

theorem transitive_not_balanced : ¬Balanced transitiveTriangle := by
  intro h
  have e := h 0
  have x : indeg transitiveTriangle univ 0=0 := by decide +kernel
  have y : outdeg transitiveTriangle 0=2 := by decide +kernel
  rw [x,y] at e
  omega

theorem decks_match : SameDeck triangle transitiveTriangle := by
  refine ⟨Equiv.refl _,fun p=>?_⟩
  fin_cases p
  · exact ⟨Equiv.refl _,by decide +kernel⟩
  · exact ⟨Equiv.swap (0:Fin 2) 1,by decide +kernel⟩
  · exact ⟨Equiv.refl _,by decide +kernel⟩

theorem not_iso : ¬Iso triangle transitiveTriangle := by
  rintro ⟨σ,h⟩
  have a : triangle 0 1=true := by decide
  have b : triangle 1 2=true := by decide
  have x : (σ 0).val<(σ 1).val := of_decide_eq_true ((h 0 1).symm.trans a)
  have y : (σ 1).val<(σ 2).val := of_decide_eq_true ((h 1 2).symm.trans b)
  have z : transitiveTriangle (σ 0) (σ 2)=true := decide_eq_true (lt_trans x y)
  have f : triangle 0 2=false := by decide
  rw [←h 0 2,f] at z
  contradiction

#print axioms decks_match
#print axioms not_iso
end DagMixedBalanceSharp
