import CardinalityGeneratedSharedPoint

namespace UnionClosedBoundary
open Finset

private def exampleG : Finset (Finset (Fin 7)) := {∅,{1},{0,1,2,3}}
private def exampleJ : Finset (Finset (Fin 7)) := {∅,{4,5,6}}

/-- Weighted balance alone is not stable under a join. This already
fails for two union-closed factors on disjoint supports. -/
theorem weighted_alone_not_stable_under_product :
    (∀ A∈exampleG,∀ B∈exampleG,A∪B∈exampleG) ∧
    (∀ A∈exampleJ,∀ B∈exampleJ,A∪B∈exampleJ) ∧
    score exampleG 0=1 ∧
    (∑ A∈exampleG,if (0:Fin 7)∈A then (1:ℤ) else -1)=-1 ∧
    score (disjointFamilyProduct exampleG exampleJ) 0=-1 := by
  decide +kernel

#print axioms weighted_alone_not_stable_under_product
end UnionClosedBoundary
