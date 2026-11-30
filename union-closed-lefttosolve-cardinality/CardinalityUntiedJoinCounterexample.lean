import CardinalityTiedSharedBlock
import Mathlib.Data.Finset.Powerset

namespace UnionClosedBoundary
open Finset

private def leftFamily : Finset (Finset (Fin 7)) := {∅,{2},{0,2,3},{0,1,2,3}}
private def outside : Finset (Fin 7) := {4,5,6}
private def rightFamily : Finset (Finset (Fin 7)) :=
  insert ∅ (insert ({0,1}∪outside) (outside.powerset.image (insert 1)))

/-- The one-point join theorem cannot simply be extended to two
shared points with its original hypotheses. Both sides below are
union-closed, but untied on the overlap. -/
theorem untied_two_point_join_does_not_preserve_witness :
    (∀ A∈leftFamily,∀ B∈leftFamily,A∪B∈leftFamily) ∧
    (∀ A∈rightFamily,∀ B∈rightFamily,A∪B∈rightFamily) ∧
    ((leftFamily.biUnion id)∩(rightFamily.biUnion id))=({0,1}:Finset (Fin 7)) ∧
    score leftFamily 0=4 ∧
    (∑ A∈leftFamily,if (0:Fin 7)∈A then (1:ℤ) else -1)=0 ∧
    score (disjointFamilyProduct leftFamily rightFamily) 0=-9 := by
  decide +kernel

#print axioms untied_two_point_join_does_not_preserve_witness
end UnionClosedBoundary
