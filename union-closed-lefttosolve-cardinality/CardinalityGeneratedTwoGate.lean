import CardinalityTwoGateAnchor
import CardinalityGeneratedFamilies

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A generator with at most two untied points of contact with the
rest guarantees a weighted witness among those two points. -/
theorem generated_two_gate_has_weighted_witness
    (H : Finset (Finset V)) (T : Finset V) (tH : T∈H)
    (x y : V) (xy : x≠y) (xt : x∈T) (yt : y∈T)
    (gate : ∀ A∈H, (A∩T)⊆({x,y}:Finset V) ∨ T⊆A) :
    ∃ z∈({x,y}:Finset V),0≤score (generatedFamily H) z := by
  apply cardinalityWeighted_two_gate_anchor (generatedFamily H) T x y xy xt yt
    (generatedFamily_contains tH) (generatedFamily_closed H)
  intro A a
  obtain ⟨S,sub,rfl⟩ := mem_generatedFamily.mp a
  by_cases full : ∃ B∈S,T⊆B
  · obtain ⟨B,b,cover⟩ := full
    exact Or.inr (fun z zT => mem_biUnion.mpr ⟨B,b,cover zT⟩)
  refine Or.inl ?_
  intro z zA
  obtain ⟨zs,zt⟩ := mem_inter.mp zA
  obtain ⟨B,b,zb⟩ := mem_biUnion.mp zs
  have h := (gate B (sub b)).resolve_right (fun cover => full ⟨B,b,cover⟩)
  exact h (mem_inter.mpr ⟨zb,zt⟩)

#print axioms generated_two_gate_has_weighted_witness
end UnionClosedBoundary
