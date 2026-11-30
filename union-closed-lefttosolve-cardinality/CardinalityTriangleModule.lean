import CardinalityLocalModuleRelabel
import CardinalityTriangleModuleKernel

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Three generating triples whose internal intersections form a
private triangle force a witness on an internal point. Any other
generator can use any combination of the three gates. -/
theorem generated_private_triangle_has_weighted_witness
    (f : Fin 6 ↪ V) (E : Finset (Finset V))
    (outside : ∀ A∈E, A∩((univ:Finset (Fin 6)).map f)⊆triangleModuleGates.map f) :
    ∃ x∈triangleModuleCore.map f,
      0≤score (generatedFamily (E∪familyMap f triangleModuleGenerators)) x := by
  classical
  have top : triangleModuleCore.map f⊆(univ:Finset (Fin 6)).map f :=
    map_subset_map.mpr (subset_univ _)
  have core : (triangleModuleCore.map f).Nonempty :=
    ⟨f 3,mem_map.mpr ⟨3,by decide,rfl⟩⟩
  refine generated_local_module_transfer E (familyMap f triangleModuleGenerators)
    ((univ:Finset (Fin 6)).map f) (triangleModuleGates.map f) (triangleModuleCore.map f)
    top core ?_ outside ?_
  · intro A a
    obtain ⟨P,_,rfl⟩ := mem_familyMap.mp a
    exact map_subset_map.mpr (subset_univ _)
  · intro J j
    rw [←familyMap_generated]
    refine local_module_balance_relabel f (generatedFamily triangleModuleGenerators)
      triangleModuleGates triangleModuleCore ?_ J j
    intro H h
    have m : H∈triangleModuleGates.powerset.powerset := by
      apply mem_powerset.mpr
      intro P p
      exact mem_powerset.mpr (h P p)
    exact triangle_module_local_certificate H m

#print axioms generated_private_triangle_has_weighted_witness
end UnionClosedBoundary
