import CardinalityPathMaskOrdinary
import CardinalityPathMaskWeighted

namespace UnionClosedBoundary
open Finset

private theorem path_ord_score (a : ℕ) :
    gateImbalance (univ:Finset (Fin 7)) (decodeSubset 7 a)=pathOrdinaryMaskScore a := by
  simp [gateImbalance,pathOrdinaryMaskScore]

private theorem path_weighted_score (a : ℕ) :
    memberBlockScore (univ:Finset (Fin 7)) (decodeSubset 7 a)=pathWeightedMaskScore a := by
  simp [memberBlockScore_formula,pathWeightedMaskScore,pathOrdinaryMaskScore]

theorem path_module_local_certificate
    (J : Finset (Finset (Fin 7))) (small : ∀ Q∈J,Q⊆pathModuleGates) :
    let P := disjointFamilyProduct J (generatedFamily pathModuleGenerators)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  rw [pathMask_generated]
  have h : J⊆(range 32).image (decodeSubset 7) := by
    rw [pathMask_gateInputs]
    intro Q q
    exact mem_powerset.mpr (small Q q)
  constructor
  · exact local_mask_transport_law 7 (range 32) pathModuleMasks pathMaskBoard (memberBlockScore univ)
      pathMask_boardCover pathMask_boardBound pathMask_closed pathWeightedEdges
      (fun a ha => by rw [path_weighted_score]; exact pathWeighted_row a ha)
      (fun a ha => by rw [path_weighted_score]; exact pathWeighted_column a ha)
      pathWeighted_promotes J h
  · exact local_mask_transport_law 7 (range 32) pathModuleMasks pathMaskBoard (gateImbalance univ)
      pathMask_boardCover pathMask_boardBound pathMask_closed pathOrdinaryEdges
      (fun a ha => by rw [path_ord_score]; exact pathOrdinary_row a ha)
      (fun a ha => by rw [path_ord_score]; exact pathOrdinary_column a ha)
      pathOrdinary_promotes J h

/-- Three generating triples in an induced private path force a local
weighted witness. The outside may reuse every combination of the five
gate points, at arbitrary ambient order. -/
theorem generated_private_path_has_weighted_witness
    {V : Type*} [DecidableEq V] (f : Fin 7 ↪ V) (E : Finset (Finset V))
    (outside : ∀ A∈E,A∩((univ:Finset (Fin 7)).map f)⊆pathModuleGates.map f) :
    ∃ x∈((univ:Finset (Fin 7)).map f),
      0≤score (generatedFamily (E∪familyMap f pathModuleGenerators)) x := by
  classical
  let K : Finset (Fin 7) := univ
  have core : (K.map f).Nonempty := ⟨f 0,mem_map.mpr ⟨0,mem_univ _,rfl⟩⟩
  refine generated_local_module_transfer E (familyMap f pathModuleGenerators)
    (K.map f) (pathModuleGates.map f) (K.map f) Subset.rfl core ?_ outside ?_
  · intro A a
    obtain ⟨P,_,rfl⟩ := mem_familyMap.mp a
    exact map_subset_map.mpr (subset_univ _)
  · intro J j
    rw [←familyMap_generated]
    refine local_module_balance_relabel f (generatedFamily pathModuleGenerators)
      pathModuleGates K ?_ J j
    exact path_module_local_certificate

#print axioms path_module_local_certificate
#print axioms generated_private_path_has_weighted_witness
end UnionClosedBoundary
