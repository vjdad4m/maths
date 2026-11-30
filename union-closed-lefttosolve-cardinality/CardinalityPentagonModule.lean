import CardinalityPentagonMaskOrdinary
import CardinalityPentagonMaskWeighted

namespace UnionClosedBoundary
open Finset

private theorem pentagon_ord_score (a : ℕ) :
    gateImbalance (univ:Finset (Fin 10)) (decodeSubset 10 a)=pentagonOrdinaryMaskScore a := by
  simp [gateImbalance,pentagonOrdinaryMaskScore]

private theorem pentagon_weighted_score (a : ℕ) :
    memberBlockScore (univ:Finset (Fin 10)) (decodeSubset 10 a)=pentagonWeightedMaskScore a := by
  simp [memberBlockScore_formula,pentagonWeightedMaskScore,pentagonOrdinaryMaskScore]

set_option maxRecDepth 20000 in
theorem pentagon_module_local_certificate
    (J : Finset (Finset (Fin 10))) (small : ∀ Q∈J,Q⊆pentagonModuleGates) :
    let P := disjointFamilyProduct J (generatedFamily pentagonModuleGenerators)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  rw [pentagonMask_generated]
  have h : J⊆(range 32).image (decodeSubset 10) := by
    rw [pentagonMask_gateInputs]
    intro Q q
    exact mem_powerset.mpr (small Q q)
  constructor
  · exact local_mask_transport_law 10 (range 32) pentagonModuleMasks pentagonMaskBoard (memberBlockScore univ)
      pentagonMask_boardCover pentagonMask_boardBound pentagonMask_closed pentagonWeightedEdges
      (fun a ha => by rw [pentagon_weighted_score]; exact pentagonWeighted_row a ha)
      (fun a ha => by rw [pentagon_weighted_score]; exact pentagonWeighted_column a ha)
      pentagonWeighted_promotes J h
  · exact local_mask_transport_law 10 (range 32) pentagonModuleMasks pentagonMaskBoard (gateImbalance univ)
      pentagonMask_boardCover pentagonMask_boardBound pentagonMask_closed pentagonOrdinaryEdges
      (fun a ha => by rw [pentagon_ord_score]; exact pentagonOrdinary_row a ha)
      (fun a ha => by rw [pentagon_ord_score]; exact pentagonOrdinary_column a ha)
      pentagonOrdinary_promotes J h

/-- Five generating triples in a private pentagon force a local
weighted witness. The outside may reuse every combination of the five
gate points, at arbitrary ambient order. -/
theorem generated_private_pentagon_has_weighted_witness
    {V : Type*} [DecidableEq V] (f : Fin 10 ↪ V) (E : Finset (Finset V))
    (outside : ∀ A∈E,A∩((univ:Finset (Fin 10)).map f)⊆pentagonModuleGates.map f) :
    ∃ x∈((univ:Finset (Fin 10)).map f),
      0≤score (generatedFamily (E∪familyMap f pentagonModuleGenerators)) x := by
  classical
  let K : Finset (Fin 10) := univ
  have core : (K.map f).Nonempty := ⟨f 0,mem_map.mpr ⟨0,mem_univ _,rfl⟩⟩
  refine generated_local_module_transfer E (familyMap f pentagonModuleGenerators)
    (K.map f) (pentagonModuleGates.map f) (K.map f) Subset.rfl core ?_ outside ?_
  · intro A a
    obtain ⟨P,_,rfl⟩ := mem_familyMap.mp a
    exact map_subset_map.mpr (subset_univ _)
  · intro J j
    rw [←familyMap_generated]
    refine local_module_balance_relabel f (generatedFamily pentagonModuleGenerators)
      pentagonModuleGates K ?_ J j
    exact pentagon_module_local_certificate

#print axioms pentagon_module_local_certificate
#print axioms generated_private_pentagon_has_weighted_witness
end UnionClosedBoundary
