import CardinalityThreeCommonShapes
import CardinalityCommonTriangleMaskData
import CardinalityCommonChainClosedOrdinary
import CardinalityCommonStarMaskData
import CardinalityCommonForkClosedOrdinary
import CardinalityCommonSunflowerClosedOrdinary

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem common_shape_permutation_surjective :
    ∀ q : Fin 6,∀ i : Fin 3,∃ k : Fin 3,commonShapePermutation q k=i := by decide

private theorem common_shape_ordered_image (m : Fin 5) (q : Fin 6) :
    (univ:Finset (Fin 3)).image (commonShapeRoots m q) =
      (univ:Finset (Fin 3)).image (fun i => decodeSubset (commonShapeOrder m) (commonShapeMask m i)) := by
  ext A
  constructor
  · intro a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨commonShapePermutation q i,mem_univ _,rfl⟩
  · intro a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨k,eq⟩ := common_shape_permutation_surjective q i
    exact mem_image.mpr ⟨k,mem_univ _,by rw [commonShapeRoots,eq]⟩

private theorem commonTriangle_ordered_families (q : Fin 6) :
    (univ:Finset (Fin 3)).image (commonShapeRoots 0 q)=commonTriangleGenerators := by
  rw [common_shape_ordered_image]
  change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 4 (commonShapeMask 0 i))) =
    commonTriangleGenerators
  decide

private theorem commonTriangle_ord_eq (a : ℕ) :
    gateImbalance (univ:Finset (Fin 4)) (decodeSubset 4 a)=commonTriangleOrdinaryScore a := by
  simp [gateImbalance,commonTriangleOrdinaryScore]

private theorem commonTriangle_weight_eq (a : ℕ) :
    memberBlockScore (univ:Finset (Fin 4)) (decodeSubset 4 a)=commonTriangleWeightedScore a := by
  simp [memberBlockScore_formula,commonTriangleWeightedScore,commonTriangleOrdinaryScore]

private theorem commonTriangle_local_law
    (J : Finset (Finset (Fin 4))) (small : ∀ Q∈J,Q⊆commonTriangleGates)
    (_cl : ∀ A∈J,∀ B∈J,A∪B∈J) :
    let P := disjointFamilyProduct J (generatedFamily commonTriangleGenerators)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  rw [commonTriangle_generated]
  have fit : J⊆(range 8).image (decodeSubset 4) := by
    rw [commonTriangle_gates]
    intro Q q
    exact mem_powerset.mpr (small Q q)
  constructor
  · exact local_mask_transport_law 4 (range 8) commonTriangleMasks commonTriangleBoard (memberBlockScore univ)
      commonTriangle_cover commonTriangle_bounded commonTriangle_closed commonTriangleWeightedEdges
      (fun a ha => by rw [commonTriangle_weight_eq]; exact commonTriangleWeighted_row a ha)
      (fun a ha => by rw [commonTriangle_weight_eq]; exact commonTriangleWeighted_col a ha)
      commonTriangleWeighted_edge J fit
  · exact local_mask_transport_law 4 (range 8) commonTriangleMasks commonTriangleBoard (gateImbalance univ)
      commonTriangle_cover commonTriangle_bounded commonTriangle_closed commonTriangleOrdinaryEdges
      (fun a ha => by rw [commonTriangle_ord_eq]; exact commonTriangleOrdinary_row a ha)
      (fun a ha => by rw [commonTriangle_ord_eq]; exact commonTriangleOrdinary_col a ha)
      commonTriangleOrdinary_edge J fit

private theorem commonChain_ordered_families (q : Fin 6) :
    (univ:Finset (Fin 3)).image (commonShapeRoots 1 q)=commonChainGenerators := by
  rw [common_shape_ordered_image]
  change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 5 (commonShapeMask 1 i))) =
    commonChainGenerators
  decide

private theorem commonChain_ord_eq (a : ℕ) :
    gateImbalance (univ:Finset (Fin 5)) (decodeSubset 5 a)=commonChainOrdinaryScore a := by
  simp [gateImbalance,commonChainOrdinaryScore]

private theorem commonChain_weight_eq (a : ℕ) :
    memberBlockScore (univ:Finset (Fin 5)) (decodeSubset 5 a)=commonChainWeightedScore a := by
  simp [memberBlockScore_formula,commonChainWeightedScore,commonChainOrdinaryScore]

private theorem commonChain_local_law
    (J : Finset (Finset (Fin 5))) (small : ∀ Q∈J,Q⊆commonChainGates)
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J) :
    let P := disjointFamilyProduct J (generatedFamily commonChainGenerators)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  rw [commonChain_generated]
  have fit : J⊆(range 16).image (decodeSubset 5) := by
    rw [commonChain_gates]
    intro Q q
    exact mem_powerset.mpr (small Q q)
  constructor
  · exact local_mask_transport_law 5 (range 16) commonChainMasks commonChainBoard (memberBlockScore univ)
      commonChain_cover commonChain_bounded commonChain_closed commonChainWeightedEdges
      (fun a ha => by rw [commonChain_weight_eq]; exact commonChainWeighted_row a ha)
      (fun a ha => by rw [commonChain_weight_eq]; exact commonChainWeighted_col a ha)
      commonChainWeighted_edge J fit
  · refine local_mask_law_of_closed_inputs 5 4 commonChainMasks (gateImbalance univ)
      (by decide) commonChain_masks_bounded ?_ J fit cl
    intro I h hcl
    have q := commonChain_ordinary_closed_masks I h hcl
    simpa only [commonChain_ord_eq] using q

private theorem commonStar_ordered_families (q : Fin 6) :
    (univ:Finset (Fin 3)).image (commonShapeRoots 2 q)=commonStarGenerators := by
  rw [common_shape_ordered_image]
  change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 5 (commonShapeMask 2 i))) =
    commonStarGenerators
  decide

private theorem commonStar_ord_eq (a : ℕ) :
    gateImbalance (univ:Finset (Fin 5)) (decodeSubset 5 a)=commonStarOrdinaryScore a := by
  simp [gateImbalance,commonStarOrdinaryScore]

private theorem commonStar_weight_eq (a : ℕ) :
    memberBlockScore (univ:Finset (Fin 5)) (decodeSubset 5 a)=commonStarWeightedScore a := by
  simp [memberBlockScore_formula,commonStarWeightedScore,commonStarOrdinaryScore]

private theorem commonStar_local_law
    (J : Finset (Finset (Fin 5))) (small : ∀ Q∈J,Q⊆commonStarGates)
    (_cl : ∀ A∈J,∀ B∈J,A∪B∈J) :
    let P := disjointFamilyProduct J (generatedFamily commonStarGenerators)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  rw [commonStar_generated]
  have fit : J⊆(range 8).image (decodeSubset 5) := by
    rw [commonStar_gates]
    intro Q q
    exact mem_powerset.mpr (small Q q)
  constructor
  · exact local_mask_transport_law 5 (range 8) commonStarMasks commonStarBoard (memberBlockScore univ)
      commonStar_cover commonStar_bounded commonStar_closed commonStarWeightedEdges
      (fun a ha => by rw [commonStar_weight_eq]; exact commonStarWeighted_row a ha)
      (fun a ha => by rw [commonStar_weight_eq]; exact commonStarWeighted_col a ha)
      commonStarWeighted_edge J fit
  · exact local_mask_transport_law 5 (range 8) commonStarMasks commonStarBoard (gateImbalance univ)
      commonStar_cover commonStar_bounded commonStar_closed commonStarOrdinaryEdges
      (fun a ha => by rw [commonStar_ord_eq]; exact commonStarOrdinary_row a ha)
      (fun a ha => by rw [commonStar_ord_eq]; exact commonStarOrdinary_col a ha)
      commonStarOrdinary_edge J fit

private theorem commonFork_ordered_families (q : Fin 6) :
    (univ:Finset (Fin 3)).image (commonShapeRoots 3 q)=commonForkGenerators := by
  rw [common_shape_ordered_image]
  change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 6 (commonShapeMask 3 i))) =
    commonForkGenerators
  decide

private theorem commonFork_ord_eq (a : ℕ) :
    gateImbalance (univ:Finset (Fin 6)) (decodeSubset 6 a)=commonForkOrdinaryScore a := by
  simp [gateImbalance,commonForkOrdinaryScore]

private theorem commonFork_weight_eq (a : ℕ) :
    memberBlockScore (univ:Finset (Fin 6)) (decodeSubset 6 a)=commonForkWeightedScore a := by
  simp [memberBlockScore_formula,commonForkWeightedScore,commonForkOrdinaryScore]

private theorem commonFork_local_law
    (J : Finset (Finset (Fin 6))) (small : ∀ Q∈J,Q⊆commonForkGates)
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J) :
    let P := disjointFamilyProduct J (generatedFamily commonForkGenerators)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  rw [commonFork_generated]
  have fit : J⊆(range 32).image (decodeSubset 6) := by
    rw [commonFork_gates]
    intro Q q
    exact mem_powerset.mpr (small Q q)
  constructor
  · exact local_mask_transport_law 6 (range 32) commonForkMasks commonForkBoard (memberBlockScore univ)
      commonFork_cover commonFork_bounded commonFork_closed commonForkWeightedEdges
      (fun a ha => by rw [commonFork_weight_eq]; exact commonForkWeighted_row a ha)
      (fun a ha => by rw [commonFork_weight_eq]; exact commonForkWeighted_col a ha)
      commonForkWeighted_edge J fit
  · refine local_mask_law_of_closed_inputs 6 5 commonForkMasks (gateImbalance univ)
      (by decide) commonFork_masks_bounded ?_ J fit cl
    intro I h hcl
    have q := commonFork_ordinary_closed_masks I h hcl
    simpa only [commonFork_ord_eq] using q

private theorem commonSunflower_ordered_families (q : Fin 6) :
    (univ:Finset (Fin 3)).image (commonShapeRoots 4 q)=commonSunflowerGenerators := by
  rw [common_shape_ordered_image]
  change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 7 (commonShapeMask 4 i))) =
    commonSunflowerGenerators
  decide

private theorem commonSunflower_ord_eq (a : ℕ) :
    gateImbalance (univ:Finset (Fin 7)) (decodeSubset 7 a)=commonSunflowerOrdinaryScore a := by
  simp [gateImbalance,commonSunflowerOrdinaryScore]

private theorem commonSunflower_weight_eq (a : ℕ) :
    memberBlockScore (univ:Finset (Fin 7)) (decodeSubset 7 a)=commonSunflowerWeightedScore a := by
  simp [memberBlockScore_formula,commonSunflowerWeightedScore,commonSunflowerOrdinaryScore]

private theorem commonSunflower_local_law
    (J : Finset (Finset (Fin 7))) (small : ∀ Q∈J,Q⊆commonSunflowerGates)
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J) :
    let P := disjointFamilyProduct J (generatedFamily commonSunflowerGenerators)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  rw [commonSunflower_generated]
  have fit : J⊆(range 64).image (decodeSubset 7) := by
    rw [commonSunflower_gates]
    intro Q q
    exact mem_powerset.mpr (small Q q)
  constructor
  · exact local_mask_transport_law 7 (range 64) commonSunflowerMasks commonSunflowerBoard (memberBlockScore univ)
      commonSunflower_cover commonSunflower_bounded commonSunflower_closed commonSunflowerWeightedEdges
      (fun a ha => by rw [commonSunflower_weight_eq]; exact commonSunflowerWeighted_row a ha)
      (fun a ha => by rw [commonSunflower_weight_eq]; exact commonSunflowerWeighted_col a ha)
      commonSunflowerWeighted_edge J fit
  · refine local_mask_law_of_closed_inputs 7 6 commonSunflowerMasks (gateImbalance univ)
      (by decide) commonSunflower_masks_bounded ?_ J fit cl
    intro I h hcl
    have q := commonSunflower_ordinary_closed_masks I h hcl
    simpa only [commonSunflower_ord_eq] using q


/-- Every common-point three-generator shape has a certified local
aggregate witness when its exterior gate inputs are union closed. -/
theorem common_shape_local_law
    (m : Fin 5) (p : Fin 6) (J : Finset (Finset (Fin (commonShapeOrder m))))
    (small : ∀ Q∈J,Q⊆commonShapeGates m)
    (cl : ∀ A∈J,∀ B∈J,A∪B∈J) :
    let M := (univ:Finset (Fin 3)).image (commonShapeRoots m p)
    let P := disjointFamilyProduct J (generatedFamily M)
    (0≤∑ A∈P,memberBlockScore univ A) ∧ (0≤∑ A∈P,gateImbalance univ A) := by
  dsimp only
  fin_cases m
  · change (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 0 p))),memberBlockScore (univ:Finset (Fin 4)) A) ∧
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 0 p))),gateImbalance (univ:Finset (Fin 4)) A)
    rw [commonTriangle_ordered_families p]
    exact commonTriangle_local_law J small cl
  · change (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 1 p))),memberBlockScore (univ:Finset (Fin 5)) A) ∧
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 1 p))),gateImbalance (univ:Finset (Fin 5)) A)
    rw [commonChain_ordered_families p]
    exact commonChain_local_law J small cl
  · change (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 2 p))),memberBlockScore (univ:Finset (Fin 5)) A) ∧
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 2 p))),gateImbalance (univ:Finset (Fin 5)) A)
    rw [commonStar_ordered_families p]
    exact commonStar_local_law J small cl
  · change (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 3 p))),memberBlockScore (univ:Finset (Fin 6)) A) ∧
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 3 p))),gateImbalance (univ:Finset (Fin 6)) A)
    rw [commonFork_ordered_families p]
    exact commonFork_local_law J small cl
  · change (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 4 p))),memberBlockScore (univ:Finset (Fin 7)) A) ∧
      (0≤∑ A∈disjointFamilyProduct J (generatedFamily ((univ:Finset (Fin 3)).image (commonShapeRoots 4 p))),gateImbalance (univ:Finset (Fin 7)) A)
    rw [commonSunflower_ordered_families p]
    exact commonSunflower_local_law J small cl

#print axioms common_shape_local_law
end UnionClosedBoundary
