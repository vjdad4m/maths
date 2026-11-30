import CardinalityCommonShapeLocalLaws
import CardinalityTriplesMultiplicityTwo

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1500000 in
/-- Three distinct triples with a common point form one of the five
certified modules, provided every common point is private to the three. -/
theorem generated_three_common_private_core
    (H : Finset (Finset V)) (T : Fin 3→Finset V)
    (inH : ∀ i,T i∈H) (rank : ∀ i,(T i).card=3) (distinct : Function.Injective T)
    (p : V) (common : ∀ i,p∈T i)
    (privateCore : ∀ D∈H, D∉(univ:Finset (Fin 3)).image T →
      ∀ x : V, (∀ i,x∈T i) → x∉D) :
    ∃ z∈H.biUnion id,0≤score (generatedFamily H) z := by
  classical
  obtain ⟨c,ca,ce⟩ := admissible_count_of_common_triples T rank distinct p common
  obtain ⟨m,q,matchCounts⟩ := classify_three_common_count_patterns c ca
  let S := commonShapeRoots m q
  have eq (j : Fin 7) : threeRegionCount S j=threeRegionCount T j :=
    (matchCounts j).symm.trans (ce j)
  obtain ⟨f,roots⟩ := three_relabel_of_region_counts S T (common_shape_uses_all_points m q) eq
  let G := commonShapeGates m
  let P := (univ:Finset (Fin (commonShapeOrder m))).map f
  let M := (univ:Finset (Fin 3)).image S
  let M' := (univ:Finset (Fin 3)).image T
  let E := H\M'
  have mapM : familyMap f M=M' := by
    ext A
    constructor
    · intro a
      obtain ⟨B,b,rfl⟩ := mem_familyMap.mp a
      obtain ⟨i,_,rfl⟩ := mem_image.mp b
      exact mem_image.mpr ⟨i,mem_univ _,(roots i).symm⟩
    · intro a
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_familyMap.mpr ⟨S i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,roots i⟩
  have sub : M'⊆H := by
    intro A a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact inH i
  have total : E∪familyMap f M=H := by
    rw [mapM]
    exact sdiff_union_of_subset sub
  have outside : ∀ D∈E,D∩P⊆G.map f := by
    intro D d x hx
    obtain ⟨xd,xp⟩ := mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp xp
    by_cases ig : i∈G
    · exact mem_map.mpr ⟨i,ig,rfl⟩
    · obtain ⟨dH,dM⟩ := mem_sdiff.mp d
      have all (j : Fin 3) : f i∈T j := by
        rw [←roots j]
        exact mem_map.mpr ⟨i,common_shape_private_points m q i ig j,rfl⟩
      exact False.elim (privateCore D dH dM _ all xd)
  have non : P.Nonempty := by
    have d : 0<commonShapeOrder m := by fin_cases m <;> decide
    exact ⟨f ⟨0,d⟩,mem_map.mpr ⟨⟨0,d⟩,mem_univ _,rfl⟩⟩
  have inF : ∀ A∈familyMap f M,A⊆P := by
    intro A a
    obtain ⟨B,_,rfl⟩ := mem_familyMap.mp a
    exact map_subset_map.mpr (subset_univ _)
  obtain ⟨w,wp,sw⟩ :=
    generated_closed_local_module_transfer E (familyMap f M) P (G.map f) P
      Subset.rfl non inF outside (by
        intro J small cl
        rw [←familyMap_generated]
        refine local_module_closed_balance_relabel f (generatedFamily M) G univ ?_ J small cl
        intro Q qs qc
        exact common_shape_local_law m q Q qs qc)
  rw [total] at sw
  refine ⟨w,?_,sw⟩
  obtain ⟨i,_,rfl⟩ := mem_map.mp wp
  obtain ⟨j,_,ij⟩ := mem_biUnion.mp (common_shape_uses_all_points m q i)
  have jT : f i∈T j := by
    rw [←roots j]
    exact mem_map.mpr ⟨i,ij,rfl⟩
  exact mem_biUnion.mpr ⟨T j,inH j,jT⟩

/-- All generating triples of point multiplicity at most three now
satisfy the weighted inequality. In the new case take the three
generators through a point of multiplicity exactly three. -/
theorem cardinalityWeighted_generated_triples_multiplicity_three
    (H : Finset (Finset V)) (hN : H.Nonempty)
    (triples : ∀ A∈H,A.card=3)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤3) :
    ∃ z∈H.biUnion id,0≤score (generatedFamily H) z := by
  classical
  by_cases two : ∀ p : V,(H.filter (fun D => p∈D)).card≤2
  · exact cardinalityWeighted_generated_triples_multiplicity_two H hN triples two
  push Not at two
  obtain ⟨p,hp⟩ := two
  let L := H.filter (fun D => p∈D)
  have size : L.card=3 := by
    have b := freq p
    change 2<L.card at hp
    change L.card≤3 at b
    omega
  let label : Fin 3 ≃ ↥L := Fintype.equivOfCardEq (by simpa using size.symm)
  let T (i : Fin 3) : Finset V := (label i).val
  have inH (i : Fin 3) : T i∈H := (mem_filter.mp (label i).property).1
  have pT (i : Fin 3) : p∈T i := (mem_filter.mp (label i).property).2
  have inj : Function.Injective T := fun i j eq => label.injective (Subtype.ext eq)
  refine generated_three_common_private_core H T inH (fun i => triples _ (inH i)) inj p pT ?_
  intro D d notT x common xD
  let G := (univ:Finset (Fin 3)).image T
  have sub : insert D G⊆H.filter (fun C => x∈C) := by
    intro C c
    rcases mem_insert.mp c with rfl|c
    · exact mem_filter.mpr ⟨d,xD⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp c
      exact mem_filter.mpr ⟨inH i,common i⟩
  have g : G.card=3 := by
    unfold G
    rw [card_image_of_injective _ inj]
    decide
  have b := card_le_card sub
  rw [card_insert_of_notMem notT,g] at b
  have w := freq x
  omega

/-- Complete rank-at-most-three result when point multiplicity
in the generating system is at most three. -/
theorem cardinalityWeighted_generated_rank_three_multiplicity_three
    (H : Finset (Finset V)) (hused : (H.biUnion id).Nonempty)
    (rank : ∀ A∈H,A.card≤3)
    (freq : ∀ p : V,(H.filter (fun D => p∈D)).card≤3) :
    ∃ z∈H.biUnion id,0≤score (generatedFamily H) z := by
  apply cardinalityWeighted_generated_rank_three_reduce H hused rank
  intro J sub jn jr
  exact cardinalityWeighted_generated_triples_multiplicity_three J jn jr
    (fun p => (card_le_card (filter_subset_filter _ sub)).trans (freq p))

#print axioms generated_three_common_private_core
#print axioms cardinalityWeighted_generated_triples_multiplicity_three
#print axioms cardinalityWeighted_generated_rank_three_multiplicity_three
end UnionClosedBoundary
