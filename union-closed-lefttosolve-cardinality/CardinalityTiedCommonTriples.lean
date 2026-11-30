import CardinalityRankThree
import CardinalityTiedLocalTransfer

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem biUnion_map_block {W : Type*} [DecidableEq W] (e : W↪V)
    (A : Finset W) (B : V→Finset V) :
    (A.map e).biUnion B=A.biUnion (fun i => B (e i)) := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨v,vh,zv⟩ := mem_biUnion.mp h
    obtain ⟨i,ia,rfl⟩ := mem_map.mp vh
    exact mem_biUnion.mpr ⟨i,ia,zv⟩
  · intro h
    obtain ⟨i,ia,hz⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨e i,mem_map.mpr ⟨i,ia,rfl⟩,hz⟩

/-- Three distinct triples of tied blocks sharing a block force a
weighted witness, even if the blocks have unequal and unbounded size. -/
theorem cardinalityWeighted_three_common_tied_triples
    (F : Finset (Finset V)) (T : Fin 3→Finset V) (B : V→Finset V)
    (rep : ∀ i∈threeSupport T,i∈B i) (dis : (↑(threeSupport T) : Set V).PairwiseDisjoint B)
    (inF : ∀ i,(T i).biUnion B∈F) (rank : ∀ i,(T i).card=3) (distinct : Function.Injective T)
    (p : V) (common : ∀ i,p∈T i)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i∈threeSupport T,(i∈A→B i⊆A) ∧ (i∉A→Disjoint A (B i))) :
    ∃ x∈threeSupport T,0≤score F x := by
  classical
  obtain ⟨c,ca,ce⟩ := admissible_count_of_common_triples T rank distinct p common
  obtain ⟨m,q,mc⟩ := classify_three_common_count_patterns c ca
  let S := commonShapeRoots m q
  have counts (j : Fin 7) : threeRegionCount S j=threeRegionCount T j :=
    (mc j).symm.trans (ce j)
  obtain ⟨e,roots⟩ := three_relabel_of_region_counts S T (common_shape_uses_all_points m q) counts
  have used (i : Fin (commonShapeOrder m)) : e i∈threeSupport T := by
    obtain ⟨j,_,h⟩ := mem_biUnion.mp (common_shape_uses_all_points m q i)
    have h' : e i∈T j := by
      rw [←roots j]
      exact mem_map.mpr ⟨i,h,rfl⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,h'⟩
  let M := (univ:Finset (Fin 3)).image S
  have forced : ∀ A∈M,A.biUnion (fun i => B (e i))∈F := by
    intro A a
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    rw [←biUnion_map_block,roots]
    exact inF i
  obtain ⟨weights,i₀,positive,law⟩ := vaughan_weighted_common_shape_law m q
  have di : (Set.univ : Set (Fin (commonShapeOrder m))).PairwiseDisjoint (fun i => B (e i)) :=
    fun i _ j _ ne => dis (used i) (used j) (fun eq => ne (e.injective eq))
  obtain ⟨i,ok⟩ := weighted_witness_from_forced_tied_blocks F (fun i => B (e i)) e
    (fun i => rep (e i) (used i)) di M weights i₀ positive cl
    (fun A a i => tied A a (e i) (used i)) forced law
  exact ⟨e i,used i,ok⟩

#print axioms cardinalityWeighted_three_common_tied_triples
end UnionClosedBoundary
