import CardinalityPrivateEdgeTransfer
import CardinalityFintypeTiedTransfer
import CardinalityGeneratedTiedExpansion

namespace UnionClosedBoundary
open Finset
variable {X E : Type*} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq E]
variable {V : Type*} [DecidableEq V]

def privateEdgeCoordinateWeights (i : PrivateEdgeCoordinate X E) : ℕ :=
  if i∈privateEdgePrivateSet X E then 1 else 0

private theorem private_edge_weighted_univ_restrict (w : PrivateEdgeCoordinate X E→ℤ) :
    (∑ i : PrivateEdgeCoordinate X E,(privateEdgeCoordinateWeights (X:=X) (E:=E) i:ℤ)*w i)=
      ∑ i∈privateEdgePrivateSet X E,w i := by
  calc
    _ = ∑ i : PrivateEdgeCoordinate X E,if i∈privateEdgePrivateSet X E then w i else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i∈privateEdgePrivateSet X E <;> simp [privateEdgeCoordinateWeights,h]
    _ = _ := by
      rw [←sum_filter]
      have set : (univ : Finset (PrivateEdgeCoordinate X E)).filter (·∈privateEdgePrivateSet X E)=privateEdgePrivateSet X E := by
        ext i
        simp
      rw [set]

theorem private_edge_finite_weighted (A : Finset (PrivateEdgeCoordinate X E)) :
    finiteWeightedIntrinsic (privateEdgeCoordinateWeights (X:=X) (E:=E)) A=memberBlockScore (privateEdgePrivateSet X E) A :=
  private_edge_weighted_univ_restrict (X:=X) (E:=E) (fun i => contribution i A)

theorem private_edge_finite_ordinary (A : Finset (PrivateEdgeCoordinate X E)) :
    finiteWeightedOrdinary (privateEdgeCoordinateWeights (X:=X) (E:=E)) A=gateImbalance (privateEdgePrivateSet X E) A := by
  unfold finiteWeightedOrdinary
  rw [private_edge_weighted_univ_restrict,sum_signed_hits]

/-- A certified private edge system remains a forcing module when all edge and
gate coordinates stand for indivisible blocks of arbitrary size. -/
theorem cardinalityWeighted_private_edge_tied_board
    (edge : E→Finset X) (law : PrivateEdgeLaw edge) (nz : (privateEdgePrivateSet X E).Nonempty) (F : Finset (Finset V))
    (B : PrivateEdgeCoordinate X E→Finset V) (rep : PrivateEdgeCoordinate X E→V)
    (repIn : ∀ i,rep i∈B i)
    (dis : (Set.univ : Set (PrivateEdgeCoordinate X E)).PairwiseDisjoint B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ i,(rep i∈A→B i⊆A) ∧ (rep i∉A→Disjoint A (B i)))
    (forced : ∀ S∈privateEdgeModule edge,S.biUnion B∈F)
    (board : ∀ A∈F,((univ:Finset (PrivateEdgeCoordinate X E)).filter (fun i => rep i∈A))∈privateEdgeBoard edge) :
    ∃ i : PrivateEdgeCoordinate X E,0≤score F (rep i) := by
  obtain ⟨i,inI⟩ := nz
  have p : 0<privateEdgeCoordinateWeights (X:=X) (E:=E) i := by simp [privateEdgeCoordinateWeights,inI]
  refine weighted_witness_from_finite_tied_board F B rep repIn dis (privateEdgeModule edge) (privateEdgeBoard edge)
    (privateEdgeCoordinateWeights (X:=X) (E:=E)) i p cl tied forced board ?_
  intro J j _ stable
  simpa only [private_edge_finite_weighted,private_edge_finite_ordinary] using
    law J j stable

private def privateEdgeProjection (f : PrivateEdgeCoordinate X E↪V) (A : Finset V) :
    Finset (PrivateEdgeCoordinate X E) := univ.filter (fun i => f i∈A)

/-- Generated version: the exterior generators may use arbitrary
subsets of the gate representatives but avoid all private edges. -/
theorem cardinalityWeighted_generated_tied_private_edge
    (edge : E→Finset X) (law : PrivateEdgeLaw edge) (nz : (privateEdgePrivateSet X E).Nonempty) (D : TiedExpansion V) (f : PrivateEdgeCoordinate X E↪V)
    (Ext : Finset (Finset V)) (fD : ∀ i,f i∈D.index)
    (subH : (Ext∪familyMap f (privateEdgeModule edge)).biUnion id⊆D.index)
    (outside : ∀ A∈Ext,A∩((univ:Finset (PrivateEdgeCoordinate X E)).map f)⊆(privateEdgeGateSet X E).map f) :
    ∃ z∈((univ:Finset (PrivateEdgeCoordinate X E)).map f),
      0≤score (D.family (Ext∪familyMap f (privateEdgeModule edge))) z := by
  classical
  let H := Ext∪familyMap f (privateEdgeModule edge)
  have d : (Set.univ : Set (PrivateEdgeCoordinate X E)).PairwiseDisjoint (fun i => D.block (f i)) :=
    fun i _ j _ ne => D.separated (fD i) (fD j) (fun h => ne (f.injective h))
  have forced (A : Finset (PrivateEdgeCoordinate X E)) (a : A∈privateEdgeModule edge) :
      A.biUnion (fun i => D.block (f i))∈D.family H := by
    rw [←blocks_biUnion_map f D.block]
    exact D.family_generator H (A.map f) (mem_union_right _ (mem_familyMap.mpr ⟨A,a,rfl⟩))
  have projectedGate (A : Finset V) (a : A∈generatedFamily Ext) :
      privateEdgeProjection f A⊆privateEdgeGateSet X E := by
    intro i m
    obtain ⟨S,s,rfl⟩ := mem_generatedFamily.mp a
    obtain ⟨R,r,ir⟩ := mem_biUnion.mp (mem_filter.mp m).2
    have rr := outside R (s r) (mem_inter.mpr ⟨ir,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩)
    obtain ⟨j,jJ,eq⟩ := mem_map.mp rr
    exact f.injective eq ▸ jJ
  have allowed (A : Finset V) (a : A∈D.family H) :
      privateEdgeProjection f A∈privateEdgeBoard edge := by
    obtain ⟨X,x,rfl⟩ := mem_image.mp a
    have ex : privateEdgeProjection f (D.expand X)=privateEdgeProjection f X := by
      ext i
      simpa only [privateEdgeProjection,mem_filter,mem_univ,true_and] using
        D.rep_mem_expand_iff X ((generatedFamily_support x).trans subH) (f i) (fD i)
    rw [ex]
    change X∈generatedFamily (Ext∪familyMap f (privateEdgeModule edge)) at x
    rw [generatedFamily_union_of_generators] at x
    obtain ⟨A,ha,B,b,rfl⟩ := mem_familyUnionProduct.mp x
    rw [←familyMap_generated] at b
    obtain ⟨C,c,rfl⟩ := mem_familyMap.mp b
    have proj : privateEdgeProjection f (A∪C.map f)=privateEdgeProjection f A∪C := by
      ext i
      simp [privateEdgeProjection]
    rw [proj]
    exact private_edge_board_of_gate_plus_module edge _ C (projectedGate A ha) c
  obtain ⟨i,good⟩ := cardinalityWeighted_private_edge_tied_board edge law nz (D.family H)
    (fun i => D.block (f i)) f (fun i => D.rep _ (fD i)) d (D.family_closed H)
    (fun A a i => D.family_tied H subH A a (f i) (fD i)) forced allowed
  exact ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,good⟩

#print axioms cardinalityWeighted_private_edge_tied_board
#print axioms cardinalityWeighted_generated_tied_private_edge
end UnionClosedBoundary
