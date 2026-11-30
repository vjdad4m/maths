import CardinalityPrivateEdgeLayers
import CardinalityLocalModuleRelabel

namespace UnionClosedBoundary
open Finset
variable {X E : Type*} [Fintype X] [Fintype E] [DecidableEq X] [DecidableEq E]

omit [Fintype X] in
private theorem private_edge_biUnion_generators (edge : E→Finset X) (S : Finset (X)) :
    (S.image (privateEdgeGenerator edge)).biUnion id=privateEdgeState edge S S := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨A,a,za⟩ := mem_biUnion.mp h
    obtain ⟨i,iS,rfl⟩ := mem_image.mp a
    cases z with
    | inl v =>
      rw [private_edge_state_gate]
      have e : v=i := mem_singleton.mp ((private_edge_state_gate edge {i} {i} v).mp za)
      exact e.symm ▸ iS
    | inr e =>
      rw [private_edge_state_edge]
      obtain ⟨v,ve⟩ := (private_edge_state_edge edge {i} {i} e).mp za
      obtain ⟨ee,z⟩ := mem_inter.mp ve
      exact ⟨v,mem_inter.mpr ⟨ee,(mem_singleton.mp z).symm ▸ iS⟩⟩
  · intro h
    cases z with
    | inl v =>
      exact mem_biUnion.mpr ⟨privateEdgeGenerator edge v,mem_image_of_mem _ ((private_edge_state_gate edge S S v).mp h),
        (private_edge_state_gate edge {v} {v} v).mpr (mem_singleton_self v)⟩
    | inr e =>
      obtain ⟨i,ie⟩ := (private_edge_state_edge edge S S e).mp h
      obtain ⟨ev,si⟩ := mem_inter.mp ie
      exact mem_biUnion.mpr ⟨privateEdgeGenerator edge i,mem_image_of_mem _ si,
        (private_edge_state_edge edge {i} {i} e).mpr ⟨i,mem_inter.mpr ⟨ev,mem_singleton_self _⟩⟩⟩

theorem private_edge_generated_states (edge : E→Finset X) :
    generatedFamily (privateEdgeModule edge) =
      (univ : Finset (X)).powerset.image (fun S => privateEdgeState edge S S) := by
  classical
  ext A
  constructor
  · intro a
    obtain ⟨T,t,rfl⟩ := mem_generatedFamily.mp a
    let S : Finset (X) := univ.filter (fun i => privateEdgeGenerator edge i∈T)
    have img : S.image (privateEdgeGenerator edge)=T := by
      ext A
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro h
        obtain ⟨i,iu,e⟩ := mem_image.mp (t h)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨iu,e.symm ▸ h⟩,e⟩
    refine mem_image.mpr ⟨S,mem_powerset.mpr (subset_univ _),?_⟩
    rw [←img,private_edge_biUnion_generators]
  · intro a
    obtain ⟨S,_,rfl⟩ := mem_image.mp a
    exact mem_generatedFamily.mpr ⟨S.image (privateEdgeGenerator edge),image_subset_image (subset_univ _),
      private_edge_biUnion_generators edge S⟩

omit [DecidableEq E] in
private theorem private_edge_gate_state (edge : E→Finset X) (Q : Finset (PrivateEdgeCoordinate X E)) (sub : Q⊆privateEdgeGateSet X E) :
    Q=privateEdgeState edge ∅ Q.toLeft := by
  ext z
  cases z with
  | inl i => simp
  | inr e =>
    have nQ : Sum.inr e∉Q := fun h => by simpa [privateEdgeGateSet] using sub h
    simp [nQ]

theorem private_edge_board_of_gate_plus_module (edge : E→Finset X)
    (Q A : Finset (PrivateEdgeCoordinate X E)) (q : Q⊆privateEdgeGateSet X E)
    (a : A∈generatedFamily (privateEdgeModule edge)) :
    Q∪A∈privateEdgeBoard edge := by
  rw [private_edge_generated_states] at a
  obtain ⟨S,_,rfl⟩ := mem_image.mp a
  apply (private_edge_mem_board edge _).mpr
  refine ⟨S,Q.toLeft∪S,subset_union_right,?_⟩
  rw [private_edge_gate_state edge Q q,private_edge_state_union,empty_union]
  simp [privateEdgeState]

/-- An intrinsic and ordinary local certificate for a private edge system. -/
def PrivateEdgeLaw (edge : E→Finset X) : Prop :=
  ∀ J : Finset (Finset (PrivateEdgeCoordinate X E)), J⊆privateEdgeBoard edge →
    (∀ A∈J,∀ C∈privateEdgeModule edge,A∪C∈J) →
      (0≤∑ A∈J,memberBlockScore (privateEdgePrivateSet X E) A) ∧
        (0≤∑ A∈J,gateImbalance (privateEdgePrivateSet X E) A)

/-- A certified private edge system works for arbitrary gate input
families, with no bound on the number of vertices, edges, or exterior generators. -/
theorem private_edge_module_local_law
    (edge : E→Finset X) (law : PrivateEdgeLaw edge) (J : Finset (Finset (PrivateEdgeCoordinate X E))) (sub : ∀ Q∈J,Q⊆privateEdgeGateSet X E) :
    let P := disjointFamilyProduct J (generatedFamily (privateEdgeModule edge))
    (0≤∑ A∈P,memberBlockScore (privateEdgePrivateSet X E) A) ∧
      (0≤∑ A∈P,gateImbalance (privateEdgePrivateSet X E) A) := by
  classical
  intro P
  apply law P
  · intro A a
    obtain ⟨Q,q,B,b,rfl⟩ := mem_familyUnionProduct.mp a
    exact private_edge_board_of_gate_plus_module edge Q B (sub Q q) b
  · intro A a B b
    obtain ⟨Q,q,C,c,rfl⟩ := mem_familyUnionProduct.mp a
    exact mem_familyUnionProduct.mpr ⟨Q,q,C∪B,
      generatedFamily_closed _ _ c _ (generatedFamily_contains b),(union_assoc _ _ _).symm⟩

variable {V : Type*} [DecidableEq V]

/-- Transfer a certified private edge system to arbitrary ambient order.
Each generator consists of its own gate and all incident private
edges. The exterior may use any gates but no private edges. -/
theorem cardinalityWeighted_generated_private_edge
    (edge : E→Finset X) (law : PrivateEdgeLaw edge) (nz : (privateEdgePrivateSet X E).Nonempty)
    (f : PrivateEdgeCoordinate X E↪V) (Ext : Finset (Finset V))
    (outside : ∀ A∈Ext,A∩((univ:Finset (PrivateEdgeCoordinate X E)).map f)⊆(privateEdgeGateSet X E).map f) :
    ∃ z∈(privateEdgePrivateSet X E).map f,
      0≤score (generatedFamily (Ext∪familyMap f (privateEdgeModule edge))) z := by
  classical
  let T : Finset (PrivateEdgeCoordinate X E) := univ
  refine generated_local_module_transfer Ext (familyMap f (privateEdgeModule edge)) (T.map f)
    ((privateEdgeGateSet X E).map f) ((privateEdgePrivateSet X E).map f)
    (map_subset_map.mpr (subset_univ _)) (nz.map) ?_ outside ?_
  · intro A a
    obtain ⟨P,_,rfl⟩ := mem_familyMap.mp a
    exact map_subset_map.mpr (subset_univ _)
  · intro J j
    rw [←familyMap_generated]
    exact local_module_balance_relabel f (generatedFamily (privateEdgeModule edge))
      (privateEdgeGateSet X E) (privateEdgePrivateSet X E) (private_edge_module_local_law edge law) J j

#print axioms private_edge_module_local_law
#print axioms cardinalityWeighted_generated_private_edge
end UnionClosedBoundary
