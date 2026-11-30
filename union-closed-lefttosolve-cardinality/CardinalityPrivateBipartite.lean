import CardinalityPrivateBipartiteBalance
import CardinalityLocalModuleRelabel

namespace UnionClosedBoundary
open Finset

private theorem bip_biUnion_generators (a b : ℕ) (S : Finset (BipVertex a b)) :
    (S.image (bipGenerator a b)).biUnion id=bipState a b S S := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨A,aa,za⟩ := mem_biUnion.mp h
    obtain ⟨i,iS,rfl⟩ := mem_image.mp aa
    cases z with
    | inl v =>
      rw [bip_state_gate]
      have e : v=i := mem_singleton.mp ((bip_state_gate a b {i} {i} v).mp za)
      exact e.symm ▸ iS
    | inr e =>
      rw [bip_state_edge]
      rcases (bip_state_edge a b {i} {i} e).mp za with x|y
      · exact Or.inl ((mem_singleton.mp x).symm ▸ iS)
      · exact Or.inr ((mem_singleton.mp y).symm ▸ iS)
  · intro h
    cases z with
    | inl v =>
      exact mem_biUnion.mpr ⟨bipGenerator a b v,mem_image_of_mem _ ((bip_state_gate a b S S v).mp h),
        (bip_state_gate a b {v} {v} v).mpr (mem_singleton_self v)⟩
    | inr e =>
      rcases (bip_state_edge a b S S e).mp h with x|y
      · exact mem_biUnion.mpr ⟨bipGenerator a b (Sum.inl e.1),mem_image_of_mem _ x,
          (bip_state_edge a b {Sum.inl e.1} {Sum.inl e.1} e).mpr (Or.inl (mem_singleton_self _))⟩
      · exact mem_biUnion.mpr ⟨bipGenerator a b (Sum.inr e.2),mem_image_of_mem _ y,
          (bip_state_edge a b {Sum.inr e.2} {Sum.inr e.2} e).mpr (Or.inr (mem_singleton_self _))⟩

theorem bip_generated_states (a b : ℕ) :
    generatedFamily (bipModule a b) =
      (univ : Finset (BipVertex a b)).powerset.image (fun S => bipState a b S S) := by
  classical
  ext A
  constructor
  · intro m
    obtain ⟨T,t,rfl⟩ := mem_generatedFamily.mp m
    let S : Finset (BipVertex a b) := univ.filter (fun i => bipGenerator a b i∈T)
    have img : S.image (bipGenerator a b)=T := by
      ext A
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro h
        obtain ⟨i,iu,e⟩ := mem_image.mp (t h)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨iu,e.symm ▸ h⟩,e⟩
    refine mem_image.mpr ⟨S,mem_powerset.mpr (subset_univ _),?_⟩
    rw [←img,bip_biUnion_generators]
  · intro m
    obtain ⟨S,_,rfl⟩ := mem_image.mp m
    exact mem_generatedFamily.mpr ⟨S.image (bipGenerator a b),image_subset_image (subset_univ _),
      bip_biUnion_generators a b S⟩

private theorem bip_gate_state (a b : ℕ) (Q : Finset (BipCoordinate a b)) (sub : Q⊆bipGateSet a b) :
    Q=bipState a b ∅ Q.toLeft := by
  ext z
  cases z with
  | inl i => simp
  | inr e =>
    have nQ : Sum.inr e∉Q := fun h => by simpa [bipGateSet] using sub h
    simp [nQ]

theorem bip_board_of_gate_plus_module (a b : ℕ)
    (Q A : Finset (BipCoordinate a b)) (q : Q⊆bipGateSet a b)
    (m : A∈generatedFamily (bipModule a b)) :
    Q∪A∈bipBoard a b := by
  rw [bip_generated_states] at m
  obtain ⟨S,_,rfl⟩ := mem_image.mp m
  apply (bip_mem_board a b _).mpr
  refine ⟨S,Q.toLeft∪S,subset_union_right,?_⟩
  rw [bip_gate_state a b Q q,bip_state_union,empty_union]
  simp [bipState]

/-- The private complete bipartite module works for arbitrary gate
input families, for both side sizes at least four. -/
theorem private_bipartite_module_local_law
    (a b : ℕ) (ha : 4≤a) (hb : 4≤b) (J : Finset (Finset (BipCoordinate a b))) (sub : ∀ Q∈J,Q⊆bipGateSet a b) :
    let P := disjointFamilyProduct J (generatedFamily (bipModule a b))
    (0≤∑ A∈P,memberBlockScore (bipPrivateSet a b) A) ∧
      (0≤∑ A∈P,gateImbalance (bipPrivateSet a b) A) := by
  classical
  intro P
  apply private_bipartite_stable_board_law a b ha hb P
  · intro A aa
    obtain ⟨Q,q,B,bb,rfl⟩ := mem_familyUnionProduct.mp aa
    exact bip_board_of_gate_plus_module a b Q B (sub Q q) bb
  · intro A aa B bb
    obtain ⟨Q,q,C,c,rfl⟩ := mem_familyUnionProduct.mp aa
    exact mem_familyUnionProduct.mpr ⟨Q,q,C∪B,
      generatedFamily_closed _ _ c _ (generatedFamily_contains bb),(union_assoc _ _ _).symm⟩

variable {V : Type*} [DecidableEq V]

/-- A private complete bipartite module with both sides at least four
forces a weighted witness. Its generators use their own gates
and all incident private edges, at arbitrarily high rank. -/
theorem cardinalityWeighted_generated_private_bipartite
    (a b : ℕ) (ha : 4≤a) (hb : 4≤b) (f : BipCoordinate a b↪V) (E : Finset (Finset V))
    (outside : ∀ A∈E,A∩((univ:Finset (BipCoordinate a b)).map f)⊆(bipGateSet a b).map f) :
    ∃ z∈(bipPrivateSet a b).map f,
      0≤score (generatedFamily (E∪familyMap f (bipModule a b))) z := by
  classical
  let T : Finset (BipCoordinate a b) := univ
  have nz : (bipPrivateSet a b).Nonempty := by
    apply card_pos.mp
    rw [bip_private_card]
    exact Nat.mul_pos (by omega) (by omega)
  refine generated_local_module_transfer E (familyMap f (bipModule a b)) (T.map f)
    ((bipGateSet a b).map f) ((bipPrivateSet a b).map f)
    (map_subset_map.mpr (subset_univ _)) (nz.map) ?_ outside ?_
  · intro A aa
    obtain ⟨P,_,rfl⟩ := mem_familyMap.mp aa
    exact map_subset_map.mpr (subset_univ _)
  · intro J j
    rw [←familyMap_generated]
    exact local_module_balance_relabel f (generatedFamily (bipModule a b))
      (bipGateSet a b) (bipPrivateSet a b) (private_bipartite_module_local_law a b ha hb) J j

#print axioms private_bipartite_module_local_law
#print axioms cardinalityWeighted_generated_private_bipartite
end UnionClosedBoundary
