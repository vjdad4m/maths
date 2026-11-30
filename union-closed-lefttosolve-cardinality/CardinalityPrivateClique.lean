import CardinalityPrivateCliqueBalance
import CardinalityLocalModuleRelabel

namespace UnionClosedBoundary
open Finset

private theorem clique_biUnion_generators (n : ℕ) (S : Finset (Fin n)) :
    (S.image (cliqueGenerator n)).biUnion id=cliqueState n S S := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨A,a,za⟩ := mem_biUnion.mp h
    obtain ⟨i,iS,rfl⟩ := mem_image.mp a
    cases z with
    | inl v =>
      rw [clique_state_gate]
      have e : v=i := mem_singleton.mp ((clique_state_gate n {i} {i} v).mp za)
      exact e.symm ▸ iS
    | inr e =>
      rw [clique_state_edge]
      obtain ⟨v,ve⟩ := (clique_state_edge n {i} {i} e).mp za
      obtain ⟨edge,z⟩ := mem_inter.mp ve
      exact ⟨v,mem_inter.mpr ⟨edge,(mem_singleton.mp z).symm ▸ iS⟩⟩
  · intro h
    cases z with
    | inl v =>
      exact mem_biUnion.mpr ⟨cliqueGenerator n v,mem_image_of_mem _ ((clique_state_gate n S S v).mp h),
        (clique_state_gate n {v} {v} v).mpr (mem_singleton_self v)⟩
    | inr e =>
      obtain ⟨i,ie⟩ := (clique_state_edge n S S e).mp h
      obtain ⟨ev,si⟩ := mem_inter.mp ie
      exact mem_biUnion.mpr ⟨cliqueGenerator n i,mem_image_of_mem _ si,
        (clique_state_edge n {i} {i} e).mpr ⟨i,mem_inter.mpr ⟨ev,mem_singleton_self _⟩⟩⟩

theorem clique_generated_states (n : ℕ) :
    generatedFamily (cliqueModule n) =
      (univ : Finset (Fin n)).powerset.image (fun S => cliqueState n S S) := by
  classical
  ext A
  constructor
  · intro a
    obtain ⟨T,t,rfl⟩ := mem_generatedFamily.mp a
    let S : Finset (Fin n) := univ.filter (fun i => cliqueGenerator n i∈T)
    have img : S.image (cliqueGenerator n)=T := by
      ext A
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hi).2
      · intro h
        obtain ⟨i,iu,e⟩ := mem_image.mp (t h)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨iu,e.symm ▸ h⟩,e⟩
    refine mem_image.mpr ⟨S,mem_powerset.mpr (subset_univ _),?_⟩
    rw [←img,clique_biUnion_generators]
  · intro a
    obtain ⟨S,_,rfl⟩ := mem_image.mp a
    exact mem_generatedFamily.mpr ⟨S.image (cliqueGenerator n),image_subset_image (subset_univ _),
      clique_biUnion_generators n S⟩

private theorem clique_gate_state (n : ℕ) (Q : Finset (CliqueCoordinate n)) (sub : Q⊆cliqueGateSet n) :
    Q=cliqueState n ∅ Q.toLeft := by
  ext z
  cases z with
  | inl i => simp
  | inr e =>
    have nQ : Sum.inr e∉Q := fun h => by simpa [cliqueGateSet] using sub h
    simp [nQ]

theorem clique_board_of_gate_plus_module (n : ℕ)
    (Q A : Finset (CliqueCoordinate n)) (q : Q⊆cliqueGateSet n)
    (a : A∈generatedFamily (cliqueModule n)) :
    Q∪A∈cliqueBoard n := by
  rw [clique_generated_states] at a
  obtain ⟨S,_,rfl⟩ := mem_image.mp a
  apply (clique_mem_board n _).mpr
  refine ⟨S,Q.toLeft∪S,subset_union_right,?_⟩
  rw [clique_gate_state n Q q,clique_state_union,empty_union]
  simp [cliqueState]

/-- The private-clique module works for arbitrary gate input
families, with no bound on the clique size or exterior order. -/
theorem private_clique_module_local_law
    (n : ℕ) (hn : 4≤n) (J : Finset (Finset (CliqueCoordinate n))) (sub : ∀ Q∈J,Q⊆cliqueGateSet n) :
    let P := disjointFamilyProduct J (generatedFamily (cliqueModule n))
    (0≤∑ A∈P,memberBlockScore (cliquePrivateSet n) A) ∧
      (0≤∑ A∈P,gateImbalance (cliquePrivateSet n) A) := by
  classical
  intro P
  apply private_clique_stable_board_law n hn P
  · intro A a
    obtain ⟨Q,q,B,b,rfl⟩ := mem_familyUnionProduct.mp a
    exact clique_board_of_gate_plus_module n Q B (sub Q q) b
  · intro A a B b
    obtain ⟨Q,q,C,c,rfl⟩ := mem_familyUnionProduct.mp a
    exact mem_familyUnionProduct.mpr ⟨Q,q,C∪B,
      generatedFamily_closed _ _ c _ (generatedFamily_contains b),(union_assoc _ _ _).symm⟩

variable {V : Type*} [DecidableEq V]

/-- A clique of arbitrarily many generators is a forcing module.
Each generator consists of its own gate and all incident private
edges. The exterior may use any gates but no private edges. -/
theorem cardinalityWeighted_generated_private_clique
    (n : ℕ) (hn : 4≤n) (f : CliqueCoordinate n↪V) (E : Finset (Finset V))
    (outside : ∀ A∈E,A∩((univ:Finset (CliqueCoordinate n)).map f)⊆(cliqueGateSet n).map f) :
    ∃ z∈(cliquePrivateSet n).map f,
      0≤score (generatedFamily (E∪familyMap f (cliqueModule n))) z := by
  classical
  let T : Finset (CliqueCoordinate n) := univ
  have nz : (cliquePrivateSet n).Nonempty := by
    apply card_pos.mp
    rw [clique_private_card]
    exact Nat.choose_pos (by omega)
  refine generated_local_module_transfer E (familyMap f (cliqueModule n)) (T.map f)
    ((cliqueGateSet n).map f) ((cliquePrivateSet n).map f)
    (map_subset_map.mpr (subset_univ _)) (nz.map) ?_ outside ?_
  · intro A a
    obtain ⟨P,_,rfl⟩ := mem_familyMap.mp a
    exact map_subset_map.mpr (subset_univ _)
  · intro J j
    rw [←familyMap_generated]
    exact local_module_balance_relabel f (generatedFamily (cliqueModule n))
      (cliqueGateSet n) (cliquePrivateSet n) (private_clique_module_local_law n hn) J j

#print axioms private_clique_module_local_law
#print axioms cardinalityWeighted_generated_private_clique
end UnionClosedBoundary
