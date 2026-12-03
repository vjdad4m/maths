import MaximumMatchingAugment

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lift_induced_matching (S : Set V) [Fintype S] {M : Family S}
    (sub : M⊆edges (G.induce S)) (matchM : Matching M) :
    ∃ L : Family V,L⊆edges G ∧ Matching L ∧ L.card=M.card ∧
      ∀ p∈L,∀ x∈p,x∈S := by
  let j : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let k : Finset S ↪ Finset V := ⟨Finset.map j,Finset.map_injective j⟩
  let L : Family V := M.map k
  refine ⟨L,?_,?_,card_map _,?_⟩
  · intro p hp
    obtain ⟨p₀,hp₀,rfl⟩ := mem_map.mp hp
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' (G.induce S) _).mp (sub hp₀)
    exact (edge_iff' G _).mpr ⟨a.val,b.val,e,by simp [k,j]⟩
  · intro p hp q hq pq
    obtain ⟨p₀,hp₀,rfl⟩ := mem_map.mp hp
    obtain ⟨q₀,hq₀,rfl⟩ := mem_map.mp hq
    exact (Finset.disjoint_map j).mpr (matchM p₀ hp₀ q₀ hq₀ (fun e=>pq (congrArg k e)))
  · intro p hp x hx
    obtain ⟨p₀,_,rfl⟩ := mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property

theorem join_induced_matchings (S : Set V) [Fintype S] [Fintype (Sᶜ : Set V)]
    {A : Family S} {B : Family (Sᶜ : Set V)}
    (sa : A⊆edges (G.induce S)) (ma : Matching A)
    (sb : B⊆edges (G.induce Sᶜ)) (mb : Matching B) :
    ∃ M : Family V,M⊆edges G ∧ Matching M ∧ M.card=A.card+B.card := by
  obtain ⟨L,ls,lm,lc,lv⟩ := lift_induced_matching G S sa ma
  obtain ⟨R,rs,rm,rc,rv⟩ := lift_induced_matching G Sᶜ sb mb
  have LR (p : Finset V) (hp : p∈L) (q : Finset V) (hq : q∈R) : Disjoint p q :=
    Finset.disjoint_left.mpr fun x a b=>(rv q hq x b) (lv p hp x a)
  have d : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a,b,h,e⟩ := (edge_iff' G _).mp (ls hp)
    have mem : a∈p := e ▸ mem_insert_self _ _
    exact Finset.disjoint_left.mp (LR p hp p hq) mem mem
  refine ⟨L∪R,union_subset ls rs,?_,?_⟩
  · intro p hp q hq ne
    rcases mem_union.mp hp with l|r <;> rcases mem_union.mp hq with l'|r'
    · exact lm p l q l' ne
    · exact LR p l q r'
    · exact (LR q l' p r).symm
    · exact rm p r q r' ne
  · rw [card_union_of_disjoint d,lc,rc]

omit [DecidableEq V] in
theorem degree_induce_closed (S : Set V) [Fintype S]
    (closed : ∀ a∈S,∀ b,G.Adj a b → b∈S) (a : S) :
    (G.induce S).degree a=G.degree a.val := by
  let j : S↪V := ⟨Subtype.val,Subtype.val_injective⟩
  have E : ((G.induce S).neighborFinset a).map j = G.neighborFinset a.val := by
    ext x; constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_map.mp h
      exact (G.mem_neighborFinset _ _).mpr (((G.induce S).mem_neighborFinset _ _).mp hy)
    · intro h
      have e := (G.mem_neighborFinset _ _).mp h
      exact mem_map.mpr ⟨⟨x,closed a.val a.property x e⟩,((G.induce S).mem_neighborFinset _ _).mpr e,rfl⟩
  have q := congrArg Finset.card E
  simpa only [card_map,card_neighborFinset_eq_degree] using q

#print axioms join_induced_matchings
#print axioms degree_induce_closed
end MaximumMatchingAugment
