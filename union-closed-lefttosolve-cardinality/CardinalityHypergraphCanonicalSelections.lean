import CardinalityGraphIsolateBudget

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- A selected vertex is supported if at least one entire incident
hyperedge is selected. Sets of supported vertices canonically encode
the induced hyperedge subsets, even for repeated edge labels. -/
def hyperSupported (E : Finset V) (ends : V→Finset W) (S : Finset W) : Prop :=
  ∀ x∈S,∃ e∈E,x∈ends e∧ends e⊆S

noncomputable def hyperBadSelections (E : Finset V) (ends : V→Finset W) (T : Finset W) :
    Finset (Finset W) := by
  classical
  exact T.powerset.filter (fun S => ¬hyperSupported E ends S)

theorem hyper_live_supported (E : Finset V) (ends : V→Finset W) (A : Finset V) :
    hyperSupported E ends (graphLiveVertices E ends A) := by
  intro x hx
  obtain ⟨e,ep,xE⟩ := mem_biUnion.mp hx
  exact ⟨e,(mem_sdiff.mp ep).1,xE,fun y ye => mem_biUnion.mpr ⟨e,ep,ye⟩⟩

theorem hyper_live_exact_of_supported (E : Finset V) (ends : V→Finset W) (S : Finset W)
    (g : hyperSupported E ends S) :
    graphLiveVertices E ends (graphOmittedEdges E ends S)=S := by
  apply Subset.antisymm (graphLive_of_omitted_subset E ends S)
  intro x hx
  obtain ⟨e,ep,xE,eS⟩ := g x hx
  exact mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨ep,fun om => (mem_filter.mp om).2 eS⟩,xE⟩

theorem hyper_sum_by_supported_selections
    (E : Finset V) (ends : V→Finset W) (T : Finset W) (f : Finset V→ℤ) :
    (∑ A∈graphDerivedFamily E ends T,f A)+
      (∑ S∈hyperBadSelections E ends T,f (graphOmittedEdges E ends S)) =
      ∑ S∈T.powerset,f (graphOmittedEdges E ends S) := by
  classical
  let Good := T.powerset.filter (hyperSupported E ends)
  have first : Good.image (graphOmittedEdges E ends)=graphDerivedFamily E ends T := by
    ext A
    constructor
    · intro h
      obtain ⟨S,s,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_filter.mp s).1
    · intro h
      obtain ⟨S,s,rfl⟩ := mem_image.mp h
      let R := graphLiveVertices E ends (graphOmittedEdges E ends S)
      have nt : R⊆T := (graphLive_of_omitted_subset E ends S).trans (mem_powerset.mp s)
      exact mem_image.mpr ⟨R,mem_filter.mpr ⟨mem_powerset.mpr nt,hyper_live_supported E ends _⟩,
        graphOmitted_of_live E ends S⟩
  have inj : Set.InjOn (graphOmittedEdges E ends) (↑Good : Set (Finset W)) := by
    intro A a B b eq
    have l := hyper_live_exact_of_supported E ends A (mem_filter.mp a).2
    have r := hyper_live_exact_of_supported E ends B (mem_filter.mp b).2
    rw [eq,r] at l
    exact l.symm
  rw [←first,sum_image inj]
  exact sum_filter_add_sum_filter_not _ _ _

omit [DecidableEq V] in
theorem hyper_bad_eq_graph_bad
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (pairs : ∀ e∈E,(ends e).card=2) :
    hyperBadSelections E ends T=graphBadSelections E ends T := by
  classical
  have equivalent (S : Finset W) : hyperSupported E ends S↔graphNoIsolates E ends S := by
    constructor
    · intro s x hx
      obtain ⟨e,ep,xe,eS⟩ := s x hx
      obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (pairs e ep)
      rw [eq,mem_insert,mem_singleton] at xe
      rcases xe with rfl|rfl
      · exact ⟨b,eS (eq.symm ▸ mem_insert_of_mem (mem_singleton_self b)),ne,e,ep,eq⟩
      · exact ⟨a,eS (eq.symm ▸ mem_insert_self a _),graphAdjacent_symm E ends ⟨ne,e,ep,eq⟩⟩
    · intro s x hx
      obtain ⟨y,hy,_,e,ep,eq⟩ := s x hx
      exact ⟨e,ep,eq.symm ▸ mem_insert_self _ _,by rw [eq]; exact insert_subset hx (singleton_subset_iff.mpr hy)⟩
  ext S
  simp [hyperBadSelections,graphBadSelections,equivalent]

#print axioms hyper_sum_by_supported_selections
#print axioms hyper_bad_eq_graph_bad
end UnionClosedBoundary
