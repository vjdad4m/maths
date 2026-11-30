import CardinalityInjectiveAugmentation

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Complement of the induced-edge set. Edges are labelled and may
share an endpoint pair; labels are the ground points of the family. -/
def graphOmittedEdges (E : Finset V) (ends : V→Finset W) (S : Finset W) : Finset V :=
  E.filter (fun e => ¬ ends e⊆S)

def graphDerivedFamily (E : Finset V) (ends : V→Finset W) (T : Finset W) : Finset (Finset V) :=
  T.powerset.image (graphOmittedEdges E ends)

def graphStar (E : Finset V) (ends : V→Finset W) (u : W) : Finset V :=
  E.filter (fun e => u∈ends e)

theorem graphDerivedFamily_eq_star_unions (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (inside : ∀ x∈E,ends x⊆T) :
    graphDerivedFamily E ends T=generatedFamily (T.image (graphStar E ends)) := by
  classical
  have neg (S : Finset W) :
      graphOmittedEdges E ends S=(T\S).biUnion (graphStar E ends) := by
    ext x
    simp only [graphOmittedEdges,graphStar,mem_filter,mem_biUnion,mem_sdiff,Finset.subset_iff]
    constructor
    · intro h
      obtain ⟨xE,n⟩ := h
      push Not at n
      obtain ⟨v,vx,vS⟩ := n
      exact ⟨v,⟨inside x xE vx,vS⟩,xE,vx⟩
    · rintro ⟨v,⟨_,vS⟩,xE,vx⟩
      exact ⟨xE,fun a => vS (a vx)⟩
  have flatten (K : Finset W) :
      (K.image (graphStar E ends)).biUnion id=K.biUnion (graphStar E ends) := by
    ext x
    simp only [mem_biUnion,mem_image,id_eq]
    constructor
    · rintro ⟨B,⟨v,vK,rfl⟩,b⟩
      exact ⟨v,vK,b⟩
    · rintro ⟨v,vK,b⟩
      exact ⟨graphStar E ends v,⟨v,vK,rfl⟩,b⟩
  ext A
  constructor
  · intro a
    obtain ⟨S,_,rfl⟩ := mem_image.mp a
    refine mem_generatedFamily.mpr ⟨(T\S).image (graphStar E ends),image_subset_image sdiff_subset,?_⟩
    rw [flatten]
    exact (neg S).symm
  · intro a
    obtain ⟨U,uh,rfl⟩ := mem_generatedFamily.mp a
    let K := T.filter (fun v => graphStar E ends v∈U)
    have kT : K⊆T := filter_subset _ _
    have img : K.image (graphStar E ends)=U := by
      ext B
      constructor
      · intro b
        obtain ⟨v,vk,rfl⟩ := mem_image.mp b
        exact (mem_filter.mp vk).2
      · intro b
        obtain ⟨v,vT,ev⟩ := mem_image.mp (uh b)
        exact mem_image.mpr ⟨v,mem_filter.mpr ⟨vT,ev.symm ▸ b⟩,ev⟩
    refine mem_image.mpr ⟨T\K,mem_powerset.mpr sdiff_subset,?_⟩
    rw [neg (T\K),Finset.sdiff_sdiff_eq_self kT,←img,flatten]

/-- Canonical vertex set reconstructed from the edges not omitted. -/
def graphLiveVertices (E : Finset V) (ends : V→Finset W) (A : Finset V) : Finset W :=
  (E\A).biUnion ends

def graphAdjacent (E : Finset V) (ends : V→Finset W) (a b : W) : Prop :=
  a≠b ∧ ∃ e∈E,ends e={a,b}

omit [DecidableEq V] in
theorem graphAdjacent_symm (E : Finset V) (ends : V→Finset W) {a b : W}
    (h : graphAdjacent E ends a b) : graphAdjacent E ends b a := by
  obtain ⟨n,e,ee,rfl'⟩ := h
  exact ⟨n.symm,e,ee,rfl'.trans (by ext x; simp [or_comm])⟩

def graphNoIsolates (E : Finset V) (ends : V→Finset W) (S : Finset W) : Prop :=
  ∀ a∈S,∃ b∈S,graphAdjacent E ends a b

theorem graphLive_of_omitted_subset (E : Finset V) (ends : V→Finset W) (S : Finset W) :
    graphLiveVertices E ends (graphOmittedEdges E ends S)⊆S := by
  classical
  intro v vm
  obtain ⟨e,ee,ve⟩ := mem_biUnion.mp vm
  obtain ⟨eE,eN⟩ := mem_sdiff.mp ee
  have le : ends e⊆S := by
    by_contra n
    exact eN (mem_filter.mpr ⟨eE,n⟩)
  exact le ve

theorem graphOmitted_of_live (E : Finset V) (ends : V→Finset W) (S : Finset W) :
    graphOmittedEdges E ends (graphLiveVertices E ends (graphOmittedEdges E ends S))=
      graphOmittedEdges E ends S := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨eE,n⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨eE,fun q => n ?_⟩
    have nS : e∈E\graphOmittedEdges E ends S := mem_sdiff.mpr
      ⟨eE,fun a => (mem_filter.mp a).2 q⟩
    exact fun v vE => mem_biUnion.mpr ⟨e,nS,vE⟩
  · intro h
    obtain ⟨eE,n⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨eE,fun q => n (q.trans (graphLive_of_omitted_subset E ends S))⟩

theorem graphLiveVertices_no_isolates (E : Finset V) (ends : V→Finset W)
    (pairs : ∀ e∈E,∃ a b : W,a≠b ∧ ends e={a,b}) (A : Finset V) :
    graphNoIsolates E ends (graphLiveVertices E ends A) := by
  classical
  intro a aa
  obtain ⟨e,ee,ae⟩ := mem_biUnion.mp aa
  obtain ⟨u,v,uv,eq⟩ := pairs e (mem_sdiff.mp ee).1
  rw [eq,mem_insert,mem_singleton] at ae
  rcases ae with rfl|rfl
  · exact ⟨v,mem_biUnion.mpr ⟨e,ee,eq.symm ▸ mem_insert_of_mem (mem_singleton_self v)⟩,
      uv,e,(mem_sdiff.mp ee).1,eq⟩
  · exact ⟨u,mem_biUnion.mpr ⟨e,ee,eq.symm ▸ mem_insert_self _ _⟩,
      graphAdjacent_symm E ends ⟨uv,e,(mem_sdiff.mp ee).1,eq⟩⟩

theorem graphLive_of_omitted_no_isolates (E : Finset V) (ends : V→Finset W) (S : Finset W)
    (live : graphNoIsolates E ends S) :
    graphLiveVertices E ends (graphOmittedEdges E ends S)=S := by
  classical
  apply Subset.antisymm (graphLive_of_omitted_subset E ends S)
  intro a aS
  obtain ⟨b,bS,_,e,eE,eq⟩ := live a aS
  have sub : ends e⊆S := by
    rw [eq]
    exact insert_subset aS (singleton_subset_iff.mpr bS)
  exact mem_biUnion.mpr ⟨e,mem_sdiff.mpr ⟨eE,fun m => (mem_filter.mp m).2 sub⟩,
    eq.symm ▸ mem_insert_self _ _⟩

#print axioms graphDerivedFamily_eq_star_unions
#print axioms graphLive_of_omitted_no_isolates
end UnionClosedBoundary
