import CardinalityGraphDerivedFamilies

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The middle edge is not the center of an induced four-vertex path:
any two exclusive neighbors on opposite sides must be adjacent. -/
def graphEdgeNoInducedPath (E : Finset V) (ends : V→Finset W) (u v : W) : Prop :=
  ∀ a b : W, a≠v → graphAdjacent E ends u a → ¬graphAdjacent E ends v a →
    b≠u → graphAdjacent E ends v b → ¬graphAdjacent E ends u b →
    graphAdjacent E ends a b

omit [DecidableEq V] in
private theorem graph_trim_edge
    (E : Finset V) (ends : V→Finset W) {u v : W}
    (uv : graphAdjacent E ends u v) (path : graphEdgeNoInducedPath E ends u v)
    (S : Finset W) (su : u∈S) (sv : v∈S) (live : graphNoIsolates E ends S) :
    ∃ R⊆S,graphNoIsolates E ends R ∧ ¬ ({u,v}:Finset W)⊆R ∧ R∪{u,v}=S := by
  classical
  let adj := graphAdjacent E ends
  have ne := uv.1
  have sy {a b : W} : adj a b→adj b a := graphAdjacent_symm E ends
  have eraseLive (x : W)
      (keep : ∀ a∈S,a≠x→adj a x→∃ b∈S,b≠x ∧ adj a b) :
      graphNoIsolates E ends (S.erase x) := by
    intro a aR
    obtain ⟨na,aS⟩ := mem_erase.mp aR
    obtain ⟨b,bS,e⟩ := live a aS
    by_cases bx : b=x
    · obtain ⟨c,cS,cx,ac⟩ := keep a aS na (bx ▸ e)
      exact ⟨c,mem_erase.mpr ⟨cx,cS⟩,ac⟩
    · exact ⟨b,mem_erase.mpr ⟨bx,bS⟩,e⟩
  by_cases left : ∃ a∈S,a≠v ∧ adj u a ∧ ¬adj v a
  · obtain ⟨a,aS,av,ua,va⟩ := left
    refine ⟨S.erase v,erase_subset _ _,eraseLive v ?_,?_ ,?_⟩
    · intro w _ wv wvEdge
      by_cases wu : w=u
      · exact ⟨a,aS,av,wu.symm ▸ ua⟩
      · by_cases uw : adj u w
        · exact ⟨u,su,ne,sy uw⟩
        · exact ⟨a,aS,av,sy (path a w av ua va wu (sy wvEdge) uw)⟩
    · intro h
      exact (notMem_erase v S) (h (mem_insert_of_mem (mem_singleton_self v)))
    · ext z
      simp only [mem_union,mem_erase,mem_insert,mem_singleton]
      constructor
      · exact fun h => h.elim And.right (fun e => e.elim (· ▸ su) (· ▸ sv))
      · intro zS
        by_cases zv : z=v
        · exact Or.inr (Or.inr zv)
        · exact Or.inl ⟨zv,zS⟩
  · have noL (a : W) (aS : a∈S) (av : a≠v) (ua : adj u a) : adj v a := by
      by_contra va
      exact left ⟨a,aS,av,ua,va⟩
    by_cases near : ∃ a∈S,a≠u ∧ a≠v ∧ (adj u a ∨ adj v a)
    · obtain ⟨a,aS,au,av,edge⟩ := near
      have va : adj v a := edge.elim (noL a aS av) id
      refine ⟨S.erase u,erase_subset _ _,eraseLive u ?_,?_,?_⟩
      · intro w wS _ wuEdge
        by_cases wv : w=v
        · exact ⟨a,aS,au,wv.symm ▸ va⟩
        · exact ⟨v,sv,ne.symm,sy (noL w wS wv (sy wuEdge))⟩
      · intro h
        exact (notMem_erase u S) (h (mem_insert_self _ _))
      · ext z
        simp only [mem_union,mem_erase,mem_insert,mem_singleton]
        constructor
        · exact fun h => h.elim And.right (fun e => e.elim (· ▸ su) (· ▸ sv))
        · intro zS
          by_cases zu : z=u
          · exact Or.inr (Or.inl zu)
          · exact Or.inl ⟨zu,zS⟩
    · let R := (S.erase u).erase v
      refine ⟨R,(erase_subset _ _).trans (erase_subset _ _),?_,?_,?_⟩
      · intro a aR
        obtain ⟨av,au,aS⟩ : a≠v ∧ a≠u ∧ a∈S := by
          simpa only [R,mem_erase] using aR
        obtain ⟨b,bS,e⟩ := live a aS
        have bu : b≠u := fun r => near ⟨a,aS,au,av,Or.inl (r ▸ sy e)⟩
        have bv : b≠v := fun r => near ⟨a,aS,au,av,Or.inr (r ▸ sy e)⟩
        exact ⟨b,mem_erase.mpr ⟨bv,mem_erase.mpr ⟨bu,bS⟩⟩,e⟩
      · intro h
        have w := h (mem_insert_of_mem (mem_singleton_self v))
        exact (mem_erase.mp w).1 rfl
      · ext z
        simp only [R,mem_union,mem_erase,mem_insert,mem_singleton]
        constructor
        · exact fun h => h.elim (fun w => w.2.2) (fun e => e.elim (· ▸ su) (· ▸ sv))
        · intro zS
          by_cases zu : z=u
          · exact Or.inr (Or.inl zu)
          by_cases zv : z=v
          · exact Or.inr (Or.inr zv)
          exact Or.inl ⟨zv,zu,zS⟩

/-- A graph-generated system has a weighted witness at every edge
which is not the middle edge of an induced four-vertex path.
There is no bound on vertex degree, edge multiplicity, or order. -/
theorem cardinalityWeighted_graph_edge_no_induced_path
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (pairs : ∀ e∈E,∃ a b : W,a≠b ∧ ends e={a,b})
    (x : V) (xE : x∈E) {u v : W} (uv : u≠v) (xe : ends x={u,v})
    (path : graphEdgeNoInducedPath E ends u v) :
    0≤score (graphDerivedFamily E ends T) x := by
  classical
  let F := graphDerivedFamily E ends T
  let live := graphLiveVertices E ends
  let miss := graphOmittedEdges E ends
  have frame (A : Finset V) (a : A∈F) : live A⊆T ∧ miss (live A)=A := by
    obtain ⟨S,s,rfl⟩ := mem_image.mp a
    exact ⟨(graphLive_of_omitted_subset E ends S).trans (mem_powerset.mp s),
      graphOmitted_of_live E ends S⟩
  have extn (A : Finset V) (h : A∈F ∧ x∉A) :
      ∃ B∈F,x∈B ∧ A⊆B ∧ (live B∪{u,v}=live A) := by
    obtain ⟨t,eq⟩ := frame A h.1
    have edge : x∈E\A := mem_sdiff.mpr ⟨xE,h.2⟩
    have su : u∈live A := mem_biUnion.mpr ⟨x,edge,xe.symm ▸ mem_insert_self _ _⟩
    have sv : v∈live A := mem_biUnion.mpr ⟨x,edge,xe.symm ▸ mem_insert_of_mem (mem_singleton_self v)⟩
    obtain ⟨R,sr,rLive,nEdge,restore⟩ := graph_trim_edge E ends ⟨uv,x,xE,xe⟩ path (live A) su sv
      (graphLiveVertices_no_isolates E ends pairs A)
    refine ⟨miss R,mem_image.mpr ⟨R,mem_powerset.mpr (sr.trans t),rfl⟩,?_,?_,?_⟩
    · exact mem_filter.mpr ⟨xE,fun s => nEdge (xe ▸ s)⟩
    · rw [←eq]
      intro y ya
      exact mem_filter.mpr ⟨(mem_filter.mp ya).1,fun ys => (mem_filter.mp ya).2 (ys.trans sr)⟩
    · rw [show live (miss R)=R from graphLive_of_omitted_no_isolates E ends R rLive]
      exact restore
  let g (A : Finset V) := if h : A∈F ∧ x∉A then Classical.choose (extn A h) else A
  have info (A : Finset V) (h : A∈F ∧ x∉A) :
      g A∈F ∧ x∈g A ∧ A⊆g A ∧ live (g A)∪{u,v}=live A := by
    simpa only [g,dif_pos h] using Classical.choose_spec (extn A h)
  apply score_nonnegative_of_strict_extension F x g
    (fun A a n => let q := info A ⟨a,n⟩; ⟨q.1,q.2.1,q.2.2.1⟩)
  intro A a B b eq
  have aa := mem_filter.mp a
  have bb := mem_filter.mp b
  have same := (info A aa).2.2.2.symm.trans
    ((congrArg (fun Q : Finset V => live Q∪{u,v}) eq).trans (info B bb).2.2.2)
  exact (frame A aa.1).2.symm.trans ((congrArg miss same).trans (frame B bb.1).2)

#print axioms cardinalityWeighted_graph_edge_no_induced_path
end UnionClosedBoundary
