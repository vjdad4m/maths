import CardinalityDisjointBooleanAvoidance
import CardinalityHypergraphUniformScores
import CardinalityDisjointFamilyProduct

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem center_avoidance_count (T : Finset W) (x : W) (xt : x∈T)
    (P : Finset (Finset W)) (inside : ∀ U∈P,U⊆T.erase x) :
    (T.powerset.filter (fun S => x∈S∧∀ U∈P,¬U⊆S)).card=
      (booleanAvoid (T.erase x) P id).card := by
  classical
  let A := booleanAvoid (T.erase x) P id
  have inv : A.image (insert x)=T.powerset.filter (fun S => x∈S∧∀ U∈P,¬U⊆S) := by
    ext S
    constructor
    · intro h
      obtain ⟨U,u,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := (mem_boolean_avoid _ _ _ _).mp u
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset xt (a.trans (erase_subset x T))),
        mem_insert_self _ _,?_⟩
      intro V pv v
      apply b V pv
      intro y yv
      rcases mem_insert.mp (v yv) with eq|p
      · exact False.elim ((mem_erase.mp (inside V pv yv)).1 eq)
      · exact p
    · intro h
      obtain ⟨p,q,r⟩ := mem_filter.mp h
      refine mem_image.mpr ⟨S.erase x,(mem_boolean_avoid _ _ _ _).mpr ⟨?_,?_⟩,insert_erase q⟩
      · intro y h
        obtain ⟨n,y⟩ := mem_erase.mp h
        exact mem_erase.mpr ⟨n,mem_powerset.mp p y⟩
      · intro V vp h
        exact r V vp (h.trans (erase_subset x S))
  have inj : Set.InjOn (insert x) (↑A : Set (Finset W)) := by
    intro R r S s eq
    have free (U : Finset W) (u : U∈A) : x∉U :=
      fun h => (mem_erase.mp ((mem_boolean_avoid _ _ _ _).mp u |>.1 h)).1 rfl
    have e (U : Finset W) (u : U∈A) : (insert x U).erase x=U := by simp [free U u]
    exact (e R r).symm.trans ((congrArg (fun U : Finset W => U.erase x) eq).trans (e S s))
  rw [←inv,card_image_of_injOn inj]

def hyperPetalFailureCount (T : Finset W) (P : Finset (Finset W)) : ℕ :=
  2^(T.card-1-∑ U∈P,U.card)*∏ U∈P,(2^U.card-1)

omit [DecidableEq V] in
/-- A union bound for unsupported selections, where each vertex has an
arbitrary indexed local sunflower of incident edges. Petals can have
different sizes, and no disjointness between different centers is needed. -/
theorem hyper_bad_selection_sunflower_bound
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (P : W→Finset (Finset W))
    (inside : ∀ x∈T,∀ U∈P x,U⊆T.erase x)
    (dis : ∀ x∈T,∀ U∈P x,∀ Q∈P x,U≠Q→Disjoint U Q)
    (edges : ∀ x∈T,∀ U∈P x,∃ e∈E,ends e=insert x U) :
    (hyperBadSelections E ends T).card≤∑ x∈T,hyperPetalFailureCount T (P x) := by
  classical
  let B (x : W) := T.powerset.filter (fun S => x∈S∧∀ U∈P x,¬U⊆S)
  have sub : hyperBadSelections E ends T⊆T.biUnion B := by
    intro S h
    have uns : ¬hyperSupported E ends S := (mem_filter.mp h).2
    unfold hyperSupported at uns
    push Not at uns
    obtain ⟨x,xS,uns⟩ := uns
    have xT := (mem_powerset.mp (mem_filter.mp h).1) xS
    refine mem_biUnion.mpr ⟨x,xT,mem_filter.mpr ⟨(mem_filter.mp h).1,xS,?_⟩⟩
    intro U up le
    obtain ⟨e,ee,eq⟩ := edges x xT U up
    apply uns e ee (eq.symm ▸ mem_insert_self _ _)
    rw [eq]
    exact insert_subset xS le
  calc
    _ ≤ (T.biUnion B).card := card_le_card sub
    _ ≤ ∑ x∈T,(B x).card := card_biUnion_le
    _ = _ := by
      apply sum_congr rfl
      intro x xt
      unfold B hyperPetalFailureCount
      rw [center_avoidance_count T x xt (P x) (inside x xt),
        card_boolean_avoid_disjoint (T.erase x) (P x) id (inside x xt) (dis x xt),
        card_erase_of_mem xt]
      rfl

/-- The weighted and ordinary balances pass to a product with arbitrary
generators on a disjoint set of points. -/
theorem cardinalityWeighted_every_hypergraph_edge_of_budget
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card)
    (budget : 4*(hyperBadSelections E ends T).card≤2^T.card)
    (Ext : Finset (Finset V)) (privacy : ∀ A∈Ext,Disjoint E A)
    (x : V) (hx : x∈E) :
    0≤score (generatedFamily ((T.image (graphStar E ends))∪Ext)) x := by
  classical
  let G := graphDerivedFamily E ends T
  let J := generatedFamily Ext
  let Q := Ext.biUnion id
  have d : Disjoint E Q := by
    refine disjoint_left.mpr (fun x xe h => ?_)
    obtain ⟨A,a,xA⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (privacy A a) xe xA
  have g (A : Finset V) (a : A∈G) : A⊆E := by
    obtain ⟨S,_,rfl⟩ := mem_image.mp a
    exact graph_omitted_subset E ends S
  obtain ⟨w,o⟩ := hyper_every_edge_of_bad_selection_budget E ends T p budget x hx
  rw [generatedFamily_union_of_generators,←graphDerivedFamily_eq_star_unions E ends T (fun e he => (p e he).1)]
  exact score_nonnegative_disjoint_family_product G J E Q d g (fun A a => generatedFamily_support a) x hx w o

theorem cardinalityWeighted_every_hypergraph_edge_of_sunflowers
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ 2≤(ends e).card)
    (P : W→Finset (Finset W))
    (inside : ∀ x∈T,∀ U∈P x,U⊆T.erase x)
    (dis : ∀ x∈T,∀ U∈P x,∀ Q∈P x,U≠Q→Disjoint U Q)
    (edges : ∀ x∈T,∀ U∈P x,∃ e∈E,ends e=insert x U)
    (budget : 4*(∑ x∈T,hyperPetalFailureCount T (P x))≤2^T.card)
    (Ext : Finset (Finset V)) (privacy : ∀ A∈Ext,Disjoint E A)
    (x : V) (hx : x∈E) :
    0≤score (generatedFamily ((T.image (graphStar E ends))∪Ext)) x :=
  cardinalityWeighted_every_hypergraph_edge_of_budget E ends T p
    ((Nat.mul_le_mul_left 4 (hyper_bad_selection_sunflower_bound E ends T P inside dis edges)).trans budget)
    Ext privacy x hx

theorem cardinalityWeighted_every_log_degree_graph_edge
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2)
    (d : ℕ) (many : 2*T.card≤2^d) (dT : d+1≤T.card)
    (mindeg : ∀ x∈T,d≤(graphLocalNeighbors E ends T x).card)
    (Ext : Finset (Finset V)) (privacy : ∀ A∈Ext,Disjoint E A)
    (x : V) (hx : x∈E) :
    0≤score (generatedFamily ((T.image (graphStar E ends))∪Ext)) x := by
  apply cardinalityWeighted_every_hypergraph_edge_of_budget E ends T
    (fun e he => ⟨(p e he).1,(p e he).2.ge⟩) _ Ext privacy x hx
  rw [hyper_bad_eq_graph_bad E ends T (fun e he => (p e he).2)]
  exact graph_log_degree_isolate_budget E ends T d many dT mindeg

#print axioms hyper_bad_selection_sunflower_bound
#print axioms cardinalityWeighted_every_hypergraph_edge_of_sunflowers
#print axioms cardinalityWeighted_every_log_degree_graph_edge
end UnionClosedBoundary
