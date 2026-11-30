import CardinalityGraphUniformMoments
import CardinalityDisjointFamilyProduct

namespace UnionClosedBoundary
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem graph_sum_by_good_selections
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2) (f : Finset V→ℤ) :
    (∑ A∈graphDerivedFamily E ends T,f A)+
      (∑ S∈graphBadSelections E ends T,f (graphOmittedEdges E ends S)) =
      ∑ S∈T.powerset,f (graphOmittedEdges E ends S) := by
  classical
  let Good := T.powerset.filter (graphNoIsolates E ends)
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
      have pairs (e : V) (ee : e∈E) : ∃ a b : W,a≠b∧ends e={a,b} := card_eq_two.mp (p e ee).2
      refine mem_image.mpr ⟨R,mem_filter.mpr
        ⟨mem_powerset.mpr nt,graphLiveVertices_no_isolates E ends pairs _⟩,?_⟩
      exact graphOmitted_of_live E ends S
  have inj : Set.InjOn (graphOmittedEdges E ends) (↑Good : Set (Finset W)) := by
    intro A a B b eq
    have l := graphLive_of_omitted_no_isolates E ends A (mem_filter.mp a).2
    have r := graphLive_of_omitted_no_isolates E ends B (mem_filter.mp b).2
    rw [eq,r] at l
    exact l.symm
  rw [←first,sum_image inj]
  exact sum_filter_add_sum_filter_not _ _ _

omit [DecidableEq V] in
private theorem graph_bad_sum_cap (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (f : Finset V→ℤ) (bound : ℤ) (cap : ∀ A⊆E,f A≤bound) :
    (∑ S∈graphBadSelections E ends T,f (graphOmittedEdges E ends S)) ≤
      ((graphBadSelections E ends T).card:ℤ)*bound := by
  calc
    _ ≤ ∑ _S∈graphBadSelections E ends T,bound :=
      sum_le_sum (fun S _ => cap _ (graph_omitted_subset E ends S))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- In an edge-generated dual graph, the exact uniform-vertex proof
can discard all selections with isolated vertices if they comprise
at most a quarter of the Boolean cube. Parallel edge labels are allowed. -/
theorem graph_weighted_balance_of_isolate_budget
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2) (t : 2≤T.card) (pe : 2≤E.card)
    (thin : 4*(graphBadSelections E ends T).card≤2^T.card) :
    (0≤∑ A∈graphDerivedFamily E ends T,memberBlockScore E A) ∧
      (0≤∑ A∈graphDerivedFamily E ends T,gateImbalance E A) := by
  let N := (2:ℤ)^T.card
  let B : ℤ := (graphBadSelections E ends T).card
  let P : ℤ := E.card
  have h : 4*B≤N := by dsimp [B,N]; exact_mod_cast thin
  have p0 : 0≤P := Int.natCast_nonneg _
  have b0 : 0≤B := Int.natCast_nonneg _
  constructor
  · let f := memberBlockScore E
    let full := ∑ S∈T.powerset,f (graphOmittedEdges E ends S)
    let good := ∑ A∈graphDerivedFamily E ends T,f A
    let bad := ∑ S∈graphBadSelections E ends T,f (graphOmittedEdges E ends S)
    have partition : good+bad=full := graph_sum_by_good_selections E ends T p f
    have main : P^2*N≤4*full := graph_uniform_weighted E ends T p t pe
    have cap : bad≤B*P^2 := graph_bad_sum_cap E ends T f (P^2) (graph_score_upper E)
    have h' := Int.mul_le_mul_of_nonneg_right h (show 0≤P^2 from sq_nonneg _)
    change 0≤good
    nlinarith only [partition,main,cap,h']
  · let f := gateImbalance E
    let full := ∑ S∈T.powerset,f (graphOmittedEdges E ends S)
    let good := ∑ A∈graphDerivedFamily E ends T,f A
    let bad := ∑ S∈graphBadSelections E ends T,f (graphOmittedEdges E ends S)
    have partition : good+bad=full := graph_sum_by_good_selections E ends T p f
    have main : 2*full=P*N := graph_uniform_ordinary E ends T p t
    have cap : bad≤B*P := graph_bad_sum_cap E ends T f P (graph_ordinary_upper E)
    have h' := Int.mul_le_mul_of_nonneg_right h p0
    have h'' := Int.mul_nonneg b0 p0
    change 0≤good
    nlinarith only [partition,main,cap,h',h'']

theorem graph_weighted_balance_of_log_degree
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2) (t : 2≤T.card) (pe : 2≤E.card)
    (d : ℕ) (many : 2*T.card≤2^d) (dT : d+1≤T.card)
    (mindeg : ∀ x∈T,d≤(graphLocalNeighbors E ends T x).card) :
    (0≤∑ A∈graphDerivedFamily E ends T,memberBlockScore E A) ∧
      (0≤∑ A∈graphDerivedFamily E ends T,gateImbalance E A) :=
  graph_weighted_balance_of_isolate_budget E ends T p t pe
    (graph_log_degree_isolate_budget E ends T d many dT mindeg)

private theorem graph_balanced_disjoint_factor
    (G J : Finset (Finset V)) (E Q : Finset V) (dis : Disjoint E Q)
    (gE : ∀ A∈G,A⊆E) (jq : ∀ A∈J,A⊆Q)
    (w : 0≤∑ A∈G,memberBlockScore E A) (o : 0≤∑ A∈G,gateImbalance E A) :
    0≤∑ x∈E,score (disjointFamilyProduct G J) x := by
  have each (x : V) (xe : x∈E) := score_disjoint_family_product G J E Q dis gE jq x xe
  rw [sum_congr rfl each,sum_add_distrib,←mul_sum,←mul_sum]
  have a : (∑ x∈E,score G x)=∑ A∈G,memberBlockScore E A := by
    unfold score memberBlockScore
    exact sum_comm
  have b : (∑ x∈E,∑ A∈G,if x∈A then (1:ℤ) else -1)=∑ A∈G,gateImbalance E A := by
    rw [sum_comm]
    exact sum_congr rfl (fun A _ => sum_signed_hits E A)
  rw [a,b]
  exact add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) w)
    (Int.mul_nonneg (sum_nonneg (fun A _ => Int.natCast_nonneg _)) o)

/-- A logarithmic minimum degree suffices for the weighted inequality
on dual graph systems, also with arbitrary disjoint exterior generators. -/
theorem cardinalityWeighted_generated_log_degree_graph
    (E : Finset V) (ends : V→Finset W) (T : Finset W)
    (p : ∀ e∈E,ends e⊆T ∧ (ends e).card=2) (t : 2≤T.card) (pe : 2≤E.card)
    (d : ℕ) (many : 2*T.card≤2^d) (dT : d+1≤T.card)
    (mindeg : ∀ x∈T,d≤(graphLocalNeighbors E ends T x).card)
    (Ext : Finset (Finset V)) (privacy : ∀ A∈Ext,Disjoint E A) :
    ∃ z∈E,0≤score (generatedFamily ((T.image (graphStar E ends))∪Ext)) z := by
  classical
  let D := graphDerivedFamily E ends T
  let J := generatedFamily Ext
  let Q := Ext.biUnion id
  have dq : Disjoint E Q := by
    refine disjoint_left.mpr (fun x xe h => ?_)
    obtain ⟨A,a,xA⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (privacy A a) xe xA
  have gde (A : Finset V) (a : A∈D) : A⊆E := by
    obtain ⟨S,_,rfl⟩ := mem_image.mp a
    exact graph_omitted_subset E ends S
  obtain ⟨w,o⟩ := graph_weighted_balance_of_log_degree E ends T p t pe d many dT mindeg
  have pay := graph_balanced_disjoint_factor D J E Q dq gde (fun A a => generatedFamily_support a) w o
  have eq : generatedFamily ((T.image (graphStar E ends))∪Ext)=disjointFamilyProduct D J := by
    rw [generatedFamily_union_of_generators,←graphDerivedFamily_eq_star_unions E ends T (fun e he => (p e he).1)]
  rw [←eq] at pay
  by_contra! n
  exact not_lt_of_ge pay (sum_neg (fun x xe => n x xe) (card_pos.mp (by omega)))

#print axioms graph_weighted_balance_of_isolate_budget
#print axioms cardinalityWeighted_generated_log_degree_graph
end UnionClosedBoundary
