import MaximalEdgeBudget
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace MaximumMatchingAugment.EulerianMinimumDegreeRows
open SimpleGraph Finset MatchingTotal

theorem maximal_exists {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ M,MaxMatching (edges G) M := by
  classical
  obtain ⟨M,m⟩ := exists_maximum G
  refine ⟨M,m.1,m.2.1,?_⟩
  intro p hp
  by_contra! h
  have off : p∉M := by
    intro pm
    obtain ⟨a,b,e,rfl⟩ := (edge_iff' G _).mp hp
    exact disjoint_left.mp (h _ pm) (mem_insert_self _ _) (mem_insert_self _ _)
  have extend := m.2.2 (insert p M) (insert_subset hp m.1) (add_matching m.2.1 h)
  rw [card_insert_of_notMem off] at extend
  omega

theorem row5244_cycles (k : ℕ) (large : 72≤k+3) :
    let G := cycleGraph (k+3)
    G.Connected ∧ (∀ v,Even (G.degree v)) ∧
      ∀ M,MaxMatching (edges G) M → 12*G.minDegree≤M.card := by
  let G := cycleGraph (k+3)
  have r : G.IsRegularOfDegree 2 := fun _=>cycleGraph_degree_three_le
  refine ⟨cycleGraph_connected (n:=k+2),fun v=>⟨1,by rw [r v]⟩,?_⟩
  intro M m
  have e : G.edgeFinset.card=k+3 := by
    have H := G.sum_degrees_eq_twice_card_edges
    have d (v : Fin (k+3)) : G.degree v=2 := r v
    simp only [d,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin] at H
    omega
  have B : G.edgeFinset.card≤3*M.card :=
    MaximalEdgeBudget.edge_budget G m (d:=2) (fun v=>(r v).le)
  rw [r.minDegree_eq,e] at *
  omega

namespace SubdividedClique
abbrev V := Fin 12

def Rel (a b : V) : Prop :=
  a≠b ∧ ((a.val<11 ∧ b.val<11 ∧ ¬((a=0 ∧ b=1) ∨ (a=1 ∧ b=0))) ∨
    (a=11 ∧ (b=0 ∨ b=1)) ∨ (b=11 ∧ (a=0 ∨ a=1)))
instance (a b : V) : Decidable (Rel a b) := by unfold Rel; infer_instance

def graph : SimpleGraph V where
  Adj := Rel
  symm := ⟨by decide⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel Rel)

private theorem reach2 : ∀ a : V,a=2 ∨ graph.Adj a 2 ∨ ∃ b,graph.Adj a b ∧ graph.Adj b 2 := by decide
theorem connected : graph.Connected := by
  have h (a : V) : graph.Reachable a 2 := by
    rcases reach2 a with rfl|e|⟨b,e,f⟩
    · exact .rfl
    · exact e.reachable
    · exact e.reachable.trans f.reachable
  exact ⟨fun a b=>(h a).trans (h b).symm⟩

theorem even_degree : ∀ v,Even (graph.degree v) := by decide
theorem min_degree : graph.minDegree=2 := by decide
theorem degree_sum : (∑ v : V,graph.degree v)=112 := by decide
theorem row5245_counterexample :
    graph.Connected ∧ (∀ v,Even (graph.degree v)) ∧
      4*graph.minDegree*Fintype.card V≤∑ v : V,graph.degree v := by
  exact ⟨connected,even_degree,by rw [min_degree,degree_sum,Fintype.card_fin]; decide⟩

#print axioms row5245_counterexample
end SubdividedClique

#print axioms row5244_cycles
end MaximumMatchingAugment.EulerianMinimumDegreeRows
