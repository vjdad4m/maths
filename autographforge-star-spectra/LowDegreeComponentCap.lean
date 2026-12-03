import LapComponentRestriction

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem component_degree_cap (cap : ∀ a,G.degree a≤2) (C : G.ConnectedComponent)
    [Fintype C.supp] [DecidableRel C.toSimpleGraph.Adj] (i : C.supp) :
    C.toSimpleGraph.degree i≤2 := by
  have t := component_neighbors G C i
  have d : C.toSimpleGraph.degree i=G.degree (i:V) := by
    simpa only [Finset.card_map,card_neighborFinset_eq_degree] using congrArg Finset.card t
  rw [d]
  exact cap (i:V)

#print axioms component_degree_cap
end LapComplement
