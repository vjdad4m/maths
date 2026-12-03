import CyclicWalkIndex
import OnlyTwoNeighbors

open SimpleGraph Finset
namespace LapComplement

variable {V : Type*} (G : SimpleGraph V)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem cycle_closed_under_low_degree (cap : ∀ a,G.degree a≤2) {v : V}
    (p : G.Walk v v) (cp : p.IsCycle) (i : Fin p.length) {a : V}
    (adj : G.Adj (cycleVertexEmbedding G p cp i) a) :
    a=cycleVertexEmbedding G p cp (prevIndex i) ∨ a=cycleVertexEmbedding G p cp (nextIndex i) := by
  let e := cycleVertexEmbedding G p cp
  let b := e (prevIndex i)
  let c := e (nextIndex i)
  have bc : b≠c := fun q=>prev_next_ne cp.three_le_length i (e.injective q)
  have bAdj : G.Adj (e i) b := cycle_getVert_cyclicAdj G p (prev_cyclicAdj i)
  have cAdj : G.Adj (e i) c := cycle_getVert_cyclicAdj G p (next_cyclicAdj i)
  exact only_two_neighbors G (cap (e i)) adj bAdj cAdj bc

#print axioms cycle_closed_under_low_degree
end LapComplement
