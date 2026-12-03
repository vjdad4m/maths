import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

open SimpleGraph Finset
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem only_two_neighbors {x a b c : V} (cap : G.degree x≤2)
    (adj : G.Adj x a) (bAdj : G.Adj x b) (cAdj : G.Adj x c) (bc : b≠c) :
    a=b ∨ a=c := by
  by_contra! h
  have v : 2<(G.neighborFinset x).card :=
    two_lt_card.mpr ⟨a,(G.mem_neighborFinset x a).mpr adj,b,(G.mem_neighborFinset x b).mpr bAdj,
      c,(G.mem_neighborFinset x c).mpr cAdj,h.1,h.2,bc⟩
  exact False.elim ((not_lt_of_ge cap) v)

#print axioms only_two_neighbors
end LapComplement
