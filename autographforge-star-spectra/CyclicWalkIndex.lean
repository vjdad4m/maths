import CyclicOrdinal
import Mathlib.Combinatorics.SimpleGraph.Paths

open SimpleGraph
namespace LapComplement

variable {V : Type*} (G : SimpleGraph V)

theorem cycle_getVert_cyclicAdj {v : V} (p : G.Walk v v) {i j : Fin p.length}
    (h : cyclicAdj i j) : G.Adj (p.getVert i.val) (p.getVert j.val) := by
  rcases h with hi|hj|⟨hi,hj⟩|⟨hj,hi⟩
  · exact hi ▸ p.adj_getVert_succ i.isLt
  · exact hj ▸ (p.adj_getVert_succ j.isLt).symm
  · rw [hi,Walk.getVert_zero]
    have q := (p.adj_getVert_succ j.isLt).symm
    rw [hj,Walk.getVert_length] at q
    exact q
  · rw [hj,Walk.getVert_zero]
    have q := p.adj_getVert_succ i.isLt
    rw [hi,Walk.getVert_length] at q
    exact q

def cycleVertexEmbedding {v : V} (p : G.Walk v v) (cp : p.IsCycle) : Fin p.length ↪ V :=
  ⟨fun i=>p.getVert i.val,fun i j eq=>Fin.ext
    (cp.getVert_injOn' (by exact Nat.le_sub_one_of_lt i.isLt)
      (by exact Nat.le_sub_one_of_lt j.isLt) eq)⟩

#print axioms cycleVertexEmbedding
end LapComplement
