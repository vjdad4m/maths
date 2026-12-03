import LapForkExhaustion
import LapForkInsideBound
import LapForkOutsideExactBound

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fork_exact_obstruction_from_embedding (e : Fin 5 ↪ V)
    (he : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (con : G.Connected) {s : ℝ} (gt : forkEndpoint<s)
    (root : (G.lapMatrix ℝ).charpoly.IsRoot s)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    longForkEndpoint≤s := by
  classical
  by_cases out : ∃ (i : Fin 5) (w : V), (∀ j,e j≠w) ∧ G.Adj (e i) w
  · obtain ⟨i,w,out,adj⟩ := out
    exact outside_fork_exact_bound G e he s bound i w out adj
  · have sur := fork_closed_embedding_surj G e con out
    by_cases inside : ∃ i j, G.Adj (e i) (e j) ∧ ¬forkGraph.Adj i j ∧ ¬shortPair i j
    · obtain ⟨i,j,new,old,short⟩ := inside
      have h := internal_extra_pair_bound G e he s bound new old short
      exact longForkEndpoint_spec.2.1.le.trans h
    · have other (i j : Fin 5) (new : G.Adj (e i) (e j)) (old : ¬forkGraph.Adj i j) :
          shortPair i j := by
        by_contra short
        exact inside ⟨i,j,new,old,short⟩
      have iso := fork_embedding_iso_or_pair G e sur he other
      have m := (connected_lap_endpoint_iff G con).mpr iso
      exact False.elim ((not_le_of_gt gt) (m.2 root))
#print axioms fork_exact_obstruction_from_embedding
end LapComplement
