import LapGlobalSecondSharpGap
import LapForkExhaustion

open Matrix SimpleGraph Polynomial
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem outside_edge_at_long_endpoint (e : Fin 5 ↪ V)
    (he : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤longForkEndpoint)
    (i : Fin 5) (w : V) (out : ∀ j,e j≠w) (edge : G.Adj (e i) w) :
    ∃ E : Fin 6 ↪ V,∀ p q,longFork.Adj p q → G.Adj (E p) (E q) := by
  let E := extraVertexEmbedding e w out
  have adj := extraVertex_has_edges G e he i w out edge
  have notlow : ¬(17:ℝ)/4≤longForkEndpoint := not_le_of_gt longForkEndpoint_spec.2.1
  fin_cases i
  · exact False.elim (notlow (forkWitness605_bound G E adj _ bound))
  · exact False.elim (notlow (forkWitness615_bound G E adj _ bound))
  · exact False.elim (notlow (forkWitness625_bound G E adj _ bound))
  · exact False.elim (notlow (forkWitness635_bound G E adj _ bound))
  · exact ⟨E,adj⟩

theorem fork_at_long_endpoint (e : Fin 5 ↪ V)
    (he : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (con : G.Connected)
    (r : (G.lapMatrix ℝ).charpoly.IsRoot longForkEndpoint)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤longForkEndpoint) :
    ∃ E : Fin 6 ↪ V,∀ p q,longFork.Adj p q → G.Adj (E p) (E q) := by
  classical
  by_cases out : ∃ (i : Fin 5) (w : V), (∀ j,e j≠w) ∧ G.Adj (e i) w
  · obtain ⟨i,w,out,adj⟩ := out
    exact outside_edge_at_long_endpoint G e he bound i w out adj
  · have sur := fork_closed_embedding_surj G e con out
    have other (i j : Fin 5) (new : G.Adj (e i) (e j)) (old : ¬forkGraph.Adj i j) :
        shortPair i j := by
      by_contra q
      exact (not_le_of_gt longForkEndpoint_spec.2.1)
        (internal_extra_pair_bound G e he _ bound new old q)
    have iso := fork_embedding_iso_or_pair G e sur he other
    have m := (connected_lap_endpoint_iff G con).mpr iso
    exact False.elim ((not_le_of_gt long_fork_attains_second_gap.1) (m.2 r))

theorem connected_lap_endpoint_contains_long_fork (con : G.Connected)
    (mx : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} longForkEndpoint) :
    ∃ E : Fin 6 ↪ V,∀ p q,longFork.Adj p q → G.Adj (E p) (E q) := by
  have above : 4<longForkEndpoint := lt_trans (by norm_num : (4:ℝ)<59/14) longForkEndpoint_spec.1
  have bound (a : ℝ) (r : (G.lapMatrix ℝ).charpoly.IsRoot a) : a≤longForkEndpoint := mx.2 r
  rcases large_root_fork_or_degree_four G con above mx.1 with ⟨e,he⟩|⟨c,hc⟩
  · exact fork_at_long_endpoint G e he con mx.1 bound
  · exact False.elim ((not_le_of_gt longForkEndpoint_spec.2.1) (four_degree_bound G c hc _ bound))

#print axioms connected_lap_endpoint_contains_long_fork
end LapComplement
