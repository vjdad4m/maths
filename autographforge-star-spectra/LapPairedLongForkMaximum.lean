import LapLongForkMaximum
import LapTwinEdgePreservation

open Matrix SimpleGraph Polynomial Finset
namespace LapComplement

abbrev pairedLongFork : SimpleGraph (Fin 6) := longFork ⊔ SimpleGraph.edge 1 2

theorem long_fork_short_twins (i : Fin 6) : longFork.Adj 1 i ↔ longFork.Adj 2 i := by
  rw [←mem_neighborFinset,←mem_neighborFinset,long_fork_neighbors_one,long_fork_neighbors_two]

theorem long_fork_short_degree : longFork.degree 1=1 := by
  rw [←card_neighborFinset_eq_degree,long_fork_neighbors_one,card_singleton]

theorem paired_long_fork_attains_second_gap :
    IsGreatest {a : ℝ | (pairedLongFork.lapMatrix ℝ).charpoly.IsRoot a} longForkEndpoint := by
  apply twin_edge_preserves_lap_max longFork (show (1:Fin 6)≠2 by decide)
    long_fork_short_twins longForkEndpoint _ longForkEndpoint_greatest
  rw [long_fork_short_degree]
  exact lt_trans (by norm_num : ((1:ℕ):ℝ)+2<59/14) longForkEndpoint_spec.1

#print axioms paired_long_fork_attains_second_gap
end LapComplement
