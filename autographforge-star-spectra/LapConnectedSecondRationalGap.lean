import LapLargeRootForkOrDegree
import LapForkObstructionBound

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a connected graph above the first endpoint, some checked fork
obstruction or a vertex of degree at least four raises the bound. -/
theorem connected_lap_second_rational_gap (con : G.Connected) {s : ℝ}
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s)
    (gt : forkEndpoint<s) : (59:ℝ)/14≤s := by
  have above : 4<s := lt_trans (lt_trans (by norm_num : (4:ℝ)<25/6) forkEndpoint_spec.1) gt
  have bound (a : ℝ) (r : (G.lapMatrix ℝ).charpoly.IsRoot a) : a≤s := max.2 r
  rcases large_root_fork_or_degree_four G con above max.1 with ⟨e,he⟩|⟨c,hc⟩
  · exact fork_obstruction_from_embedding G e he con gt max.1 bound
  · have hd : (4:ℝ)≤G.degree c := by exact_mod_cast hc
    have r := degree_succ_le_lap_bound G c (by omega) s bound
    linarith only [r,hd]

#print axioms connected_lap_second_rational_gap
end LapComplement
