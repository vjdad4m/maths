import LapForkFromDegreeThree
import LapFourBoundary
import LapOrderBound
import LapMaxDegree

open SimpleGraph Matrix Polynomial Finset
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A connected graph cannot have largest Laplacian root strictly
between four and 25/6. -/
theorem connected_lap_gap (con : G.Connected) {s : ℝ}
    (max : IsGreatest {a : ℝ | (G.lapMatrix ℝ).charpoly.IsRoot a} s)
    (gt : 4<s) : (25:ℝ)/6≤s := by
  classical
  have capCard : 5≤Fintype.card V := by
    have le := root_le_order G max.1
    by_contra! h
    have hc : (Fintype.card V:ℝ)≤4 := by exact_mod_cast (show Fintype.card V≤4 by omega)
    linarith
  have high : ∃ c,2<G.degree c := by
    by_contra! all
    exact (not_le_of_gt gt) (lapRoot_le_four G all s max.1)
  obtain ⟨c,hc⟩ := high
  by_cases q : G.degree c=3
  · exact connected_degree_three_lap_gap G con capCard c q s (fun a h=>max.2 h)
  · have hd : (4:ℝ)≤G.degree c := by exact_mod_cast (show 4≤G.degree c by omega)
    have r := degree_succ_le_lap_bound G c (by omega) s (fun a h=>max.2 h)
    linarith

#print axioms connected_lap_gap
end LapComplement
