import LeafRingNullity
import LapMaxDegreeSpectralBound

open Finset Matrix Polynomial SimpleGraph
namespace LeafRing
set_option linter.unusedSimpArgs false

theorem independence_lower : 160≤graph.indepNum := by
  rw [←leaves_card]
  exact leaves_indep.card_le_indepNum

theorem lap_upper (a : ℝ) (ra : (graph.lapMatrix ℝ).charpoly.IsRoot a) : a≤12 := by
  have b := LapComplement.lap_root_le_two_degree_cap graph 6 degree_le_six ra
  norm_num at b
  exact b

/-- A connected counterexample to the physical row 5032. -/
theorem row5032_counterexample :
    graph.Connected ∧ ¬graph.maxDegree≤3 ∧
      (∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a →
        a≤(1/10:ℝ)*((graph.adjMatrix ℝ).charpoly.rootMultiplicity 0:ℝ)+4) := by
  refine ⟨connected,not_subcubic,fun a ra=>?_⟩
  have b := lap_upper a ra
  have d : (120:ℝ)≤(graph.adjMatrix ℝ).charpoly.rootMultiplicity 0 := by
    exact_mod_cast zero_adjacency_count
  linarith only [b,d]

/-- The same connected graph also refutes physical row 5034. -/
theorem row5034_counterexample :
    graph.Connected ∧ ¬graph.maxDegree≤3 ∧
      (∀ a : ℝ,(graph.lapMatrix ℝ).charpoly.IsRoot a →
        a≤(1/19:ℝ)*(graph.indepNum:ℝ)+75/19) := by
  refine ⟨connected,not_subcubic,fun a ra=>?_⟩
  have b := lap_upper a ra
  have d : (160:ℝ)≤graph.indepNum := by exact_mod_cast independence_lower
  linarith only [b,d]

#print axioms row5032_counterexample
#print axioms row5034_counterexample
end LeafRing
