import LapLongForkEndpoint
import LapSpectrumSubgraphBound
import LapForkWitness605
import LapForkWitness615
import LapForkWitness625
import LapForkWitness635
import LapForkWitness645

open SimpleGraph Matrix Polynomial
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem outside_fork_exact_bound (e : Fin 5 ↪ V)
    (edges : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s)
    (i : Fin 5) (w : V) (out : ∀ j,e j≠w) (edge : G.Adj (e i) w) :
    longForkEndpoint≤s := by
  let E := extraVertexEmbedding e w out
  have adj := extraVertex_has_edges G e edges i w out edge
  fin_cases i
  · have h := forkWitness605_bound G E adj s bound
    exact longForkEndpoint_spec.2.1.le.trans h
  · have h := forkWitness615_bound G E adj s bound
    exact longForkEndpoint_spec.2.1.le.trans h
  · have h := forkWitness625_bound G E adj s bound
    exact longForkEndpoint_spec.2.1.le.trans h
  · have h := forkWitness635_bound G E adj s bound
    exact longForkEndpoint_spec.2.1.le.trans h
  · exact subgraph_root_le_bound longFork G E adj s bound _ longForkEndpoint_root

#print axioms outside_fork_exact_bound
end LapComplement
