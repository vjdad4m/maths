import LapForkWitness
import LapRayleighSubgraph

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every graph containing the five-vertex fork as a not necessarily
induced subgraph has largest Laplacian root at least 25/6. -/
theorem fork_lap_bound (e : Fin 5 ↪ V)
    (edges : ∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j)) (s : ℝ)
    (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (25:ℝ)/6≤s := by
  have b := rayleigh_bound_subgraph forkGraph G e edges s bound forkVec
  rw [forkVec_norm,forkVec_energy] at b
  linarith

#print axioms fork_lap_bound
end LapComplement
