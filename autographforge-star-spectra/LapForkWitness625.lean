import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness625 : Fin 6 → ℝ := ![20, -6, -10, -10, 3, 3]

theorem forkWitness625_norm : witness625 ⬝ᵥ witness625=654 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness625]

theorem forkWitness625_energy :
    witness625 ⬝ᵥ ((forkPlus (2:Fin 6) 5 (by decide)).lapMatrix ℝ *ᵥ witness625)=2814 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness625,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness625_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 6 ↪ V)
    (edges : ∀ i j,(forkPlus (2:Fin 6) 5 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness625
  · rw [forkWitness625_norm]; norm_num
  · rw [forkWitness625_norm,forkWitness625_energy]; norm_num

#print axioms forkWitness625_bound
end LapComplement
