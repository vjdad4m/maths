import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness504 : Fin 5 → ℝ := ![4, -1, -1, -1, -1]

theorem forkWitness504_norm : witness504 ⬝ᵥ witness504=20 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness504]

theorem forkWitness504_energy :
    witness504 ⬝ᵥ ((forkPlus (0:Fin 5) 4 (by decide)).lapMatrix ℝ *ᵥ witness504)=100 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness504,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness504_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 5 ↪ V)
    (edges : ∀ i j,(forkPlus (0:Fin 5) 4 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness504
  · rw [forkWitness504_norm]; norm_num
  · rw [forkWitness504_norm,forkWitness504_energy]; norm_num

#print axioms forkWitness504_bound
end LapComplement
