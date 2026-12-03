import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness523 : Fin 5 → ℝ := ![10, -3, 0, -10, 3]

theorem forkWitness523_norm : witness523 ⬝ᵥ witness523=218 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness523]

theorem forkWitness523_energy :
    witness523 ⬝ᵥ ((forkPlus (2:Fin 5) 3 (by decide)).lapMatrix ℝ *ᵥ witness523)=938 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness523,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness523_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 5 ↪ V)
    (edges : ∀ i j,(forkPlus (2:Fin 5) 3 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness523
  · rw [forkWitness523_norm]; norm_num
  · rw [forkWitness523_norm,forkWitness523_energy]; norm_num

#print axioms forkWitness523_bound
end LapComplement
