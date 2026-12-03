import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness605 : Fin 6 → ℝ := ![10, -2, -2, -4, 1, -2]

theorem forkWitness605_norm : witness605 ⬝ᵥ witness605=129 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness605]

theorem forkWitness605_energy :
    witness605 ⬝ᵥ ((forkPlus (0:Fin 6) 5 (by decide)).lapMatrix ℝ *ᵥ witness605)=653 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness605,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness605_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 6 ↪ V)
    (edges : ∀ i j,(forkPlus (0:Fin 6) 5 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness605
  · rw [forkWitness605_norm]; norm_num
  · rw [forkWitness605_norm,forkWitness605_energy]; norm_num

#print axioms forkWitness605_bound
end LapComplement
