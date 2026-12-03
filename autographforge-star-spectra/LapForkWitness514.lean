import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness514 : Fin 5 → ℝ := ![10, -6, -3, -6, 5]

theorem forkWitness514_norm : witness514 ⬝ᵥ witness514=206 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness514]

theorem forkWitness514_energy :
    witness514 ⬝ᵥ ((forkPlus (1:Fin 5) 4 (by decide)).lapMatrix ℝ *ᵥ witness514)=923 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness514,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness514_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 5 ↪ V)
    (edges : ∀ i j,(forkPlus (1:Fin 5) 4 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness514
  · rw [forkWitness514_norm]; norm_num
  · rw [forkWitness514_norm,forkWitness514_energy]; norm_num

#print axioms forkWitness514_bound
end LapComplement
