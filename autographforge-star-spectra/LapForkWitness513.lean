import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness513 : Fin 5 → ℝ := ![10, 0, -3, -10, 3]

theorem forkWitness513_norm : witness513 ⬝ᵥ witness513=218 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness513]

theorem forkWitness513_energy :
    witness513 ⬝ᵥ ((forkPlus (1:Fin 5) 3 (by decide)).lapMatrix ℝ *ᵥ witness513)=938 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness513,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness513_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 5 ↪ V)
    (edges : ∀ i j,(forkPlus (1:Fin 5) 3 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness513
  · rw [forkWitness513_norm]; norm_num
  · rw [forkWitness513_norm,forkWitness513_energy]; norm_num

#print axioms forkWitness513_bound
end LapComplement
