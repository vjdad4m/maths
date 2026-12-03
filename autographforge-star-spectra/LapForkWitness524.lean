import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness524 : Fin 5 → ℝ := ![10, -3, -6, -6, 5]

theorem forkWitness524_norm : witness524 ⬝ᵥ witness524=206 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness524]

theorem forkWitness524_energy :
    witness524 ⬝ᵥ ((forkPlus (2:Fin 5) 4 (by decide)).lapMatrix ℝ *ᵥ witness524)=923 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness524,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness524_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 5 ↪ V)
    (edges : ∀ i j,(forkPlus (2:Fin 5) 4 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness524
  · rw [forkWitness524_norm]; norm_num
  · rw [forkWitness524_norm,forkWitness524_energy]; norm_num

#print axioms forkWitness524_bound
end LapComplement
