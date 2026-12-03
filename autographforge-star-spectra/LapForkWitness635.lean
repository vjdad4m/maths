import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness635 : Fin 6 → ℝ := ![10, -3, -3, -10, 3, 3]

theorem forkWitness635_norm : witness635 ⬝ᵥ witness635=236 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness635]

theorem forkWitness635_energy :
    witness635 ⬝ᵥ ((forkPlus (3:Fin 6) 5 (by decide)).lapMatrix ℝ *ᵥ witness635)=1076 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness635,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness635_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 6 ↪ V)
    (edges : ∀ i j,(forkPlus (3:Fin 6) 5 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness635
  · rw [forkWitness635_norm]; norm_num
  · rw [forkWitness635_norm,forkWitness635_energy]; norm_num

#print axioms forkWitness635_bound
end LapComplement
