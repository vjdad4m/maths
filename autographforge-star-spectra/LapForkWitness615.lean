import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness615 : Fin 6 → ℝ := ![20, -10, -6, -10, 3, 3]

theorem forkWitness615_norm : witness615 ⬝ᵥ witness615=654 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness615]

theorem forkWitness615_energy :
    witness615 ⬝ᵥ ((forkPlus (1:Fin 6) 5 (by decide)).lapMatrix ℝ *ᵥ witness615)=2814 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness615,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness615_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 6 ↪ V)
    (edges : ∀ i j,(forkPlus (1:Fin 6) 5 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (17:ℝ)/4≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness615
  · rw [forkWitness615_norm]; norm_num
  · rw [forkWitness615_norm,forkWitness615_energy]; norm_num

#print axioms forkWitness615_bound
end LapComplement
