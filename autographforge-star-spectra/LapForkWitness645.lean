import LapConcreteWitnessBound
open Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false

def witness645 : Fin 6 → ℝ := ![100, -31, -31, -59, 31, -10]

theorem forkWitness645_norm : witness645 ⬝ᵥ witness645=16464 := by
  norm_num [dotProduct,Fin.sum_univ_succ,witness645]

theorem forkWitness645_energy :
    witness645 ⬝ᵥ ((forkPlus (4:Fin 6) 5 (by decide)).lapMatrix ℝ *ᵥ witness645)=69384 := by
  rw [←Matrix.toLinearMap₂'_apply',SimpleGraph.lapMatrix_toLinearMap₂']
  norm_num [Fin.sum_univ_succ,witness645,forkPlus,forwardForkPlus,Fin.val_succ]

theorem forkWitness645_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 6 ↪ V)
    (edges : ∀ i j,(forkPlus (4:Fin 6) 5 (by decide)).Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s) :
    (59:ℝ)/14≤s := by
  apply subgraph_fraction_witness _ G e edges s bound _ witness645
  · rw [forkWitness645_norm]; norm_num
  · rw [forkWitness645_norm,forkWitness645_energy]; norm_num

#print axioms forkWitness645_bound
end LapComplement
