import LapForkExtensions

open Matrix Polynomial SimpleGraph
namespace LapComplement
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]

theorem subgraph_fraction_witness (e : U ↪ V)
    (edges : ∀ i j,H.Adj i j → G.Adj (e i) (e j))
    (s : ℝ) (bound : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a≤s)
    (k : ℝ) (x : U → ℝ) (pos : 0 < x ⬝ᵥ x)
    (high : k*(x ⬝ᵥ x)≤x ⬝ᵥ ((H.lapMatrix ℝ) *ᵥ x)) :
    k≤s :=
  le_of_mul_le_mul_right (high.trans (rayleigh_bound_subgraph H G e edges s bound x)) pos

#print axioms subgraph_fraction_witness
end LapComplement
