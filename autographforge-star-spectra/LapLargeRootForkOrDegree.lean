import LapConnectedSharpGap

open Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem large_root_fork_or_degree_four (con : G.Connected) {s : ℝ} (above : 4<s)
    (r : (G.lapMatrix ℝ).charpoly.IsRoot s) :
    (∃ e : Fin 5 ↪ V,∀ i j,forkGraph.Adj i j → G.Adj (e i) (e j)) ∨
      ∃ c : V, 4≤G.degree c := by
  classical
  have size : 5≤Fintype.card V := by
    have le := root_le_order G r
    by_contra! h
    have hc : (Fintype.card V:ℝ)≤4 := by exact_mod_cast (show Fintype.card V≤4 by omega)
    linarith only [le,hc,above]
  have high : ∃ c,2<G.degree c := by
    by_contra! all
    exact (not_le_of_gt above) (lapRoot_le_four G all s r)
  obtain ⟨c,hc⟩ := high
  by_cases q : G.degree c=3
  · exact Or.inl (has_fork_of_connected_degree_three G con size c q)
  · exact Or.inr ⟨c,by omega⟩

#print axioms large_root_fork_or_degree_four
end LapComplement
