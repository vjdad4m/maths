import LapLongForkNeighbors

open Matrix SimpleGraph
namespace LapComplement

def longForkIndexClass (i : Fin 6) : ℕ := if i.val=2 then 1 else i.val

theorem long_fork_equal_distinct_numeric (i j : Fin 6) :
    i≠j → longForkIndexClass i=longForkIndexClass j →
     (i.val=1 ∧ j.val=2) ∨ (i.val=2 ∧ j.val=1) := by
  intro h q
  have w : i.val ≠ j.val := fun d=>h (Fin.ext d)
  unfold longForkIndexClass at q
  split at q <;> split at q <;> omega

theorem long_fork_equal_distinct_indices (i j : Fin 6) (ne : i≠j)
    (q : longForkIndexClass i=longForkIndexClass j) :
    (SimpleGraph.edge (1:Fin 6) 2).Adj i j := by
  apply (edge_adj ..).mpr
  refine ⟨?_,ne⟩
  rcases long_fork_equal_distinct_numeric i j ne q with ⟨h,k⟩|⟨h,k⟩
  · exact Or.inl ⟨Fin.ext h,Fin.ext k⟩
  · exact Or.inr ⟨Fin.ext h,Fin.ext k⟩

#print axioms long_fork_equal_distinct_indices
end LapComplement
