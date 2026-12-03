import LapOrderConverse

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]

/-- Equality in the Laplacian order bound is exactly disconnectedness
of the complement, including the one-vertex case. -/
theorem order_root_iff :
    (G.lapMatrix ℝ).charpoly.IsRoot (Fintype.card V:ℝ) ↔ ¬Gᶜ.Connected := by
  classical
  refine ⟨not_connected_complement_of_order_root G, ?_⟩
  intro h
  let u := Classical.choice (inferInstance : Nonempty V)
  have miss : ∃ v, ¬Gᶜ.Reachable u v := by
    by_contra! p
    exact h ⟨fun a b => (p a).symm.trans (p b)⟩
  obtain ⟨v,hv⟩ := miss
  let A : Finset V := univ.filter (Gᶜ.Reachable u)
  have memA (i : V) : i∈A ↔ Gᶜ.Reachable u i := by simp [A]
  have hu : u∈A := (memA u).mpr Reachable.rfl
  have B : ((univ : Finset V)\A).Nonempty :=
    ⟨v,mem_sdiff.mpr ⟨mem_univ _,fun hv' => hv ((memA v).mp hv')⟩⟩
  have join : ∀ i∈A, ∀ j∉A, G.Adj i j := by
    intro i hi j hj
    have ne : i≠j := fun e => hj (e ▸ hi)
    by_contra e
    have adj : Gᶜ.Adj i j := (compl_adj _ _ _).mpr ⟨ne,e⟩
    exact hj ((memA j).mpr (((memA i).mp hi).trans adj.reachable))
  exact (greatest_join G A ⟨u,hu⟩ B join).1

#print axioms order_root_iff
end LapComplement
