import LowDegreeComponentOrderShape
import LowDegreeOrderedComponents
import LowDegreeComponentCap

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem component_order_nonempty (cap : ∀ a,G.degree a≤2) (C : G.ConnectedComponent) :
    Nonempty (ComponentCyclicOrder G C) := by
  classical
  letI : Fintype C.supp := Fintype.ofFinite _
  letI : DecidableRel C.toSimpleGraph.Adj := Classical.decRel _
  have hp := component_degree_cap G cap C
  have P : ∃ n : ℕ, ∃ E : Fin n ≃ C.supp,
      ∀ i j,C.toSimpleGraph.Adj (E i) (E j) → cyclicAdj i j :=
    degree_two_connected_cyclic_order C.toSimpleGraph C.connected_toSimpleGraph hp
  rcases P with ⟨n,E,h⟩
  exact Nonempty.intro (ComponentCyclicOrder.mk n E h)

#print axioms component_order_nonempty
end LapComplement
