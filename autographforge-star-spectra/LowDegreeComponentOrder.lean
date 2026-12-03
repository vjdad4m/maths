import LowDegreeComponentOrderProof

open SimpleGraph Finset
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def componentOrder (cap : ∀ a,G.degree a≤2) (C : G.ConnectedComponent) :
    ComponentCyclicOrder G C := Classical.choice (component_order_nonempty G cap C)

end LapComplement
