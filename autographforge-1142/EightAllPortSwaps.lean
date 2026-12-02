import EightTwoExitModels

/-! The two ports are interchangeable in all five eight-vertex two-exit models. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph
set_option maxHeartbeats 0

def bridgePort : Fin 5→V := ![6,5,4,3,4]
def exteriorPort : Fin 5→V := ![7,6,6,7,7]
private def autoMap : Fin 5→V→V := ![![0,1,2,3,5,4,7,6],![7,4,3,2,1,6,5,0],![0,3,2,1,6,7,4,5],![4,5,6,7,0,1,2,3],![1,0,5,6,7,2,3,4]]

theorem exact_ports (m : Fin 5) : ∀ a : V,(model (rep m)).degree a=2 ↔
    a=bridgePort m ∨ a=exteriorPort m := by fin_cases m <;> decide

private theorem auto_inj (m : Fin 5) : Function.Injective (autoMap m) := by
  fin_cases m <;> decide

private theorem auto_edges (m : Fin 5) : ∀ a b,
    (model (rep m)).Adj (autoMap m a) (autoMap m b) ↔ (model (rep m)).Adj a b := by
  fin_cases m <;> decide

noncomputable def swapPorts (m : Fin 5) : model (rep m) ≃g model (rep m) where
  toEquiv := Equiv.ofBijective (autoMap m) ⟨auto_inj m,Finite.surjective_of_injective (auto_inj m)⟩
  map_rel_iff' := auto_edges m _ _

theorem swap_bridge (m : Fin 5) : swapPorts m (bridgePort m)=exteriorPort m := by
  fin_cases m <;> decide

theorem swap_exterior (m : Fin 5) : swapPorts m (exteriorPort m)=bridgePort m := by
  fin_cases m <;> decide

#print axioms exact_ports
#print axioms swap_bridge
#print axioms swap_exterior
end CubicAttachment.EightTwoExit
