import CappedLadderForcing
import CappedLadderPlanar

namespace CappedLadder
open SimpleGraph Finset

theorem normalized1795_false : (∀ v : V,G.degree v=3) ∧
    CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing G ∧
    ¬connZero≤3*zero-6 := by
  have a := conn_lower
  have b := zero_upper
  exact ⟨cubic,planar,by omega⟩

#print axioms normalized1795_false
end CappedLadder
