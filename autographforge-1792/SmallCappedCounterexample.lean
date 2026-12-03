import SmallCappedExact
import SmallCappedPlanar
import SmallCappedRadius

namespace SmallCapped
open SimpleGraph Finset

theorem normalized1792_false : G.Connected ∧
    CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing G ∧
    G.radius=4 ∧ splitting=8 ∧ ¬(splitting:ℕ∞)≤G.radius+3 := by
  refine ⟨connected,planar,radius_exact,splitting_exact,?_⟩
  rw [splitting_exact,radius_exact]
  decide

#print axioms normalized1792_false
end SmallCapped
