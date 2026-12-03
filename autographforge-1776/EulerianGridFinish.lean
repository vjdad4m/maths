import EulerianGridSeparator
import EulerianGridPlanar

namespace EulerianGrid
open SimpleGraph Finset
theorem normalized1776_false :
    G.Connected ∧ (∀ v : V,Even (G.degree v)) ∧
    CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing G ∧ ¬splitting≤3*G.cliqueNum-3 := by
  refine ⟨connected,even_degree,planar,?_⟩
  have cap := clique_cap
  have lower := splitting_at_least_four
  omega

#print axioms normalized1776_false
end EulerianGrid
