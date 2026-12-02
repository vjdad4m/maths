import TenPortGeometryPart0
import TenPortGeometryPart1
import TenPortGeometryPart2
import TenPortGeometryPart3

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph PlanarCertificates PlaneDiagram ParitySegments
set_option maxHeartbeats 0
set_option maxRecDepth 35000
abbrev PlanarModel := Fin 10
def planarIndex : PlanarModel→Model := ![1,8,12,18,19,21,22,23,24,25]

theorem only_planar_indices (m : Model) (h : PlanarTheorem.HasIndependentEdgeDrawing (rep m)) :
    ∃ k : PlanarModel, m=planarIndex k := by
  fin_cases m
  · exact False.elim (excluded0 h)
  · exact ⟨0,rfl⟩
  · exact False.elim (excluded2 h)
  · exact False.elim (excluded3 h)
  · exact False.elim (excluded4 h)
  · exact False.elim (excluded5 h)
  · exact False.elim (excluded6 h)
  · exact False.elim (excluded7 h)
  · exact ⟨1,rfl⟩
  · exact False.elim (excluded9 h)
  · exact False.elim (excluded10 h)
  · exact False.elim (excluded11 h)
  · exact ⟨2,rfl⟩
  · exact False.elim (excluded13 h)
  · exact False.elim (excluded14 h)
  · exact False.elim (excluded15 h)
  · exact False.elim (excluded16 h)
  · exact False.elim (excluded17 h)
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact False.elim (excluded20 h)
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩
  · exact False.elim (excluded26 h)
  · exact False.elim (excluded27 h)

theorem planar_models (k : PlanarModel) : PlanarTheorem.HasIndependentEdgeDrawing (rep (planarIndex k)) := by
  fin_cases k
  · exact model1_planar
  · exact model8_planar
  · exact model12_planar
  · exact model18_planar
  · exact model19_planar
  · exact model21_planar
  · exact model22_planar
  · exact model23_planar
  · exact model24_planar
  · exact model25_planar

#print axioms only_planar_indices
#print axioms planar_models
end CubicAttachment.TenTwoExit
