import FifteenUnrestrictedGlue
import FifteenBridgeWitness

/-! Only the subdivided-cube splice among the ten models is planar. -/
namespace CubicAttachment.FifteenUnrestricted
open Finset SimpleGraph
set_option maxHeartbeats 0

private def reorder : W→FifteenBridge.V := ![6,7,9,10,8,11,13,12,14,4,0,1,2,3,5]
private theorem reorder_edges : ∀ a b,
    FifteenBridge.G.Adj (reorder a) (reorder b) ↔ (model 1).Adj a b := by decide
noncomputable def planarIso : model 1 ≃g FifteenBridge.G where
  toEquiv := Equiv.ofBijective reorder ⟨by decide,by decide⟩
  map_rel_iff' := reorder_edges _ _

private theorem nine_only (m : Fin 4)
    (h : PlanarTheorem.HasIndependentEdgeDrawing (model (fromNine m))) : m=1 :=
  NinePort.only_cube m (NinePort.drawing_of_embedding h (embedNine m))

private theorem seven_never (m : Fin 5)
    (h : PlanarTheorem.HasIndependentEdgeDrawing (model (fromEight m))) : False :=
  (PlanarTheorem.geometric_exclusion h).false (embedSeven m)

theorem planar_iff (m : Model) : PlanarTheorem.HasIndependentEdgeDrawing (model m) ↔ m=1 := by
  constructor
  · intro h
    fin_cases m
    · exact False.elim ((by decide : (0:Fin 4)≠1) (nine_only 0 h))
    · rfl
    · exact False.elim ((by decide : (2:Fin 4)≠1) (nine_only 2 h))
    · exact False.elim ((by decide : (3:Fin 4)≠1) (nine_only 3 h))
    · exact False.elim (seven_never 0 h)
    · exact False.elim (seven_never 1 h)
    · exact False.elim (seven_never 2 h)
    · exact False.elim (seven_never 3 h)
    · exact False.elim (seven_never 4 h)
    · exact False.elim ((PlanarTheorem.geometric_exclusion h).false embedSevenCommon)
  · rintro rfl
    exact NinePort.drawing_of_embedding FifteenBridge.model_planar planarIso.toEmbedding

#print axioms planar_iff
end CubicAttachment.FifteenUnrestricted
