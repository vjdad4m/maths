import PlanarBandAvoidance

open scoped unitInterval
open SimpleGraph
namespace LapComplement

variable {V : Type*} {G : SimpleGraph V} (L : CyclicBandLayout G)

noncomputable def CyclicBandLayout.toPlaneDrawing : PlaneDrawing G where
  pos := L.point
  pos_injective := L.point_injective
  arc a b _ := segmentPath (L.point a) (L.point b)
  embedded a b e := ((segmentPath (L.point a) (L.point b)).continuous.isClosedEmbedding
    (segment_injective_of_distinct (L.distinct_edge_points e))).isEmbedding
  reverse_arc := by
    intro a b _
    apply Path.ext
    funext t
    change planeMix (L.point b) (L.point a) t=planeMix (L.point a) (L.point b) (1-(t:ℝ))
    apply Prod.ext <;> dsimp [planeMix] <;> ring
  avoids_vertex _ _ e v s hs ht := L.open_segment_avoids_vertex e v s hs ht
  interiors _ _ _ _ e f s t _ _ ht ht' meet := L.interiors_disjoint e f s t ht ht' meet

theorem CyclicBandLayout.planar (L : CyclicBandLayout G) : Planar G := ⟨L.toPlaneDrawing⟩

#print axioms CyclicBandLayout.planar
end LapComplement
