import PlanarBandGeometry
import PlanarBandDrawing

open scoped unitInterval
open SimpleGraph
namespace LapComplement

/-- A straight-line certificate, formulated with real parameters on open edges. -/
structure SegmentLayout {V : Type*} (G : SimpleGraph V) where
  point : V → Plane
  inj : Function.Injective point
  avoids : ∀ {a b : V}, G.Adj a b → ∀ v (s : ℝ),0<s → s<1 → planeMix (point a) (point b) s ≠ point v
  apart : ∀ {a b c d : V}, G.Adj a b → G.Adj c d → ∀ s t : ℝ,0<s → s<1 → 0<t → t<1 →
    planeMix (point a) (point b) s=planeMix (point c) (point d) t →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

variable {V : Type*} {G : SimpleGraph V}

noncomputable def SegmentLayout.toPlaneDrawing (L : SegmentLayout G) : PlaneDrawing G where
  pos := L.point
  pos_injective := L.inj
  arc a b _ := segmentPath (L.point a) (L.point b)
  embedded a b e := ((segmentPath (L.point a) (L.point b)).continuous.isClosedEmbedding
    (segment_injective_of_distinct (fun h=>e.ne (L.inj h)))).isEmbedding
  reverse_arc := by
    intro a b _
    apply Path.ext
    funext t
    change planeMix (L.point b) (L.point a) t=planeMix (L.point a) (L.point b) (1-(t:ℝ))
    apply Prod.ext <;> dsimp [planeMix] <;> ring
  avoids_vertex _ _ e v s hs ht := L.avoids e v s hs ht
  interiors _ _ _ _ e f s t hs ht hs' ht' eq := L.apart e f s t hs ht hs' ht' eq

theorem SegmentLayout.planar (L : SegmentLayout G) : Planar G := ⟨L.toPlaneDrawing⟩

noncomputable def CyclicBandLayout.toSegmentLayout (L : CyclicBandLayout G) : SegmentLayout G where
  point := L.point
  inj := L.point_injective
  avoids := by
    intro a b e v s hs ht
    exact L.open_segment_avoids_vertex e v ⟨s,hs.le,ht.le⟩ hs ht
  apart := by
    intro a b c d e f s t hs ht hs' ht' meet
    exact L.interiors_disjoint e f ⟨s,hs.le,ht.le⟩ ⟨t,hs'.le,ht'.le⟩ hs' ht' meet

end LapComplement
