import TenPortBoardModels
import AttachmentDrawing
import K33SubdivisionParity

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph PlanarCertificates PlaneDiagram ParitySegments
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def sub0 : K33Subdivision (rep 0) where
  left := ![3,4,6]
  right := ![2,5,7]
  right_inj := by decide
  link := ![![[3, 2],[3, 5],[3, 7]],![[4, 2],[4, 5],[4, 7]],![[6, 2],[6, 5],[6, 0, 8, 9, 1, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded0 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 0) := sub0.no_drawing

private def p1 : V→ℤ×ℤ := ![(-12003, -4126),(-1675, 1033),(6061, -2837),(905, 2322),(8649, -4131),(2196, -1549),(901, 3613),(2199, -258),(-4256, 3610),(-2973, 2320)]
private def edges1 : Fin 14→V×V := ![(0, 4),(0, 5),(0, 8),(1, 6),(1, 7),(1, 9),(2, 3),(2, 4),(2, 5),(3, 6),(3, 7),(4, 6),(5, 7),(8, 9)]
private def lookup1 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges1 j==(a,b) || edges1 j==(b,a)).getD 0
private theorem ck1 : ∀ a b : V,(rep 1).Adj a b→
    edges1 (lookup1 a b)=(a,b) ∨ edges1 (lookup1 a b)=(b,a) := by decide
theorem model1_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 1) :=
  ⟨_,drawingOfInteger _ p1 edges1 (fun a b e=>⟨lookup1 a b,ck1 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def sub2 : K33Subdivision (rep 2) where
  left := ![3,4,6]
  right := ![2,5,7]
  right_inj := by decide
  link := ![![[3, 2],[3, 5],[3, 7]],![[4, 2],[4, 0, 5],[4, 7]],![[6, 2],[6, 5],[6, 1, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded2 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 2) := sub2.no_drawing

private def sub3 : K33Subdivision (rep 3) where
  left := ![1,2,3]
  right := ![4,6,7]
  right_inj := by decide
  link := ![![[1, 9, 8, 0, 4],[1, 6],[1, 7]],![[2, 4],[2, 6],[2, 5, 7]],![[3, 4],[3, 6],[3, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded3 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 3) := sub3.no_drawing

private def sub4 : K33Subdivision (rep 4) where
  left := ![1,3,4]
  right := ![2,5,6]
  right_inj := by decide
  link := ![![[1, 7, 2],[1, 9, 8, 0, 5],[1, 6]],![[3, 2],[3, 5],[3, 6]],![[4, 2],[4, 5],[4, 6]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded4 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 4) := sub4.no_drawing

private def sub5 : K33Subdivision (rep 5) where
  left := ![3,4,6]
  right := ![2,5,7]
  right_inj := by decide
  link := ![![[3, 2],[3, 5],[3, 7]],![[4, 2],[4, 5],[4, 7]],![[6, 2],[6, 5],[6, 0, 9, 1, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded5 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 5) := sub5.no_drawing

private def sub6 : K33Subdivision (rep 6) where
  left := ![1,6,7]
  right := ![2,4,5]
  right_inj := by decide
  link := ![![[1, 8, 0, 9, 2],[1, 4],[1, 5]],![[6, 2],[6, 3, 4],[6, 5]],![[7, 2],[7, 4],[7, 5]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded6 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 6) := sub6.no_drawing

end CubicAttachment.TenTwoExit
