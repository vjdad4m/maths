import TenPortBoardModels
import AttachmentDrawing
import K33SubdivisionParity

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph PlanarCertificates PlaneDiagram ParitySegments
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def sub7 : K33Subdivision (rep 7) where
  left := ![4,5,7]
  right := ![1,3,6]
  right_inj := by decide
  link := ![![[4, 0, 8, 1],[4, 3],[4, 6]],![[5, 1],[5, 3],[5, 6]],![[7, 1],[7, 3],[7, 2, 6]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded7 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 7) := sub7.no_drawing

private def p8 : V→ℤ×ℤ := ![(-11998, -4419),(-1897, 3161),(6946, -3158),(637, 1894),(1894, -630),(-3158, 628),(3154, -1898),(-628, 4421),(-3159, 4416),(8210, -4420)]
private def edges8 : Fin 14→V×V := ![(0, 4),(0, 8),(0, 9),(1, 5),(1, 7),(1, 8),(2, 6),(2, 7),(2, 9),(3, 5),(3, 6),(3, 7),(4, 5),(4, 6)]
private def lookup8 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges8 j==(a,b) || edges8 j==(b,a)).getD 0
private theorem ck8 : ∀ a b : V,(rep 8).Adj a b→
    edges8 (lookup8 a b)=(a,b) ∨ edges8 (lookup8 a b)=(b,a) := by decide
theorem model8_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 8) :=
  ⟨_,drawingOfInteger _ p8 edges8 (fun a b e=>⟨lookup8 a b,ck8 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def sub9 : K33Subdivision (rep 9) where
  left := ![2,3,4]
  right := ![5,6,7]
  right_inj := by decide
  link := ![![[2, 9, 0, 5],[2, 1, 6],[2, 7]],![[3, 5],[3, 6],[3, 7]],![[4, 5],[4, 6],[4, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded9 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 9) := sub9.no_drawing

private def sub10 : K33Subdivision (rep 10) where
  left := ![1,6,7]
  right := ![2,3,4]
  right_inj := by decide
  link := ![![[1, 8, 0, 9, 2],[1, 5, 3],[1, 4]],![[6, 2],[6, 3],[6, 4]],![[7, 2],[7, 3],[7, 4]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded10 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 10) := sub10.no_drawing

private def sub11 : K33Subdivision (rep 11) where
  left := ![3,4,5]
  right := ![1,6,7]
  right_inj := by decide
  link := ![![[3, 0, 8, 1],[3, 9, 2, 6],[3, 7]],![[4, 1],[4, 6],[4, 7]],![[5, 1],[5, 6],[5, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded11 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 11) := sub11.no_drawing

private def p12 : V→ℤ×ℤ := ![(-11999, -4684),(-289, 4099),(11417, -4679),(2638, 1169),(-3224, -1752),(-1756, 1174),(1174, -3216),(-294, -296),(-1753, 5560),(4095, 2631)]
private def edges12 : Fin 14→V×V := ![(0, 2),(0, 4),(0, 8),(1, 3),(1, 5),(1, 8),(2, 6),(2, 9),(3, 7),(3, 9),(4, 5),(4, 6),(5, 7),(6, 7)]
private def lookup12 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges12 j==(a,b) || edges12 j==(b,a)).getD 0
private theorem ck12 : ∀ a b : V,(rep 12).Adj a b→
    edges12 (lookup12 a b)=(a,b) ∨ edges12 (lookup12 a b)=(b,a) := by decide
theorem model12_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 12) :=
  ⟨_,drawingOfInteger _ p12 edges12 (fun a b e=>⟨lookup12 a b,ck12 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def sub13 : K33Subdivision (rep 13) where
  left := ![2,5,7]
  right := ![3,4,6]
  right_inj := by decide
  link := ![![[2, 9, 3],[2, 0, 4],[2, 6]],![[5, 1, 3],[5, 4],[5, 6]],![[7, 3],[7, 4],[7, 6]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded13 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 13) := sub13.no_drawing

end CubicAttachment.TenTwoExit
