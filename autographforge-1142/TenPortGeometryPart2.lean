import TenPortBoardModels
import AttachmentDrawing
import K33SubdivisionParity

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph PlanarCertificates PlaneDiagram ParitySegments
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def sub14 : K33Subdivision (rep 14) where
  left := ![3,4,5]
  right := ![1,6,7]
  right_inj := by decide
  link := ![![[3, 1],[3, 9, 2, 6],[3, 7]],![[4, 0, 8, 1],[4, 6],[4, 7]],![[5, 1],[5, 6],[5, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded14 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 14) := sub14.no_drawing

private def sub15 : K33Subdivision (rep 15) where
  left := ![2,6,7]
  right := ![1,3,5]
  right_inj := by decide
  link := ![![[2, 0, 8, 1],[2, 9, 3],[2, 5]],![[6, 4, 1],[6, 3],[6, 5]],![[7, 1],[7, 3],[7, 5]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded15 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 15) := sub15.no_drawing

private def sub16 : K33Subdivision (rep 16) where
  left := ![2,6,7]
  right := ![3,4,5]
  right_inj := by decide
  link := ![![[2, 9, 3],[2, 0, 4],[2, 5]],![[6, 3],[6, 4],[6, 5]],![[7, 3],[7, 4],[7, 1, 5]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded16 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 16) := sub16.no_drawing

private def sub17 : K33Subdivision (rep 17) where
  left := ![2,6,7]
  right := ![1,3,5]
  right_inj := by decide
  link := ![![[2, 0, 8, 1],[2, 9, 3],[2, 5]],![[6, 1],[6, 3],[6, 4, 5]],![[7, 1],[7, 3],[7, 5]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded17 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 17) := sub17.no_drawing

private def p18 : V→ℤ×ℤ := ![(-11998, -4797),(-3001, 2705),(12001, -4801),(4501, -303),(1504, 1198),(-1499, 5697),(4, 4198),(1, -1803),(-7505, -3305),(6004, 1200)]
private def edges18 : Fin 14→V×V := ![(0, 2),(0, 5),(0, 8),(1, 4),(1, 5),(1, 8),(2, 7),(2, 9),(3, 6),(3, 7),(3, 9),(4, 6),(4, 7),(5, 6)]
private def lookup18 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges18 j==(a,b) || edges18 j==(b,a)).getD 0
private theorem ck18 : ∀ a b : V,(rep 18).Adj a b→
    edges18 (lookup18 a b)=(a,b) ∨ edges18 (lookup18 a b)=(b,a) := by decide
theorem model18_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 18) :=
  ⟨_,drawingOfInteger _ p18 edges18 (fun a b e=>⟨lookup18 a b,ck18 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p19 : V→ℤ×ℤ := ![(-11995, -3949),(-3526, 1697),(10588, -3958),(3533, 284),(710, -1131),(-3527, 277),(-706, 4517),(4937, -2541),(-4942, 3111),(4938, 1698)]
private def edges19 : Fin 14→V×V := ![(0, 2),(0, 5),(0, 8),(1, 5),(1, 6),(1, 8),(2, 7),(2, 9),(3, 6),(3, 7),(3, 9),(4, 5),(4, 6),(4, 7)]
private def lookup19 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges19 j==(a,b) || edges19 j==(b,a)).getD 0
private theorem ck19 : ∀ a b : V,(rep 19).Adj a b→
    edges19 (lookup19 a b)=(a,b) ∨ edges19 (lookup19 a b)=(b,a) := by decide
theorem model19_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 19) :=
  ⟨_,drawingOfInteger _ p19 edges19 (fun a b e=>⟨lookup19 a b,ck19 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def sub20 : K33Subdivision (rep 20) where
  left := ![1,3,4]
  right := ![5,6,7]
  right_inj := by decide
  link := ![![[1, 5],[1, 8, 0, 6],[1, 7]],![[3, 9, 2, 5],[3, 6],[3, 7]],![[4, 5],[4, 6],[4, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded20 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 20) := sub20.no_drawing

end CubicAttachment.TenTwoExit
