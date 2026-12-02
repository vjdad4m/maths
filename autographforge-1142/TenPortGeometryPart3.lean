import TenPortBoardModels
import AttachmentDrawing
import K33SubdivisionParity

namespace CubicAttachment.TenTwoExit
open Finset SimpleGraph PlanarCertificates PlaneDiagram ParitySegments
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def p21 : V→ℤ×ℤ := ![(-10331, -4885),(-3350, -699),(12001, -4886),(836, 3492),(-1956, 2091),(3633, -2091),(2234, 696),(-561, 4885),(-4749, -3489),(2236, 4885)]
private def edges21 : Fin 14→V×V := ![(0, 2),(0, 7),(0, 8),(1, 4),(1, 5),(1, 8),(2, 5),(2, 9),(3, 6),(3, 7),(3, 9),(4, 6),(4, 7),(5, 6)]
private def lookup21 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges21 j==(a,b) || edges21 j==(b,a)).getD 0
private theorem ck21 : ∀ a b : V,(rep 21).Adj a b→
    edges21 (lookup21 a b)=(a,b) ∨ edges21 (lookup21 a b)=(b,a) := by decide
theorem model21_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 21) :=
  ⟨_,drawingOfInteger _ p21 edges21 (fun a b e=>⟨lookup21 a b,ck21 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p22 : V→ℤ×ℤ := ![(-11136, -4915),(-6791, -2024),(1879, 5210),(4771, 864),(11996, -4914),(-2461, 3754),(7664, -581),(-1011, 2315),(-6799, -3469),(1883, 3758)]
private def edges22 : Fin 14→V×V := ![(0, 4),(0, 5),(0, 8),(1, 4),(1, 5),(1, 8),(2, 6),(2, 7),(2, 9),(3, 6),(3, 7),(3, 9),(4, 6),(5, 7)]
private def lookup22 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges22 j==(a,b) || edges22 j==(b,a)).getD 0
private theorem ck22 : ∀ a b : V,(rep 22).Adj a b→
    edges22 (lookup22 a b)=(a,b) ∨ edges22 (lookup22 a b)=(b,a) := by decide
theorem model22_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 22) :=
  ⟨_,drawingOfInteger _ p22 edges22 (fun a b e=>⟨lookup22 a b,ck22 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p23 : V→ℤ×ℤ := ![(-11998, -4717),(2290, -1859),(-574, 6715),(-573, 5286),(10859, -4711),(-6288, 999),(855, -433),(6566, -425),(2285, -3283),(-3424, 2427)]
private def edges23 : Fin 14→V×V := ![(0, 4),(0, 5),(0, 8),(1, 4),(1, 6),(1, 8),(2, 5),(2, 7),(2, 9),(3, 6),(3, 7),(3, 9),(4, 7),(5, 6)]
private def lookup23 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges23 j==(a,b) || edges23 j==(b,a)).getD 0
private theorem ck23 : ∀ a b : V,(rep 23).Adj a b→
    edges23 (lookup23 a b)=(a,b) ∨ edges23 (lookup23 a b)=(b,a) := by decide
theorem model23_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 23) :=
  ⟨_,drawingOfInteger _ p23 edges23 (fun a b e=>⟨lookup23 a b,ck23 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p24 : V→ℤ×ℤ := ![(-12002, -4804),(-4498, -295),(1497, 5697),(4496, 1198),(-4502, -1805),(12004, -4804),(8998, -3303),(-1501, 2700),(-6004, 1199),(1498, 4196)]
private def edges24 : Fin 14→V×V := ![(0, 4),(0, 5),(0, 8),(1, 4),(1, 7),(1, 8),(2, 5),(2, 7),(2, 9),(3, 6),(3, 7),(3, 9),(4, 6),(5, 6)]
private def lookup24 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges24 j==(a,b) || edges24 j==(b,a)).getD 0
private theorem ck24 : ∀ a b : V,(rep 24).Adj a b→
    edges24 (lookup24 a b)=(a,b) ∨ edges24 (lookup24 a b)=(b,a) := by decide
theorem model24_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 24) :=
  ⟨_,drawingOfInteger _ p24 edges24 (fun a b e=>⟨lookup24 a b,ck24 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def p25 : V→ℤ×ℤ := ![(-12004, -4827),(-1752, 2486),(7023, -3362),(1170, 1024),(11413, -4832),(-3217, -1905),(1167, 5411),(-3218, -438),(-3224, 3956),(2632, 2491)]
private def edges25 : Fin 14→V×V := ![(0, 4),(0, 5),(0, 8),(1, 6),(1, 7),(1, 8),(2, 4),(2, 5),(2, 9),(3, 6),(3, 7),(3, 9),(4, 6),(5, 7)]
private def lookup25 (a b : V) : Fin 14 :=
  ((List.finRange 14).find? fun j=>edges25 j==(a,b) || edges25 j==(b,a)).getD 0
private theorem ck25 : ∀ a b : V,(rep 25).Adj a b→
    edges25 (lookup25 a b)=(a,b) ∨ edges25 (lookup25 a b)=(b,a) := by decide
theorem model25_planar : PlanarTheorem.HasIndependentEdgeDrawing (rep 25) :=
  ⟨_,drawingOfInteger _ p25 edges25 (fun a b e=>⟨lookup25 a b,ck25 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private def sub26 : K33Subdivision (rep 26) where
  left := ![3,4,5]
  right := ![2,6,7]
  right_inj := by decide
  link := ![![[3, 9, 2],[3, 6],[3, 7]],![[4, 2],[4, 0, 6],[4, 7]],![[5, 2],[5, 6],[5, 1, 7]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded26 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 26) := sub26.no_drawing

private def sub27 : K33Subdivision (rep 27) where
  left := ![0,5,6]
  right := ![1,3,4]
  right_inj := by decide
  link := ![![[0, 8, 1],[0, 7, 3],[0, 4]],![[5, 1],[5, 2, 9, 3],[5, 4]],![[6, 1],[6, 3],[6, 4]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide
theorem excluded27 : ¬ PlanarTheorem.HasIndependentEdgeDrawing (rep 27) := sub27.no_drawing

end CubicAttachment.TenTwoExit
