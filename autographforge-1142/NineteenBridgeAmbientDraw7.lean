import NineteenBridgeAmbient
import AttachmentDrawing
import PlanarTheorem

namespace CubicAttachment.NineteenBridge
open Finset SimpleGraph PlanarCertificates PlaneDiagram
set_option maxHeartbeats 0
set_option maxRecDepth 35000


private def p28 : X→ℤ×ℤ := ![(-7923, 6390),(-17151, -2836),(-1533, -712),(-10759, 2854),(-2225, 3),(-7218, 703),(-7217, 4977),(-7197, 2845),(-10062, 2139),(-4361, 2132),(-8627, 1421),(-5788, 1428),(-109, -1415),(-19999, -4968),(16944, -4966),(-7925, 7110),(2028, -3558),(604, -2140),(3447, -4260),(4173, -3560),(14107, -2140),(9847, 2135),(8426, 716),(11260, -702),(11984, -1412),(10558, 700),(9838, 10),(14813, -2841)]
private def e28 : Fin 42→X×X := ![(0, 2),(0, 3),(0, 12),(1, 2),(1, 3),(1, 12),(2, 4),(3, 8),(4, 5),(4, 9),(5, 10),(5, 11),(6, 7),(6, 8),(6, 9),(7, 10),(7, 11),(8, 10),(9, 11),(12, 17),(13, 14),(13, 15),(13, 16),(14, 18),(14, 27),(15, 17),(15, 18),(16, 17),(16, 18),(19, 22),(19, 23),(19, 27),(20, 21),(20, 24),(20, 27),(21, 22),(21, 25),(22, 26),(23, 24),(23, 26),(24, 25),(25, 26)]
private def lookup28 (a b : X) : Fin 42 :=
  ((List.finRange 42).find? fun j=>e28 j==(a,b) || e28 j==(b,a)).getD 0
private theorem ck28 : ∀ a b : X,(ambient 28).Adj a b→
    e28 (lookup28 a b)=(a,b) ∨ e28 (lookup28 a b)=(b,a) := by decide
theorem ambient_planar28 : PlanarTheorem.HasIndependentEdgeDrawing (ambient 28) :=
  ⟨_,drawingOfInteger _ p28 e28 (fun a b h=>⟨lookup28 a b,ck28 a b h⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end CubicAttachment.NineteenBridge
