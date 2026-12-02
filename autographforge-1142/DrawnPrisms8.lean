import AttachmentDrawing
import PortablePrisms
import SmallCubic
import CubicGraft
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace CubicAttachment
namespace DrawnPrisms
open Finset PlanarCertificates PlaneDiagram
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000

namespace std10
abbrev K := SmallCubic.p10
abbrev V := Fin 26
private def coords : V → ℤ×ℤ := ![(-2377, 482),(2400, 510),(6647, 2704),(9343, 6672),(9938, 11412),(8220, 15872),(4660, 19075),(0, 20193),(-4652, 19067),(-8248, 15896),(-9939, 11433),(-9348, 6667),(-6625, 2722),(-1201, 5364),(1188, 5354),(3319, 6455),(4684, 8431),(4972, 10831),(4119, 13032),(2341, 14617),(-5, 15197),(-2332, 14636),(-4101, 13053),(-4969, 10812),(-4660, 8444),(-3309, 6477)]
private def endpoint : Fin 39 → V×V := ![(0, 1),(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 0),(13, 14),(14, 15),(15, 16),(16, 17),(17, 18),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 24),(24, 25),(25, 13),(0, 13),(1, 14),(2, 15),(3, 16),(4, 17),(5, 18),(6, 19),(7, 20),(8, 21),(9, 22),(10, 23),(11, 24),(12, 25)]
private def lookup (a b : V) : Fin 39 :=
  ((List.finRange 39).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
private def covers (a b : V) : Bool :=
  !(K.bit a b) || (endpoint (lookup a b) == (a,b)) || (endpoint (lookup a b) == (b,a))
private theorem cover_check : ∀ a b : V, covers a b = true := by decide
private theorem cover (a b : V) (h : K.G.Adj a b) :
    ∃ i,endpoint i=(a,b) ∨ endpoint i=(b,a) := by
  refine ⟨lookup a b,?_⟩
  have H := cover_check a b
  change K.bit a b=true at h
  simpa [covers,h] using H
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i → zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
theorem drawn : IndependentDrawing K.G (pos coords) :=
  drawingOfInteger K.G coords endpoint cover distinct unique nondeg sep inj
#print axioms drawn
end std10
end DrawnPrisms
end CubicAttachment
