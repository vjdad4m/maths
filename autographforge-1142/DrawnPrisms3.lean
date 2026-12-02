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

namespace sub10
abbrev K := Prisms.p10
abbrev V := Fin 27
private def coords : V → ℤ×ℤ := ![(-2377, 482),(2400, 510),(6647, 2704),(9343, 6672),(9938, 11412),(8220, 15872),(4660, 19075),(0, 20193),(-4652, 19067),(-8248, 15896),(-9939, 11433),(-9348, 6667),(-6625, 2722),(-1201, 5364),(1188, 5354),(3319, 6455),(4684, 8431),(4972, 10831),(4119, 13032),(2341, 14617),(-5, 15197),(-2332, 14636),(-4101, 13053),(-4969, 10812),(-4660, 8444),(-3309, 6477),(0, 0)]
private def endpoint : Fin 40 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 0),(13, 14),(14, 15),(15, 16),(16, 17),(17, 18),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 24),(24, 25),(25, 13),(0, 13),(1, 14),(2, 15),(3, 16),(4, 17),(5, 18),(6, 19),(7, 20),(8, 21),(9, 22),(10, 23),(11, 24),(12, 25),(0, 26),(1, 26)]
private def lookup (a b : V) : Fin 40 :=
  ((List.finRange 40).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
noncomputable def drawn : DrawnKit K :=
  attachedOfInteger K coords endpoint cover distinct unique nondeg sep inj (by decide)
    (by decide) (by decide)
#print axioms drawn
end sub10

namespace sub11
abbrev K := Prisms.p11
abbrev V := Fin 29
private def coords : V → ℤ×ℤ := ![(-2217, 515),(2234, 508),(6247, 2448),(9002, 5901),(10012, 10259),(9030, 14607),(6226, 18054),(2233, 19998),(-2236, 19984),(-6221, 18088),(-9028, 14606),(-9995, 10257),(-8991, 5900),(-6216, 2411),(-1100, 5359),(1096, 5357),(3109, 6335),(4523, 8061),(5009, 10249),(4513, 12436),(3109, 14171),(1107, 15144),(-1115, 15135),(-3137, 14143),(-4496, 12416),(-4994, 10264),(-4520, 8076),(-3117, 6334),(0, 0)]
private def endpoint : Fin 43 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 13),(13, 0),(14, 15),(15, 16),(16, 17),(17, 18),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 24),(24, 25),(25, 26),(26, 27),(27, 14),(0, 14),(1, 15),(2, 16),(3, 17),(4, 18),(5, 19),(6, 20),(7, 21),(8, 22),(9, 23),(10, 24),(11, 25),(12, 26),(13, 27),(0, 28),(1, 28)]
private def lookup (a b : V) : Fin 43 :=
  ((List.finRange 43).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
noncomputable def drawn : DrawnKit K :=
  attachedOfInteger K coords endpoint cover distinct unique nondeg sep inj (by decide)
    (by decide) (by decide)
#print axioms drawn
end sub11

namespace sub12
abbrev K := Prisms.p12
abbrev V := Fin 31
private def coords : V → ℤ×ℤ := ![(-2069, 497),(2092, 502),(5867, 2195),(8640, 5284),(9955, 9233),(9520, 13390),(7425, 16988),(4047, 19436),(-11, 20289),(-4064, 19407),(-7430, 16966),(-9528, 13388),(-9953, 9220),(-8648, 5282),(-5873, 2176),(-1059, 5374),(1052, 5385),(2924, 6243),(4338, 7768),(4980, 9747),(4769, 11827),(3735, 13642),(2024, 14832),(15, 15271),(-2022, 14834),(-3711, 13645),(-4749, 11845),(-4963, 9769),(-4312, 7785),(-2925, 6217),(0, 0)]
private def endpoint : Fin 46 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 13),(13, 14),(14, 0),(15, 16),(16, 17),(17, 18),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 24),(24, 25),(25, 26),(26, 27),(27, 28),(28, 29),(29, 15),(0, 15),(1, 16),(2, 17),(3, 18),(4, 19),(5, 20),(6, 21),(7, 22),(8, 23),(9, 24),(10, 25),(11, 26),(12, 27),(13, 28),(14, 29),(0, 30),(1, 30)]
private def lookup (a b : V) : Fin 46 :=
  ((List.finRange 46).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
noncomputable def drawn : DrawnKit K :=
  attachedOfInteger K coords endpoint cover distinct unique nondeg sep inj (by decide)
    (by decide) (by decide)
#print axioms drawn
end sub12
end DrawnPrisms
end CubicAttachment
