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

namespace sub7
abbrev K := Prisms.p7
abbrev V := Fin 21
private def coords : V → ℤ×ℤ := ![(-3090, 489),(3095, 483),(8074, 4147),(9986, 10014),(8107, 15871),(3102, 19514),(-3108, 19506),(-8083, 15894),(-10016, 10006),(-8105, 4148),(-1538, 5238),(1561, 5242),(4039, 7092),(5020, 10028),(4028, 12965),(1562, 14771),(-1562, 14760),(-4063, 12964),(-5012, 10009),(-4039, 7061),(0, 0)]
private def endpoint : Fin 31 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 0),(10, 11),(11, 12),(12, 13),(13, 14),(14, 15),(15, 16),(16, 17),(17, 18),(18, 19),(19, 10),(0, 10),(1, 11),(2, 12),(3, 13),(4, 14),(5, 15),(6, 16),(7, 17),(8, 18),(9, 19),(0, 20),(1, 20)]
private def lookup (a b : V) : Fin 31 :=
  ((List.finRange 31).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub7

namespace sub8
abbrev K := Prisms.p8
abbrev V := Fin 23
private def coords : V → ℤ×ℤ := ![(-2823, 503),(2821, 488),(7549, 3528),(9883, 8660),(9091, 14261),(5399, 18512),(-19, 20104),(-5395, 18516),(-9092, 14260),(-9882, 8664),(-7552, 3531),(-1398, 5291),(1390, 5294),(3792, 6827),(4959, 9387),(4535, 12168),(2689, 14285),(4, 15114),(-2699, 14287),(-4565, 12173),(-4954, 9368),(-3768, 6834),(0, 0)]
private def endpoint : Fin 34 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 0),(11, 12),(12, 13),(13, 14),(14, 15),(15, 16),(16, 17),(17, 18),(18, 19),(19, 20),(20, 21),(21, 11),(0, 11),(1, 12),(2, 13),(3, 14),(4, 15),(5, 16),(6, 17),(7, 18),(8, 19),(9, 20),(10, 21),(0, 22),(1, 22)]
private def lookup (a b : V) : Fin 34 :=
  ((List.finRange 34).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub8

namespace sub9
abbrev K := Prisms.p9
abbrev V := Fin 25
private def coords : V → ℤ×ℤ := ![(-2579, 519),(2591, 497),(7059, 3079),(9639, 7572),(9671, 12756),(7089, 17215),(2589, 19834),(-2569, 19801),(-7067, 17220),(-9651, 12754),(-9669, 7561),(-7076, 3071),(-1307, 5318),(1306, 5347),(3520, 6628),(4816, 8863),(4823, 11447),(3542, 13680),(1291, 14982),(-1289, 14986),(-3535, 13677),(-4838, 11433),(-4824, 8848),(-3532, 6635),(0, 0)]
private def endpoint : Fin 37 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 0),(12, 13),(13, 14),(14, 15),(15, 16),(16, 17),(17, 18),(18, 19),(19, 20),(20, 21),(21, 22),(22, 23),(23, 12),(0, 12),(1, 13),(2, 14),(3, 15),(4, 16),(5, 17),(6, 18),(7, 19),(8, 20),(9, 21),(10, 22),(11, 23),(0, 24),(1, 24)]
private def lookup (a b : V) : Fin 37 :=
  ((List.finRange 37).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub9
end DrawnPrisms
end CubicAttachment
