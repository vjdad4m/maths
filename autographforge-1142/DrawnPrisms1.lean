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

namespace sub4
abbrev K := Prisms.p4
abbrev V := Fin 15
private def coords : V → ℤ×ℤ := ![(-4344, 499),(4325, 505),(9759, 7273),(7803, 15729),(-19, 19515),(-7803, 15743),(-9766, 7278),(-2156, 5019),(2172, 5002),(4866, 8383),(3905, 12620),(-19, 14506),(-3912, 12619),(-4885, 8396),(0, 0)]
private def endpoint : Fin 22 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 0),(7, 8),(8, 9),(9, 10),(10, 11),(11, 12),(12, 13),(13, 7),(0, 7),(1, 8),(2, 9),(3, 10),(4, 11),(5, 12),(6, 13),(0, 14),(1, 14)]
private def lookup (a b : V) : Fin 22 :=
  ((List.finRange 22).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub4

namespace sub5
abbrev K := Prisms.p5
abbrev V := Fin 17
private def coords : V → ℤ×ℤ := ![(-3808, 496),(3829, 513),(9220, 5921),(9234, 13549),(3817, 18965),(-3824, 18988),(-9244, 13570),(-9225, 5898),(-1897, 5114),(1893, 5112),(4625, 7822),(4610, 11656),(1903, 14342),(-1925, 14377),(-4600, 11660),(-4631, 7813),(0, 0)]
private def endpoint : Fin 25 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 0),(8, 9),(9, 10),(10, 11),(11, 12),(12, 13),(13, 14),(14, 15),(15, 8),(0, 8),(1, 9),(2, 10),(3, 11),(4, 12),(5, 13),(6, 14),(7, 15),(0, 16),(1, 16)]
private def lookup (a b : V) : Fin 25 :=
  ((List.finRange 25).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub5

namespace sub6
abbrev K := Prisms.p6
abbrev V := Fin 19
private def coords : V → ℤ×ℤ := ![(-3404, 485),(3431, 496),(8642, 4877),(9837, 11650),(6438, 17560),(0, 19878),(-6431, 17568),(-9856, 11639),(-8646, 4911),(-1724, 5190),(1726, 5213),(4326, 7416),(4909, 10772),(3215, 13712),(3, 14903),(-3218, 13735),(-4938, 10757),(-4310, 7395),(0, 0)]
private def endpoint : Fin 28 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 6),(6, 7),(7, 8),(8, 0),(9, 10),(10, 11),(11, 12),(12, 13),(13, 14),(14, 15),(15, 16),(16, 17),(17, 9),(0, 9),(1, 10),(2, 11),(3, 12),(4, 13),(5, 14),(6, 15),(7, 16),(8, 17),(0, 18),(1, 18)]
private def lookup (a b : V) : Fin 28 :=
  ((List.finRange 28).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub6
end DrawnPrisms
end CubicAttachment
