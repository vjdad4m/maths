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

namespace sub1
abbrev K := Prisms.p1
abbrev V := Fin 9
private def coords : V → ℤ×ℤ := ![(-7083, 516),(7055, 496),(7058, 14653),(-7063, 14652),(-3532, 4029),(3522, 4047),(3517, 11111),(-3529, 11125),(0, 0)]
private def endpoint : Fin 13 → V×V := ![(1, 2),(2, 3),(3, 0),(4, 5),(5, 6),(6, 7),(7, 4),(0, 4),(1, 5),(2, 6),(3, 7),(0, 8),(1, 8)]
private def lookup (a b : V) : Fin 13 :=
  ((List.finRange 13).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub1

namespace sub2
abbrev K := Prisms.p2
abbrev V := Fin 11
private def coords : V → ℤ×ℤ := ![(-5895, 485),(5863, 503),(9501, 11679),(-4, 18608),(-9518, 11698),(-2957, 4562),(2929, 4552),(4775, 10140),(12, 13593),(-4741, 10143),(0, 0)]
private def endpoint : Fin 16 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 0),(5, 6),(6, 7),(7, 8),(8, 9),(9, 5),(0, 5),(1, 6),(2, 7),(3, 8),(4, 9),(0, 10),(1, 10)]
private def lookup (a b : V) : Fin 16 :=
  ((List.finRange 16).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub2

namespace sub3
abbrev K := Prisms.p3
abbrev V := Fin 13
private def coords : V → ℤ×ℤ := ![(-5005, 517),(5014, 488),(10003, 9178),(5010, 17841),(-4983, 17805),(-9982, 9140),(-2490, 4826),(2515, 4824),(4992, 9170),(2514, 13505),(-2490, 13495),(-4980, 9149),(0, 0)]
private def endpoint : Fin 19 → V×V := ![(1, 2),(2, 3),(3, 4),(4, 5),(5, 0),(6, 7),(7, 8),(8, 9),(9, 10),(10, 11),(11, 6),(0, 6),(1, 7),(2, 8),(3, 9),(4, 10),(5, 11),(0, 12),(1, 12)]
private def lookup (a b : V) : Fin 19 :=
  ((List.finRange 19).find? fun i => endpoint i == (a,b) || endpoint i == (b,a)).getD 0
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
end sub3
end DrawnPrisms
end CubicAttachment
