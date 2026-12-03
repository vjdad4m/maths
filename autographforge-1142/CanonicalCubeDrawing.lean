import AttachmentDrawing
import PortablePrisms

/-! The rooted drawing of the smallest planar one-exit component. -/
namespace CubicAttachment.CanonicalCubeDrawing
open Finset PlanarCertificates PlaneDiagram
set_option maxHeartbeats 0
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
end CubicAttachment.CanonicalCubeDrawing
