import AttachmentKit
import PlaneDiagram

namespace CubicAttachment
open PlanarCertificates PlaneDiagram SimpleGraph Finset
set_option linter.unusedSimpArgs false

structure DrawnKit (K : Kit) where
  point : Fin K.size→Point
  ok : IndependentDrawing K.G point
  off : OffEdges K.G point
  port0 : point K.port=(0,0)
  horiz : ∀ a,-20000≤(point a).1 ∧ (point a).1≤20000
  above : ∀ a,0≤(point a).2

noncomputable def attachedOfInteger (K : Kit) {E : Type*}
    (coords : Fin K.size→ℤ×ℤ) (edge : E→Fin K.size×Fin K.size)
    (cover : ∀ a b,K.G.Adj a b → ∃ i,edge i=(a,b) ∨ edge i=(b,a))
    (distinct : ∀ i,(edge i).1≠(edge i).2)
    (unique : Function.Injective (ends edge))
    (nondeg : ∀ i a,a∉ends edge i → zDet coords (edge i).1 (edge i).2 a≠0)
    (sep : ∀ i j,Disjoint (ends edge i) (ends edge j) → ZSide coords edge i j ∨ ZSide coords edge j i)
    (inj : Function.Injective coords)
    (port : coords K.port=(0,0))
    (bounded : ∀ a,-20000≤(coords a).1 ∧ (coords a).1≤20000)
    (posY : ∀ a,0≤(coords a).2) : DrawnKit K where
  point := pos coords
  ok := independent_from_lists K.G edge cover _ (explicit_planar_drawing coords edge distinct unique nondeg sep inj).2.2
  off := off_from_lists K.G edge cover _ (explicit_planar_drawing coords edge distinct unique nondeg sep inj).2.1
  port0 := by simp [pos,port]
  horiz := fun a=>by dsimp [pos]; have b:=bounded a; exact ⟨by exact_mod_cast b.1,by exact_mod_cast b.2⟩
  above := fun a=>by dsimp [pos]; exact_mod_cast posY a

theorem drawingOfInteger {V E : Type*} [DecidableEq V] (G : SimpleGraph V)
    (coords : V→ℤ×ℤ) (edge : E→V×V)
    (cover : ∀ a b,G.Adj a b → ∃ i,edge i=(a,b) ∨ edge i=(b,a))
    (distinct : ∀ i,(edge i).1≠(edge i).2)
    (unique : Function.Injective (ends edge))
    (nondeg : ∀ i a,a∉ends edge i → zDet coords (edge i).1 (edge i).2 a≠0)
    (sep : ∀ i j,Disjoint (ends edge i) (ends edge j) → ZSide coords edge i j ∨ ZSide coords edge j i)
    (inj : Function.Injective coords) :
    IndependentDrawing G (pos coords) :=
  independent_from_lists G edge cover _ (explicit_planar_drawing coords edge distinct unique nondeg sep inj).2.2

#print axioms attachedOfInteger
#print axioms drawingOfInteger
end CubicAttachment
