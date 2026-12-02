import EightTwoExitModels
import AttachmentDrawing
import PlanarTheorem
import K33SubdivisionParity
import CommonNeighborFingerprint

/-! Integer drawings or explicit K₃,₃ subdivisions for the five boards, and exact ports. -/
namespace CubicAttachment.EightTwoExit
open Finset SimpleGraph PlanarCertificates PlaneDiagram ParitySegments
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private def sub0 : K33Subdivision (model (rep 0)) where
  left := ![0,4,5]
  right := ![1,2,3]
  right_inj := by decide
  link := ![![[0, 1],[0, 2],[0, 3]],![[4, 1],[4, 2],[4, 6, 3]],![[5, 1],[5, 2],[5, 7, 3]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

theorem excluded0 (h : PlanarTheorem.HasIndependentEdgeDrawing (model (rep 0))) : False :=
  sub0.no_drawing h

private def p1 : V→ℤ×ℤ := ![(-12002, -3922),(-2206, 5880),(-2207, 1),(11505, -3913),(3676, 3),(-4168, 1964),(5631, 1964),(-248, -1956)]
private def edges1 : Fin 11→V×V := ![(0, 1),(0, 2),(0, 3),(1, 4),(1, 5),(2, 5),(2, 7),(3, 6),(3, 7),(4, 6),(4, 7)]
private def lookup1 (a b : V) : Fin 11 :=
  ((List.finRange 11).find? fun j=>edges1 j==(a,b) || edges1 j==(b,a)).getD 0
private theorem ck1 : ∀ a b : V,(model (rep 1)).Adj a b→
    edges1 (lookup1 a b)=(a,b) ∨ edges1 (lookup1 a b)=(b,a) := by decide

theorem model1_planar : PlanarTheorem.HasIndependentEdgeDrawing (model (rep 1)) :=
  ⟨_,drawingOfInteger _ p1 edges1 (fun a b e=>⟨lookup1 a b,ck1 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem ports1 : ∀ a : V,(model (rep 1)).degree a=2 ↔ a=5 ∨ a=6 := by decide

private def swapMap1 : V→V := ![7,4,3,2,1,6,5,0]
noncomputable def swap1 : model (rep 1) ≃g model (rep 1) where
  toEquiv := Equiv.ofBijective swapMap1 ⟨by decide,Finite.surjective_of_injective (by decide)⟩
  map_rel_iff' := (by decide : ∀ a b : V, (model (rep 1)).Adj (swapMap1 a) (swapMap1 b) ↔
    (model (rep 1)).Adj a b) _ _

theorem swap1_a : swap1 5=6 := by decide
theorem swap1_b : swap1 6=5 := by decide

private def sub2 : K33Subdivision (model (rep 2)) where
  left := ![0,5,7]
  right := ![1,2,3]
  right_inj := by decide
  link := ![![[0, 1],[0, 2],[0, 3]],![[5, 1],[5, 2],[5, 6, 3]],![[7, 4, 1],[7, 2],[7, 3]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

theorem excluded2 (h : PlanarTheorem.HasIndependentEdgeDrawing (model (rep 2))) : False :=
  sub2.no_drawing h

private def sub3 : K33Subdivision (model (rep 3)) where
  left := ![0,5,6]
  right := ![1,2,4]
  right_inj := by decide
  link := ![![[0, 1],[0, 2],[0, 3, 7, 4]],![[5, 1],[5, 2],[5, 4]],![[6, 1],[6, 2],[6, 4]]]
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

theorem excluded3 (h : PlanarTheorem.HasIndependentEdgeDrawing (model (rep 3))) : False :=
  sub3.no_drawing h

private def p4 : V→ℤ×ℤ := ![(8157, -2885),(-3356, 958),(-11045, -4801),(2397, 4799),(-1444, 4797),(-7199, -957),(484, 2877),(11997, -4805)]
private def edges4 : Fin 11→V×V := ![(0, 1),(0, 2),(0, 3),(1, 5),(1, 6),(2, 5),(2, 7),(3, 6),(3, 7),(4, 5),(4, 6)]
private def lookup4 (a b : V) : Fin 11 :=
  ((List.finRange 11).find? fun j=>edges4 j==(a,b) || edges4 j==(b,a)).getD 0
private theorem ck4 : ∀ a b : V,(model (rep 4)).Adj a b→
    edges4 (lookup4 a b)=(a,b) ∨ edges4 (lookup4 a b)=(b,a) := by decide

theorem model4_planar : PlanarTheorem.HasIndependentEdgeDrawing (model (rep 4)) :=
  ⟨_,drawingOfInteger _ p4 edges4 (fun a b e=>⟨lookup4 a b,ck4 a b e⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem ports4 : ∀ a : V,(model (rep 4)).degree a=2 ↔ a=4 ∨ a=7 := by decide

private def swapMap4 : V→V := ![1,0,5,6,7,2,3,4]
noncomputable def swap4 : model (rep 4) ≃g model (rep 4) where
  toEquiv := Equiv.ofBijective swapMap4 ⟨by decide,Finite.surjective_of_injective (by decide)⟩
  map_rel_iff' := (by decide : ∀ a b : V, (model (rep 4)).Adj (swapMap4 a) (swapMap4 b) ↔
    (model (rep 4)).Adj a b) _ _

theorem swap4_a : swap4 4=7 := by decide
theorem swap4_b : swap4 7=4 := by decide

theorem different_planar_models : IsEmpty (model (rep 1) ≃g model (rep 4)) := by
  constructor
  intro f
  have E := CommonNeighbor.signature_iso f
  have ne : CommonNeighbor.signature (model (rep 1)) ≠
      CommonNeighbor.signature (model (rep 4)) := by decide
  exact ne E

#print axioms model1_planar
#print axioms model4_planar
#print axioms different_planar_models
#print axioms excluded0
#print axioms excluded2
#print axioms excluded3
end CubicAttachment.EightTwoExit
