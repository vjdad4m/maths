import ElevenClassLogic
import K33SubdivisionParity
import AttachmentDrawing

namespace CubicAttachment.ElevenPort
open Finset SimpleGraph PlanarCertificates PlaneDiagram ParitySegments
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def Distinguished (m : Model) : Prop := m=3 ∨ m=8 ∨ m=9

private def partA0 : Fin 3→V := ![4,8,9]
private def partB0 : Fin 3→V := ![5,6,7]
private def routes0 : Fin 3→Fin 3→List V := ![![[4,2,1,3,5],[4,6],[4,7]],![[8,5],[8,6],[8,7]],![[9,5],[9,6],[9,7]]]

private def obstruction0 : K33Subdivision (model 0) where
  left := partA0
  right := partB0
  right_inj := by decide
  link := routes0
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA1 : Fin 3→V := ![4,8,9]
private def partB1 : Fin 3→V := ![5,6,7]
private def routes1 : Fin 3→Fin 3→List V := ![![[4,1,2,5],[4,3,6],[4,7]],![[8,5],[8,6],[8,7]],![[9,5],[9,6],[9,7]]]

private def obstruction1 : K33Subdivision (model 1) where
  left := partA1
  right := partB1
  right_inj := by decide
  link := routes1
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA2 : Fin 3→V := ![4,8,9]
private def partB2 : Fin 3→V := ![5,6,7]
private def routes2 : Fin 3→Fin 3→List V := ![![[4,2,1,5],[4,3,6],[4,7]],![[8,5],[8,6],[8,7]],![[9,5],[9,6],[9,7]]]

private def obstruction2 : K33Subdivision (model 2) where
  left := partA2
  right := partB2
  right_inj := by decide
  link := routes2
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA4 : Fin 3→V := ![4,7,9]
private def partB4 : Fin 3→V := ![5,6,8]
private def routes4 : Fin 3→Fin 3→List V := ![![[4,1,2,5],[4,6],[4,8]],![[7,5],[7,3,6],[7,8]],![[9,5],[9,6],[9,8]]]

private def obstruction4 : K33Subdivision (model 4) where
  left := partA4
  right := partB4
  right_inj := by decide
  link := routes4
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA5 : Fin 3→V := ![4,7,9]
private def partB5 : Fin 3→V := ![5,6,8]
private def routes5 : Fin 3→Fin 3→List V := ![![[4,0,10,1,5],[4,6],[4,8]],![[7,5],[7,3,6],[7,8]],![[9,5],[9,6],[9,8]]]

private def obstruction5 : K33Subdivision (model 5) where
  left := partA5
  right := partB5
  right_inj := by decide
  link := routes5
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA6 : Fin 3→V := ![3,8,9]
private def partB6 : Fin 3→V := ![5,6,7]
private def routes6 : Fin 3→Fin 3→List V := ![![[3,0,10,1,5],[3,6],[3,7]],![[8,4,2,5],[8,6],[8,7]],![[9,5],[9,6],[9,7]]]

private def obstruction6 : K33Subdivision (model 6) where
  left := partA6
  right := partB6
  right_inj := by decide
  link := routes6
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA7 : Fin 3→V := ![1,8,9]
private def partB7 : Fin 3→V := ![5,6,7]
private def routes7 : Fin 3→Fin 3→List V := ![![[1,10,0,2,5],[1,6],[1,7]],![[8,4,3,5],[8,6],[8,7]],![[9,5],[9,6],[9,7]]]

private def obstruction7 : K33Subdivision (model 7) where
  left := partA7
  right := partB7
  right_inj := by decide
  link := routes7
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA10 : Fin 3→V := ![4,7,9]
private def partB10 : Fin 3→V := ![5,6,8]
private def routes10 : Fin 3→Fin 3→List V := ![![[4,1,5],[4,2,6],[4,8]],![[7,3,5],[7,6],[7,8]],![[9,5],[9,6],[9,8]]]

private def obstruction10 : K33Subdivision (model 10) where
  left := partA10
  right := partB10
  right_inj := by decide
  link := routes10
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA11 : Fin 3→V := ![4,7,9]
private def partB11 : Fin 3→V := ![5,6,8]
private def routes11 : Fin 3→Fin 3→List V := ![![[4,2,5],[4,1,6],[4,8]],![[7,3,5],[7,6],[7,8]],![[9,5],[9,6],[9,8]]]

private def obstruction11 : K33Subdivision (model 11) where
  left := partA11
  right := partB11
  right_inj := by decide
  link := routes11
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA12 : Fin 3→V := ![1,7,9]
private def partB12 : Fin 3→V := ![5,6,8]
private def routes12 : Fin 3→Fin 3→List V := ![![[1,3,5],[1,10,0,6],[1,8]],![[7,4,5],[7,6],[7,8]],![[9,5],[9,6],[9,8]]]

private def obstruction12 : K33Subdivision (model 12) where
  left := partA12
  right := partB12
  right_inj := by decide
  link := routes12
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA13 : Fin 3→V := ![5,7,9]
private def partB13 : Fin 3→V := ![6,1,8]
private def routes13 : Fin 3→Fin 3→List V := ![![[5,3,6],[5,0,10,1],[5,8]],![[7,4,6],[7,1],[7,8]],![[9,6],[9,1],[9,8]]]

private def obstruction13 : K33Subdivision (model 13) where
  left := partA13
  right := partB13
  right_inj := by decide
  link := routes13
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA14 : Fin 3→V := ![6,1,9]
private def partB14 : Fin 3→V := ![7,0,8]
private def routes14 : Fin 3→Fin 3→List V := ![![[6,3,7],[6,4,0],[6,8]],![[1,5,7],[1,10,0],[1,8]],![[9,7],[9,0],[9,8]]]

private def obstruction14 : K33Subdivision (model 14) where
  left := partA14
  right := partB14
  right_inj := by decide
  link := routes14
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA15 : Fin 3→V := ![6,8,1]
private def partB15 : Fin 3→V := ![7,0,9]
private def routes15 : Fin 3→Fin 3→List V := ![![[6,3,7],[6,4,0],[6,9]],![[8,5,7],[8,0],[8,9]],![[1,7],[1,10,0],[1,9]]]

private def obstruction15 : K33Subdivision (model 15) where
  left := partA15
  right := partB15
  right_inj := by decide
  link := routes15
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA16 : Fin 3→V := ![3,8,9]
private def partB16 : Fin 3→V := ![6,5,7]
private def routes16 : Fin 3→Fin 3→List V := ![![[3,0,2,6],[3,5],[3,7]],![[8,6],[8,4,1,5],[8,7]],![[9,6],[9,5],[9,7]]]

private def obstruction16 : K33Subdivision (model 16) where
  left := partA16
  right := partB16
  right_inj := by decide
  link := routes16
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA17 : Fin 3→V := ![3,8,9]
private def partB17 : Fin 3→V := ![6,5,7]
private def routes17 : Fin 3→Fin 3→List V := ![![[3,0,10,1,6],[3,5],[3,7]],![[8,6],[8,4,2,5],[8,7]],![[9,6],[9,5],[9,7]]]

private def obstruction17 : K33Subdivision (model 17) where
  left := partA17
  right := partB17
  right_inj := by decide
  link := routes17
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA18 : Fin 3→V := ![4,8,9]
private def partB18 : Fin 3→V := ![5,6,7]
private def routes18 : Fin 3→Fin 3→List V := ![![[4,1,5],[4,2,6],[4,7]],![[8,5],[8,6],[8,3,7]],![[9,5],[9,6],[9,7]]]

private def obstruction18 : K33Subdivision (model 18) where
  left := partA18
  right := partB18
  right_inj := by decide
  link := routes18
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA19 : Fin 3→V := ![4,8,9]
private def partB19 : Fin 3→V := ![5,6,7]
private def routes19 : Fin 3→Fin 3→List V := ![![[4,2,5],[4,3,6],[4,7]],![[8,5],[8,6],[8,1,7]],![[9,5],[9,6],[9,7]]]

private def obstruction19 : K33Subdivision (model 19) where
  left := partA19
  right := partB19
  right_inj := by decide
  link := routes19
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA20 : Fin 3→V := ![5,8,9]
private def partB20 : Fin 3→V := ![1,6,7]
private def routes20 : Fin 3→Fin 3→List V := ![![[5,0,10,1],[5,3,6],[5,7]],![[8,1],[8,6],[8,4,7]],![[9,1],[9,6],[9,7]]]

private def obstruction20 : K33Subdivision (model 20) where
  left := partA20
  right := partB20
  right_inj := by decide
  link := routes20
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA21 : Fin 3→V := ![5,8,9]
private def partB21 : Fin 3→V := ![6,7,1]
private def routes21 : Fin 3→Fin 3→List V := ![![[5,3,6],[5,4,7],[5,1]],![[8,6],[8,7],[8,0,10,1]],![[9,6],[9,7],[9,1]]]

private def obstruction21 : K33Subdivision (model 21) where
  left := partA21
  right := partB21
  right_inj := by decide
  link := routes21
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

private def partA22 : Fin 3→V := ![4,7,9]
private def partB22 : Fin 3→V := ![5,6,8]
private def routes22 : Fin 3→Fin 3→List V := ![![[4,1,5],[4,6],[4,8]],![[7,5],[7,2,6],[7,8]],![[9,5],[9,6],[9,3,8]]]

private def obstruction22 : K33Subdivision (model 22) where
  left := partA22
  right := partB22
  right_inj := by decide
  link := routes22
  head_link := by decide
  tail_link := by decide
  adj_link := by decide
  independent_links := by decide

theorem only_three (m : Model) (plane : PlanarTheorem.HasIndependentEdgeDrawing (model m)) :
    Distinguished m := by
  fin_cases m
  · exact (obstruction0.no_drawing plane).elim
  · exact (obstruction1.no_drawing plane).elim
  · exact (obstruction2.no_drawing plane).elim
  · unfold Distinguished; decide
  · exact (obstruction4.no_drawing plane).elim
  · exact (obstruction5.no_drawing plane).elim
  · exact (obstruction6.no_drawing plane).elim
  · exact (obstruction7.no_drawing plane).elim
  · unfold Distinguished; decide
  · unfold Distinguished; decide
  · exact (obstruction10.no_drawing plane).elim
  · exact (obstruction11.no_drawing plane).elim
  · exact (obstruction12.no_drawing plane).elim
  · exact (obstruction13.no_drawing plane).elim
  · exact (obstruction14.no_drawing plane).elim
  · exact (obstruction15.no_drawing plane).elim
  · exact (obstruction16.no_drawing plane).elim
  · exact (obstruction17.no_drawing plane).elim
  · exact (obstruction18.no_drawing plane).elim
  · exact (obstruction19.no_drawing plane).elim
  · exact (obstruction20.no_drawing plane).elim
  · exact (obstruction21.no_drawing plane).elim
  · exact (obstruction22.no_drawing plane).elim

namespace D3
private def coords : V→ℤ×ℤ := ![(-9004,-9991),(-10003,-9002),(-9254,-9244),(9991,-9999),(-9995,9993),(-4996,-5003),(9996,10002),(4994,-5009),(-5009,5006),(5010,4994),(-9497,-9506)]
private def endpoint : Fin 16→V×V := ![(0,2),(0,3),(0,10),(1,2),(1,4),(1,10),(2,5),(3,6),(3,7),(4,6),(4,8),(5,7),(5,8),(6,9),(7,9),(8,9)]
private def lookup (a b : V) : Fin 16 :=
  ((List.finRange 16).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 3 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 3).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
theorem drawn : PlanarTheorem.HasIndependentEdgeDrawing (model 3) :=
  ⟨_,drawingOfInteger _ coords endpoint covers distinct unique nondeg sep inj⟩
end D3

namespace D8
private def coords : V→ℤ×ℤ := ![(9993,-2),(4991,3),(3095,9516),(3088,-9505),(1546,4764),(1541,-4752),(-8100,5883),(-8096,-5874),(-4049,2933),(-4051,-2935),(7498,-3)]
private def endpoint : Fin 16→V×V := ![(0,2),(0,3),(0,10),(1,4),(1,5),(1,10),(2,4),(2,6),(3,5),(3,7),(4,8),(5,9),(6,7),(6,8),(7,9),(8,9)]
private def lookup (a b : V) : Fin 16 :=
  ((List.finRange 16).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 8 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 8).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
theorem drawn : PlanarTheorem.HasIndependentEdgeDrawing (model 8) :=
  ⟨_,drawingOfInteger _ coords endpoint covers distinct unique nondeg sep inj⟩
end D8

namespace D9
private def coords : V→ℤ×ℤ := ![(9995,2),(3098,9515),(4999,7),(3089,-9511),(1551,4763),(1552,-4745),(-8080,5886),(-8089,-5883),(-4051,2948),(-4043,-2933),(6549,4763)]
private def endpoint : Fin 16→V×V := ![(0,2),(0,3),(0,10),(1,4),(1,6),(1,10),(2,4),(2,5),(3,5),(3,7),(4,8),(5,9),(6,7),(6,8),(7,9),(8,9)]
private def lookup (a b : V) : Fin 16 :=
  ((List.finRange 16).find? fun i=>endpoint i==(a,b) || endpoint i==(b,a)).getD 0
private theorem ck : ∀ a b : V,bit 9 a b = true →
    endpoint (lookup a b)=(a,b) ∨ endpoint (lookup a b)=(b,a) := by decide
private theorem covers (a b : V) (ab : (model 9).Adj a b) :
    ∃ e,endpoint e=(a,b)∨endpoint e=(b,a) := ⟨lookup a b,ck a b ab⟩
private theorem distinct : ∀ i,(endpoint i).1≠(endpoint i).2 := by decide
private theorem unique : Function.Injective (ends endpoint) := by decide
private theorem nondeg : ∀ i a,a∉ends endpoint i→zDet coords (endpoint i).1 (endpoint i).2 a≠0 := by decide
private theorem sep : ∀ i j,Disjoint (ends endpoint i) (ends endpoint j) →
    ZSide coords endpoint i j ∨ ZSide coords endpoint j i := by decide
private theorem inj : Function.Injective coords := by decide
theorem drawn : PlanarTheorem.HasIndependentEdgeDrawing (model 9) :=
  ⟨_,drawingOfInteger _ coords endpoint covers distinct unique nondeg sep inj⟩
end D9

theorem three_drawn (m : Model) (h : Distinguished m) :
    PlanarTheorem.HasIndependentEdgeDrawing (model m) := by
  rcases h with rfl|rfl|rfl
  · exact D3.drawn
  · exact D8.drawn
  · exact D9.drawn

theorem geometry_exact (m : Model) :
    PlanarTheorem.HasIndependentEdgeDrawing (model m) ↔ Distinguished m :=
  ⟨only_three m,three_drawn m⟩

#print axioms geometry_exact
end CubicAttachment.ElevenPort
