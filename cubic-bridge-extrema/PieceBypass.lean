import PortablePrisms
import Mathlib.Tactic.FinCases

namespace CubicExtremalCut
open Finset SimpleGraph CubicAttachment
open scoped Sym2
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

namespace Bypassp07
abbrev V := Fin 7
abbrev G : SimpleGraph V := Prisms.p0.G
private instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable (Prisms.p0.bit a b=true))
private instance (a b : V) : DecidableRel (G.deleteEdges {s(a,b)}).Adj :=
  fun x y=>decidable_of_iff (G.Adj x y ∧ s(x,y)≠s(a,b)) (by simp)
private def edges : Fin 10→V×V := ![(0,4),(0,5),(0,6),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6)]
private def findEdge (a b : V) : Fin 10 :=
  ((List.finRange 10).find? fun i=>edges i==(a,b) || edges i==(b,a)).getD 0
private theorem covers : ∀ a b : V,G.Adj a b→edges (findEdge a b)=(a,b)∨edges (findEdge a b)=(b,a) := by decide
private theorem witness (i : Fin 10) : (G.deleteEdges {s((edges i).1,(edges i).2)}).Reachable (edges i).1 (edges i).2 := by
  fin_cases i
  · exact ⟨.cons (v:=5) (by decide) (.cons (v:=1) (by decide) (.cons (v:=4) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=4) (by decide) (.cons (v:=1) (by decide) (.cons (v:=5) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=4) (by decide) (.cons (v:=1) (by decide) (.cons (v:=3) (by decide) (.cons (v:=6) (by decide) (.nil))))⟩
  · exact ⟨.cons (v:=4) (by decide) (.cons (v:=2) (by decide) (.cons (v:=3) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=3) (by decide) (.cons (v:=2) (by decide) (.cons (v:=4) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=3) (by decide) (.cons (v:=2) (by decide) (.cons (v:=5) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=4) (by decide) (.cons (v:=1) (by decide) (.cons (v:=3) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=3) (by decide) (.cons (v:=1) (by decide) (.cons (v:=4) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=3) (by decide) (.cons (v:=1) (by decide) (.cons (v:=5) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=1) (by decide) (.cons (v:=4) (by decide) (.cons (v:=0) (by decide) (.cons (v:=6) (by decide) (.nil))))⟩

theorem none {a b : V} (ab : G.Adj a b) : ¬G.IsBridge s(a,b) := by
  have P := witness (findEdge a b)
  rcases covers a b ab with e|e
  · rw [e] at P
    exact fun h=>h P
  · rw [e] at P
    change (G.deleteEdges {s(b,a)}).Reachable b a at P
    rw [Sym2.eq_swap] at P
    exact fun h=>h P.symm
#print axioms none
end Bypassp07

namespace Bypassp19
abbrev V := Fin 9
abbrev G : SimpleGraph V := Prisms.p1.G
private instance : DecidableRel G.Adj := fun a b=>inferInstanceAs (Decidable (Prisms.p1.bit a b=true))
private instance (a b : V) : DecidableRel (G.deleteEdges {s(a,b)}).Adj :=
  fun x y=>decidable_of_iff (G.Adj x y ∧ s(x,y)≠s(a,b)) (by simp)
private def edges : Fin 13→V×V := ![(0,3),(0,4),(0,8),(1,2),(1,5),(1,8),(2,3),(2,6),(3,7),(4,5),(4,7),(5,6),(6,7)]
private def findEdge (a b : V) : Fin 13 :=
  ((List.finRange 13).find? fun i=>edges i==(a,b) || edges i==(b,a)).getD 0
private theorem covers : ∀ a b : V,G.Adj a b→edges (findEdge a b)=(a,b)∨edges (findEdge a b)=(b,a) := by decide
private theorem witness (i : Fin 13) : (G.deleteEdges {s((edges i).1,(edges i).2)}).Reachable (edges i).1 (edges i).2 := by
  fin_cases i
  · exact ⟨.cons (v:=4) (by decide) (.cons (v:=7) (by decide) (.cons (v:=3) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=3) (by decide) (.cons (v:=7) (by decide) (.cons (v:=4) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=3) (by decide) (.cons (v:=2) (by decide) (.cons (v:=1) (by decide) (.cons (v:=8) (by decide) (.nil))))⟩
  · exact ⟨.cons (v:=5) (by decide) (.cons (v:=6) (by decide) (.cons (v:=2) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=2) (by decide) (.cons (v:=6) (by decide) (.cons (v:=5) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=2) (by decide) (.cons (v:=3) (by decide) (.cons (v:=0) (by decide) (.cons (v:=8) (by decide) (.nil))))⟩
  · exact ⟨.cons (v:=6) (by decide) (.cons (v:=7) (by decide) (.cons (v:=3) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=1) (by decide) (.cons (v:=5) (by decide) (.cons (v:=6) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=0) (by decide) (.cons (v:=4) (by decide) (.cons (v:=7) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=7) (by decide) (.cons (v:=6) (by decide) (.cons (v:=5) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=0) (by decide) (.cons (v:=3) (by decide) (.cons (v:=7) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=1) (by decide) (.cons (v:=2) (by decide) (.cons (v:=6) (by decide) (.nil)))⟩
  · exact ⟨.cons (v:=2) (by decide) (.cons (v:=3) (by decide) (.cons (v:=7) (by decide) (.nil)))⟩

theorem none {a b : V} (ab : G.Adj a b) : ¬G.IsBridge s(a,b) := by
  have P := witness (findEdge a b)
  rcases covers a b ab with e|e
  · rw [e] at P
    exact fun h=>h P
  · rw [e] at P
    change (G.deleteEdges {s(b,a)}).Reachable b a at P
    rw [Sym2.eq_swap] at P
    exact fun h=>h P.symm
#print axioms none
end Bypassp19

end CubicExtremalCut
