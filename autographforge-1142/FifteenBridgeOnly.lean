import FifteenBridgeWitness
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.FinCases

/-! The canonical 15-vertex piece has exactly one internal bridge. -/
namespace CubicAttachment.FifteenBridge
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0

private def pairs : Fin 22→V×V := ![(0, 4),(0, 5),(1, 3),(1, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 14),(6, 9),(6, 10),(6, 14),(7, 8),(7, 11),(7, 14),(8, 9),(8, 12),(9, 13),(10, 11),(10, 13),(11, 12),(12, 13)]
private def findPair (a b : V) : Fin 22 :=
  ((List.finRange 22).find? fun i=>pairs i==(a,b) || pairs i==(b,a)).getD 0
private theorem finds : ∀ a b : V,G.Adj a b→
    pairs (findPair a b)=(a,b)∨pairs (findPair a b)=(b,a) := by decide

private def bypass0 : (G.deleteEdges {s((0:V),(4:V))}).Walk 0 4 :=
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass1 : (G.deleteEdges {s((0:V),(5:V))}).Walk 0 5 :=
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass2 : (G.deleteEdges {s((1:V),(3:V))}).Walk 1 3 :=
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass3 : (G.deleteEdges {s((1:V),(4:V))}).Walk 1 4 :=
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass4 : (G.deleteEdges {s((1:V),(5:V))}).Walk 1 5 :=
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass5 : (G.deleteEdges {s((2:V),(3:V))}).Walk 2 3 :=
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass6 : (G.deleteEdges {s((2:V),(4:V))}).Walk 2 4 :=
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass7 : (G.deleteEdges {s((2:V),(5:V))}).Walk 2 5 :=
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass9 : (G.deleteEdges {s((6:V),(9:V))}).Walk 6 9 :=
  .cons (v:=10) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass10 : (G.deleteEdges {s((6:V),(10:V))}).Walk 6 10 :=
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=10) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass11 : (G.deleteEdges {s((6:V),(14:V))}).Walk 6 14 :=
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=14) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass12 : (G.deleteEdges {s((7:V),(8:V))}).Walk 7 8 :=
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass13 : (G.deleteEdges {s((7:V),(11:V))}).Walk 7 11 :=
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass14 : (G.deleteEdges {s((7:V),(14:V))}).Walk 7 14 :=
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=14) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass15 : (G.deleteEdges {s((8:V),(9:V))}).Walk 8 9 :=
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass16 : (G.deleteEdges {s((8:V),(12:V))}).Walk 8 12 :=
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass17 : (G.deleteEdges {s((9:V),(13:V))}).Walk 9 13 :=
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=10) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass18 : (G.deleteEdges {s((10:V),(11:V))}).Walk 10 11 :=
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass19 : (G.deleteEdges {s((10:V),(13:V))}).Walk 10 13 :=
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass20 : (G.deleteEdges {s((11:V),(12:V))}).Walk 11 12 :=
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass21 : (G.deleteEdges {s((12:V),(13:V))}).Walk 12 13 :=
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private theorem pair_bridge (i : Fin 22)
    (ne : s((pairs i).1,(pairs i).2)≠s((3:V),(14:V))) :
    ¬G.IsBridge s((pairs i).1,(pairs i).2) := by
  fin_cases i
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass0⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass1⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass2⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass3⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass4⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass5⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass6⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass7⟩
  · exact False.elim (ne rfl)
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass9⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass10⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass11⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass12⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass13⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass14⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass15⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass16⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass17⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass18⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass19⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass20⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass21⟩

theorem unique_internal_bridge (a b : V) (ab : G.Adj a b) :
    G.IsBridge s(a,b) ↔ s(a,b)=s((3:V),(14:V)) := by
  constructor
  · intro h
    by_contra ne
    rcases finds a b ab with e|e
    · exact pair_bridge (findPair a b) (by rwa [e]) (by rwa [e])
    · exact pair_bridge (findPair a b) (by rwa [e,Sym2.eq_swap]) (by rwa [e,Sym2.eq_swap])
  · intro e
    rw [e]
    exact internal_bridge

theorem not_hamiltonian : ¬G.IsHamiltonian := internal_bridge.not_isHamiltonian

#print axioms unique_internal_bridge
#print axioms not_hamiltonian
end CubicAttachment.FifteenBridge
