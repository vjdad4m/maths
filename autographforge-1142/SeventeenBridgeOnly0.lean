import SeventeenBridgeWitness0
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic.FinCases

/-! The canonical 17-vertex piece has exactly one internal bridge. -/
namespace CubicAttachment.SeventeenBridge.W0
open Finset SimpleGraph
open scoped Sym2
set_option maxHeartbeats 0

private def pairs : Fin 25→V×V := ![(0, 3),(0, 4),(0, 8),(1, 2),(1, 5),(1, 8),(2, 3),(2, 6),(3, 7),(4, 5),(4, 7),(5, 6),(6, 7),(8, 14),(9, 10),(9, 11),(9, 12),(10, 13),(10, 14),(11, 14),(11, 16),(12, 15),(12, 16),(13, 15),(13, 16)]
private def findPair (a b : V) : Fin 25 :=
  ((List.finRange 25).find? fun i=>pairs i==(a,b) || pairs i==(b,a)).getD 0
private theorem finds : ∀ a b : V,G.Adj a b→
    pairs (findPair a b)=(a,b)∨pairs (findPair a b)=(b,a) := by decide

private def bypass0 : (G.deleteEdges {s((0:V),(3:V))}).Walk 0 3 :=
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass1 : (G.deleteEdges {s((0:V),(4:V))}).Walk 0 4 :=
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass2 : (G.deleteEdges {s((0:V),(8:V))}).Walk 0 8 :=
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass3 : (G.deleteEdges {s((1:V),(2:V))}).Walk 1 2 :=
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass4 : (G.deleteEdges {s((1:V),(5:V))}).Walk 1 5 :=
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass5 : (G.deleteEdges {s((1:V),(8:V))}).Walk 1 8 :=
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=0) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=8) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass6 : (G.deleteEdges {s((2:V),(3:V))}).Walk 2 3 :=
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass7 : (G.deleteEdges {s((2:V),(6:V))}).Walk 2 6 :=
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass8 : (G.deleteEdges {s((3:V),(7:V))}).Walk 3 7 :=
  .cons (v:=0) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=4) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass9 : (G.deleteEdges {s((4:V),(5:V))}).Walk 4 5 :=
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=5) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass10 : (G.deleteEdges {s((4:V),(7:V))}).Walk 4 7 :=
  .cons (v:=0) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass11 : (G.deleteEdges {s((5:V),(6:V))}).Walk 5 6 :=
  .cons (v:=1) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=6) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass12 : (G.deleteEdges {s((6:V),(7:V))}).Walk 6 7 :=
  .cons (v:=2) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=3) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=7) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass14 : (G.deleteEdges {s((9:V),(10:V))}).Walk 9 10 :=
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=14) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=10) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass15 : (G.deleteEdges {s((9:V),(11:V))}).Walk 9 11 :=
  .cons (v:=10) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=14) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass16 : (G.deleteEdges {s((9:V),(12:V))}).Walk 9 12 :=
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=16) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass17 : (G.deleteEdges {s((10:V),(13:V))}).Walk 10 13 :=
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=15) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass18 : (G.deleteEdges {s((10:V),(14:V))}).Walk 10 14 :=
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=14) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass19 : (G.deleteEdges {s((11:V),(14:V))}).Walk 11 14 :=
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=10) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=14) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass20 : (G.deleteEdges {s((11:V),(16:V))}).Walk 11 16 :=
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=16) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass21 : (G.deleteEdges {s((12:V),(15:V))}).Walk 12 15 :=
  .cons (v:=16) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=13) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=15) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass22 : (G.deleteEdges {s((12:V),(16:V))}).Walk 12 16 :=
  .cons (v:=9) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=11) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=16) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass23 : (G.deleteEdges {s((13:V),(15:V))}).Walk 13 15 :=
  .cons (v:=16) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=15) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private def bypass24 : (G.deleteEdges {s((13:V),(16:V))}).Walk 13 16 :=
  .cons (v:=15) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=12) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .cons (v:=16) (SimpleGraph.deleteEdges_adj.mpr ⟨by decide,by decide⟩) <|
  .nil

private theorem pair_bridge (i : Fin 25)
    (ne : s((pairs i).1,(pairs i).2)≠s((8:V),(14:V))) :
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
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass8⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass9⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass10⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass11⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass12⟩
  · exact False.elim (ne rfl)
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
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass22⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass23⟩
  · intro br
    exact SimpleGraph.isBridge_iff.mp br ⟨bypass24⟩

theorem unique_internal_bridge (a b : V) (ab : G.Adj a b) :
    G.IsBridge s(a,b) ↔ s(a,b)=s((8:V),(14:V)) := by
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
end CubicAttachment.SeventeenBridge.W0
