import BurningPrismGraph
import CubicResidue
import ClawFreeTreePath

namespace BurningPrism
open Finset SimpleGraph
set_option maxHeartbeats 150000
set_option maxRecDepth 1500

def degreeMultiset (H : SimpleGraph V) [DecidableRel H.Adj] :=
  (univ : Finset V).val.map (fun v => H.degree v)

theorem residue_replay : CubicResidue.Replay (degreeMultiset graph) 112 :=
  CubicResidue.degrees_of_cubic graph cubic 112 (by simp [V,Core,ZMod.card])

theorem residue_exact {r : ℕ} (h : CubicResidue.Replay (degreeMultiset graph) r) :
    r = 112 := CubicResidue.replay_unique h residue_replay

private def u : V := (0,false)
private def x : V := (1,false)
private def y : V := (223,false)
private def z : V := (0,true)

theorem not_clawFree : ¬ ClawFreeTree.ClawFree graph := by
  intro h
  have edges₁ : graph.Adj u x := by decide
  have edges₂ : graph.Adj u y := by decide
  have edges₃ : graph.Adj u z := by decide
  have independent : ¬ (graph.Adj x y ∨ graph.Adj x z ∨ graph.Adj y z) := by decide
  exact independent (h u x y z edges₁ edges₂ edges₃ (by decide) (by decide) (by decide))

#print axioms residue_exact
#print axioms not_clawFree
end BurningPrism
