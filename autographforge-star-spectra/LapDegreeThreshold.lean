import LapLargestRoot
import ClawFreeTreePath

open Finset Matrix Polynomial SimpleGraph
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- AutoGraphForge physical row 5029. In fact maximum degree is at most two. -/
theorem row5029 (h : ∀ a : ℝ,(G.lapMatrix ℝ).charpoly.IsRoot a → a<4) :
    G.maxDegree≤3 ∧ ClawFreeTree.ClawFree G := by
  have q := degree_le_two_of_lap_lt_four G h
  refine ⟨G.maxDegree_le_of_forall_degree_le _ (fun v=>(q v).trans (by decide)),?_⟩
  intro x a b c xa xb xc ab ac bc
  have v : 2<(G.neighborFinset x).card :=
    two_lt_card.mpr ⟨a,(G.mem_neighborFinset x a).mpr xa,b,(G.mem_neighborFinset x b).mpr xb,
      c,(G.mem_neighborFinset x c).mpr xc,ab,ac,bc⟩
  exact False.elim ((not_lt_of_ge (q x)) v)

#print axioms row5029
end LapComplement
