import LapConnectedGap

open Finset Matrix Polynomial SimpleGraph
open scoped BigOperators
namespace LapComplement
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (C : G.ConnectedComponent) [Fintype C.supp] [DecidableRel C.toSimpleGraph.Adj]

theorem component_neighbors (i : C.supp) :
    (C.toSimpleGraph.neighborFinset i).map (Function.Embedding.subtype (·∈C.supp)) =
      G.neighborFinset (i:V) := by
  ext j
  constructor
  · intro jh
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp jh
    exact G.mem_neighborFinset _ _ |>.mpr ((C.toSimpleGraph.mem_neighborFinset _ _).mp hk)
  · intro jh
    have ij := (G.mem_neighborFinset _ _).mp jh
    have jC : j∈C.supp := C.mem_supp_of_adj_mem_supp i.property ij
    exact mem_map.mpr ⟨⟨j,jC⟩,(C.toSimpleGraph.mem_neighborFinset _ _).mpr ij,rfl⟩

theorem component_lap_action (f : V→ℝ) (i : C.supp) :
    (C.toSimpleGraph.lapMatrix ℝ).mulVec (fun j : C.supp=>f j) i =
      (G.lapMatrix ℝ).mulVec f i := by
  have t := component_neighbors G C i
  have dc : C.toSimpleGraph.degree i = G.degree (i:V) := by
    simpa only [Finset.card_map, card_neighborFinset_eq_degree] using congrArg Finset.card t
  rw [lapMatrix_mulVec_apply,lapMatrix_mulVec_apply,dc]
  have sums := congrArg (fun S : Finset V=>∑ j∈S,f j) t
  rw [Finset.sum_map] at sums
  rw [show (∑ j∈C.toSimpleGraph.neighborFinset i,f (j:V)) = ∑ j∈G.neighborFinset (i:V),f j from sums]

#print axioms component_lap_action
end LapComplement
