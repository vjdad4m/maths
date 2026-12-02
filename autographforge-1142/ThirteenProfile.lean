import ThirteenModels

/-! The three normalized profiles among the eleven explicit planar witnesses. -/
namespace CubicAttachment.ThirteenPort
open Finset SimpleGraph
set_option maxHeartbeats 0

def portNeighborOverlap (m : Model) : ℕ :=
  (((model m).neighborFinset 0 ∩ (model m).neighborFinset 1).erase 12).card

theorem port_neighbors (m : Model) : (model m).neighborFinset 12 = {0,1} := by
  fin_cases m <;> decide

theorem port_neighbor_overlap (m : Model) :
    portNeighborOverlap m = if m.val<6 then 0 else if m.val<10 then 1 else 2 := by
  fin_cases m <;> decide

theorem planar_witness_profile_counts :
    ((univ : Finset Model).filter (fun m => portNeighborOverlap m=0)).card=6 ∧
    ((univ : Finset Model).filter (fun m => portNeighborOverlap m=1)).card=4 ∧
    ((univ : Finset Model).filter (fun m => portNeighborOverlap m=2)).card=1 := by
  decide +kernel

#print axioms planar_witness_profile_counts
end CubicAttachment.ThirteenPort
