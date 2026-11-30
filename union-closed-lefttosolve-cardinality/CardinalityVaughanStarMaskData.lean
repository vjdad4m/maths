import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanStarWeights (i : Fin 5) : ℕ := if i.val=0 then 2 else if i.val=1 then 2 else if i.val=2 then 2 else if i.val=3 then 3 else 3
def vaughanStarMoves : Finset ℕ := {0,25,26,27,28,
  29,30,31}
def vaughanStarSeeds : Finset (Finset (Fin 5)) :=
  ({25,26,28}:Finset ℕ).image (decodeSubset 5)
theorem vaughanStar_moves_generated :
    generatedFamily vaughanStarSeeds=vaughanStarMoves.image (decodeSubset 5) := by decide
theorem vaughanStar_moves_bound : ∀ t∈vaughanStarMoves,t<2^5 := by decide
theorem vaughanStar_top_mask : ∀ a∈range 32,a|||(31:ℕ)=31 := by decide
theorem vaughanStar_full_move : (31:ℕ)∈vaughanStarMoves := by decide
end UnionClosedBoundary
