import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanSunflowerWeights (i : Fin 7) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else if i.val=5 then 1 else 2
def vaughanSunflowerMoves : Finset ℕ := {0,67,76,79,112,
  115,124,127}
def vaughanSunflowerSeeds : Finset (Finset (Fin 7)) :=
  ({67,76,112}:Finset ℕ).image (decodeSubset 7)
theorem vaughanSunflower_moves_generated :
    generatedFamily vaughanSunflowerSeeds=vaughanSunflowerMoves.image (decodeSubset 7) := by decide
theorem vaughanSunflower_moves_bound : ∀ t∈vaughanSunflowerMoves,t<2^7 := by decide
theorem vaughanSunflower_top_mask : ∀ a∈range 128,a|||(127:ℕ)=127 := by decide
theorem vaughanSunflower_full_move : (127:ℕ)∈vaughanSunflowerMoves := by decide
end UnionClosedBoundary
