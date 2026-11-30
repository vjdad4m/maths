import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanForkWeights (i : Fin 6) : ℕ := if i.val=0 then 40 else if i.val=1 then 40 else if i.val=2 then 55 else if i.val=3 then 24 else if i.val=4 then 24 else 65
def vaughanForkMoves : Finset ℕ := {0,37,38,39,56,
  61,62,63}
def vaughanForkSeeds : Finset (Finset (Fin 6)) :=
  ({37,38,56}:Finset ℕ).image (decodeSubset 6)
theorem vaughanFork_moves_generated :
    generatedFamily vaughanForkSeeds=vaughanForkMoves.image (decodeSubset 6) := by decide
theorem vaughanFork_moves_bound : ∀ t∈vaughanForkMoves,t<2^6 := by decide
theorem vaughanFork_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanFork_full_move : (63:ℕ)∈vaughanForkMoves := by decide
end UnionClosedBoundary
