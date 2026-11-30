import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanTriangleWeights (i : Fin 4) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else 1
def vaughanTriangleMoves : Finset ℕ := {0,11,13,14,15}
def vaughanTriangleSeeds : Finset (Finset (Fin 4)) :=
  ({11,13,14}:Finset ℕ).image (decodeSubset 4)
theorem vaughanTriangle_moves_generated :
    generatedFamily vaughanTriangleSeeds=vaughanTriangleMoves.image (decodeSubset 4) := by decide
theorem vaughanTriangle_moves_bound : ∀ t∈vaughanTriangleMoves,t<2^4 := by decide
theorem vaughanTriangle_top_mask : ∀ a∈range 16,a|||(15:ℕ)=15 := by decide
theorem vaughanTriangle_full_move : (15:ℕ)∈vaughanTriangleMoves := by decide
end UnionClosedBoundary
