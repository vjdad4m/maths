import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanLinearTriangleWeights (i : Fin 6) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 2 else if i.val=4 then 2 else 2
def vaughanLinearTriangleMoves : Finset ℕ := {0,26,41,52,59,
  61,62,63}
def vaughanLinearTriangleSeeds : Finset (Finset (Fin 6)) :=
  ({41,26,52}:Finset ℕ).image (decodeSubset 6)
theorem vaughanLinearTriangle_moves_generated :
    generatedFamily vaughanLinearTriangleSeeds=vaughanLinearTriangleMoves.image (decodeSubset 6) := by decide
theorem vaughanLinearTriangle_moves_bound : ∀ t∈vaughanLinearTriangleMoves,t<2^6 := by decide
theorem vaughanLinearTriangle_top_mask : ∀ a∈range 64,a|||(63:ℕ)=63 := by decide
theorem vaughanLinearTriangle_full_move : (63:ℕ)∈vaughanLinearTriangleMoves := by decide
end UnionClosedBoundary
