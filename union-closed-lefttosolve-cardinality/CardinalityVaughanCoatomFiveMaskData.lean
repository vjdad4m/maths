import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanCoatomFiveWeights (i : Fin 5) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else 1
def vaughanCoatomFiveMoves : Finset ℕ := {0,15,23,27,29,
  30,31}
def vaughanCoatomFiveSeeds : Finset (Finset (Fin 5)) :=
  ({30,29,27,23,15}:Finset ℕ).image (decodeSubset 5)
theorem vaughanCoatomFive_moves_generated :
    generatedFamily vaughanCoatomFiveSeeds=vaughanCoatomFiveMoves.image (decodeSubset 5) := by decide
theorem vaughanCoatomFive_moves_bound : ∀ t∈vaughanCoatomFiveMoves,t<2^5 := by decide
theorem vaughanCoatomFive_top_mask : ∀ a∈range 32,a|||(31:ℕ)=31 := by decide
theorem vaughanCoatomFive_full_move : (31:ℕ)∈vaughanCoatomFiveMoves := by decide
end UnionClosedBoundary
