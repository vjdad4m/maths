import CardinalityStableMaskLift

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def vaughanChainWeights (i : Fin 5) : ℕ := if i.val=0 then 2 else if i.val=1 then 5 else if i.val=2 then 2 else if i.val=3 then 5 else 6
def vaughanChainMoves : Finset ℕ := {0,19,26,27,28,
  30,31}
def vaughanChainSeeds : Finset (Finset (Fin 5)) :=
  ({26,19,28}:Finset ℕ).image (decodeSubset 5)
theorem vaughanChain_moves_generated :
    generatedFamily vaughanChainSeeds=vaughanChainMoves.image (decodeSubset 5) := by decide
theorem vaughanChain_moves_bound : ∀ t∈vaughanChainMoves,t<2^5 := by decide
theorem vaughanChain_top_mask : ∀ a∈range 32,a|||(31:ℕ)=31 := by decide
theorem vaughanChain_full_move : (31:ℕ)∈vaughanChainMoves := by decide
end UnionClosedBoundary
