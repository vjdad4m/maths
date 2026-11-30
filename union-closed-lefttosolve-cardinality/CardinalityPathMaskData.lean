import CardinalityMaskTransport

namespace UnionClosedBoundary
open Finset

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pathModuleGates : Finset (Fin 7) := decodeSubset 7 31
def pathModuleGenerators : Finset (Finset (Fin 7)) :=
  ({35,100,88}:Finset ℕ).image (decodeSubset 7)

def pathModuleMasks : Finset ℕ :=
  {0,35,88,100,103,123,124,127}

def pathMaskBoard : Finset ℕ :=
  {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,16,17,18,19,20,21,22,23,
  24,25,26,27,28,29,30,31,35,39,43,47,
  51,55,59,63,88,89,90,91,92,93,94,95,
  100,101,102,103,108,109,110,111,116,117,118,119,
  123,124,125,126,127}

def pathOrdinaryMaskScore (a : ℕ) : ℤ :=
  2*(((decodeSubset 7 a).card):ℤ)-7

def pathWeightedMaskScore (a : ℕ) : ℤ :=
  pathOrdinaryMaskScore a*(((decodeSubset 7 a).card):ℤ)-(7-((decodeSubset 7 a).card:ℤ))

theorem pathMask_gateInputs :
    (range 32).image (decodeSubset 7)=pathModuleGates.powerset := by decide

theorem pathMask_generated :
    generatedFamily pathModuleGenerators=pathModuleMasks.image (decodeSubset 7) := by decide

theorem pathMask_boardCover :
    maskUnionProduct (range 32) pathModuleMasks⊆pathMaskBoard := by decide

theorem pathMask_boardBound : ∀ b∈pathMaskBoard,b<2^7 := by decide

theorem pathMask_closed :
    ∀ a∈pathModuleMasks,∀ b∈pathModuleMasks,a|||b∈pathModuleMasks := by decide

#print axioms pathMask_generated
#print axioms pathMask_boardCover
end UnionClosedBoundary
