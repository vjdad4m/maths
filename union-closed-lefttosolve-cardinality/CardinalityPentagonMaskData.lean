import CardinalityMaskTransport

namespace UnionClosedBoundary
open Finset

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pentagonModuleGates : Finset (Fin 10) := decodeSubset 10 31
def pentagonModuleGenerators : Finset (Finset (Fin 10)) :=
  ({545,98,196,392,784}:Finset ℕ).image (decodeSubset 10)

def pentagonModuleMasks : Finset ℕ :=
  {0,98,196,230,392,460,490,494,545,611,741,743,
  784,817,882,883,920,937,953,980,988,1003,1005,1007,
  1013,1014,1015,1018,1019,1021,1022,1023}

def pentagonMaskBoard : Finset ℕ :=
  {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,16,17,18,19,20,21,22,23,
  24,25,26,27,28,29,30,31,98,99,102,103,
  106,107,110,111,114,115,118,119,122,123,126,127,
  196,197,198,199,204,205,206,207,212,213,214,215,
  220,221,222,223,230,231,238,239,246,247,254,255,
  392,393,394,395,396,397,398,399,408,409,410,411,
  412,413,414,415,460,461,462,463,476,477,478,479,
  490,491,494,495,506,507,510,511,545,547,549,551,
  553,555,557,559,561,563,565,567,569,571,573,575,
  611,615,619,623,627,631,635,639,741,743,749,751,
  757,759,765,767,784,785,786,787,788,789,790,791,
  792,793,794,795,796,797,798,799,817,819,821,823,
  825,827,829,831,882,883,886,887,890,891,894,895,
  920,921,922,923,924,925,926,927,937,939,941,943,
  953,955,957,959,980,981,982,983,988,989,990,991,
  1003,1005,1007,1013,1014,1015,1018,1019,1021,1022,1023}

def pentagonOrdinaryMaskScore (a : ℕ) : ℤ :=
  2*(((decodeSubset 10 a).card):ℤ)-10

def pentagonWeightedMaskScore (a : ℕ) : ℤ :=
  pentagonOrdinaryMaskScore a*(((decodeSubset 10 a).card):ℤ)-(10-((decodeSubset 10 a).card:ℤ))

theorem pentagonMask_gateInputs :
    (range 32).image (decodeSubset 10)=pentagonModuleGates.powerset := by decide

theorem pentagonMask_generated :
    generatedFamily pentagonModuleGenerators=pentagonModuleMasks.image (decodeSubset 10) := by decide

theorem pentagonMask_boardCover :
    maskUnionProduct (range 32) pentagonModuleMasks⊆pentagonMaskBoard := by decide

theorem pentagonMask_boardBound : ∀ b∈pentagonMaskBoard,b<2^10 := by decide

theorem pentagonMask_closed :
    ∀ a∈pentagonModuleMasks,∀ b∈pentagonModuleMasks,a|||b∈pentagonModuleMasks := by decide

#print axioms pentagonMask_generated
#print axioms pentagonMask_boardCover
end UnionClosedBoundary
