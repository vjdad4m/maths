import CardinalityClosedMaskTransport
namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def commonForkGates : Finset (Fin 6) := decodeSubset 6 31
def commonForkGenerators : Finset (Finset (Fin 6)) :=
  ({37,38,56}:Finset ℕ).image (decodeSubset 6)
def commonForkMasks : Finset ℕ := {0,37,38,39,56,61,62,63}
def commonForkBoard : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,16,17,18,19,20,21,22,23,
  24,25,26,27,28,29,30,31,37,38,39,45,
  46,47,53,54,55,56,57,58,59,60,61,62,
  63}
def commonForkOrdinaryScore (a : ℕ) : ℤ := 2*((decodeSubset 6 a).card:ℤ)-6
def commonForkWeightedScore (a : ℕ) : ℤ :=
  commonForkOrdinaryScore a*((decodeSubset 6 a).card:ℤ)-(6-(decodeSubset 6 a).card)

theorem commonFork_gates : (range 32).image (decodeSubset 6)=commonForkGates.powerset := by decide
theorem commonFork_generated :
    generatedFamily commonForkGenerators=commonForkMasks.image (decodeSubset 6) := by decide
theorem commonFork_cover : maskUnionProduct (range 32) commonForkMasks⊆commonForkBoard := by decide
theorem commonFork_bounded : ∀ a∈commonForkBoard,a<2^6 := by decide
theorem commonFork_masks_bounded : ∀ a∈commonForkMasks,a<2^6 := by decide
theorem commonFork_closed : ∀ a∈commonForkMasks,∀ b∈commonForkMasks,a|||b∈commonForkMasks := by decide

def commonForkWeightedEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,39,6⟩,⟨1,57,6⟩,⟨1,61,3⟩,⟨2,58,6⟩,
  ⟨2,62,3⟩,⟨3,59,8⟩,⟨4,60,6⟩,⟨4,61,3⟩,
  ⟨5,61,8⟩,⟨6,62,8⟩,⟨7,63,3⟩,⟨8,45,6⟩,
  ⟨8,46,3⟩,⟨9,47,8⟩,⟨10,46,3⟩,⟨10,47,5⟩,
  ⟨11,47,1⟩,⟨11,59,2⟩,⟨12,47,5⟩,⟨12,61,3⟩,
  ⟨13,63,3⟩,⟨14,62,3⟩,⟨16,53,6⟩,⟨16,54,3⟩,
  ⟨17,55,8⟩,⟨18,54,3⟩,⟨18,55,5⟩,⟨19,55,3⟩,
  ⟨20,55,3⟩,⟨20,62,5⟩,⟨21,63,3⟩,⟨22,63,3⟩,
  ⟨24,63,8⟩,⟨25,63,3⟩,⟨26,63,3⟩,⟨28,63,3⟩,
  ⟨37,63,3⟩,⟨38,63,3⟩,⟨56,61,2⟩,⟨56,63,1⟩}
theorem commonForkWeighted_row :
    ∀ a∈commonForkBoard,signedImageDeficit (commonForkWeightedScore a)≤outgoingCredit commonForkWeightedEdges a := by decide
theorem commonForkWeighted_col :
    ∀ a∈commonForkBoard,incomingCredit commonForkWeightedEdges a≤max 0 (commonForkWeightedScore a) := by decide
theorem commonForkWeighted_edge :
    ∀ e∈commonForkWeightedEdges,∃ b∈commonForkMasks,e.source|||b=e.target := by decide

end UnionClosedBoundary
