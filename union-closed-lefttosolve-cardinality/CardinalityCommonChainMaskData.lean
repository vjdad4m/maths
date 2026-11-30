import CardinalityClosedMaskTransport
namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def commonChainGates : Finset (Fin 5) := decodeSubset 5 15
def commonChainGenerators : Finset (Finset (Fin 5)) :=
  ({26,19,28}:Finset ℕ).image (decodeSubset 5)
def commonChainMasks : Finset ℕ := {0,19,26,27,28,30,31}
def commonChainBoard : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,19,23,26,27,28,29,30,31}
def commonChainOrdinaryScore (a : ℕ) : ℤ := 2*((decodeSubset 5 a).card:ℤ)-5
def commonChainWeightedScore (a : ℕ) : ℤ :=
  commonChainOrdinaryScore a*((decodeSubset 5 a).card:ℤ)-(5-(decodeSubset 5 a).card)

theorem commonChain_gates : (range 16).image (decodeSubset 5)=commonChainGates.powerset := by decide
theorem commonChain_generated :
    generatedFamily commonChainGenerators=commonChainMasks.image (decodeSubset 5) := by decide
theorem commonChain_cover : maskUnionProduct (range 16) commonChainMasks⊆commonChainBoard := by decide
theorem commonChain_bounded : ∀ a∈commonChainBoard,a<2^5 := by decide
theorem commonChain_masks_bounded : ∀ a∈commonChainMasks,a<2^5 := by decide
theorem commonChain_closed : ∀ a∈commonChainMasks,∀ b∈commonChainMasks,a|||b∈commonChainMasks := by decide

def commonChainWeightedEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,19,1⟩,⟨0,26,1⟩,⟨0,27,3⟩,⟨1,27,7⟩,
  ⟨2,27,1⟩,⟨2,30,6⟩,⟨3,31,5⟩,⟨4,23,7⟩,
  ⟨5,23,4⟩,⟨5,29,1⟩,⟨6,30,5⟩,⟨8,28,1⟩,
  ⟨8,31,6⟩,⟨9,29,5⟩,⟨10,31,5⟩,⟨12,31,5⟩}
theorem commonChainWeighted_row :
    ∀ a∈commonChainBoard,signedImageDeficit (commonChainWeightedScore a)≤outgoingCredit commonChainWeightedEdges a := by decide
theorem commonChainWeighted_col :
    ∀ a∈commonChainBoard,incomingCredit commonChainWeightedEdges a≤max 0 (commonChainWeightedScore a) := by decide
theorem commonChainWeighted_edge :
    ∀ e∈commonChainWeightedEdges,∃ b∈commonChainMasks,e.source|||b=e.target := by decide

end UnionClosedBoundary
