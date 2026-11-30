import CardinalityClosedMaskTransport
namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def commonSunflowerGates : Finset (Fin 7) := decodeSubset 7 63
def commonSunflowerGenerators : Finset (Finset (Fin 7)) :=
  ({67,76,112}:Finset ℕ).image (decodeSubset 7)
def commonSunflowerMasks : Finset ℕ := {0,67,76,79,112,115,124,127}
def commonSunflowerBoard : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,16,17,18,19,20,21,22,23,
  24,25,26,27,28,29,30,31,32,33,34,35,
  36,37,38,39,40,41,42,43,44,45,46,47,
  48,49,50,51,52,53,54,55,56,57,58,59,
  60,61,62,63,67,71,75,76,77,78,79,83,
  87,91,92,93,94,95,99,103,107,108,109,110,
  111,112,113,114,115,116,117,118,119,120,121,122,
  123,124,125,126,127}
def commonSunflowerOrdinaryScore (a : ℕ) : ℤ := 2*((decodeSubset 7 a).card:ℤ)-7
def commonSunflowerWeightedScore (a : ℕ) : ℤ :=
  commonSunflowerOrdinaryScore a*((decodeSubset 7 a).card:ℤ)-(7-(decodeSubset 7 a).card)

theorem commonSunflower_gates : (range 64).image (decodeSubset 7)=commonSunflowerGates.powerset := by decide
theorem commonSunflower_generated :
    generatedFamily commonSunflowerGenerators=commonSunflowerMasks.image (decodeSubset 7) := by decide
theorem commonSunflower_cover : maskUnionProduct (range 64) commonSunflowerMasks⊆commonSunflowerBoard := by decide
theorem commonSunflower_bounded : ∀ a∈commonSunflowerBoard,a<2^7 := by decide
theorem commonSunflower_masks_bounded : ∀ a∈commonSunflowerMasks,a<2^7 := by decide
theorem commonSunflower_closed : ∀ a∈commonSunflowerMasks,∀ b∈commonSunflowerMasks,a|||b∈commonSunflowerMasks := by decide

def commonSunflowerWeightedEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,79,7⟩,⟨1,77,1⟩,⟨1,79,2⟩,⟨1,113,1⟩,
  ⟨1,125,7⟩,⟨2,78,1⟩,⟨2,114,1⟩,⟨2,115,5⟩,
  ⟨2,126,4⟩,⟨3,115,1⟩,⟨3,127,10⟩,⟨4,71,1⟩,
  ⟨4,116,1⟩,⟨4,119,9⟩,⟨5,117,11⟩,⟨6,118,11⟩,
  ⟨7,119,7⟩,⟨8,75,1⟩,⟨8,120,1⟩,⟨8,123,9⟩,
  ⟨9,121,11⟩,⟨10,122,11⟩,⟨11,123,7⟩,⟨12,124,11⟩,
  ⟨13,125,7⟩,⟨14,126,7⟩,⟨16,83,1⟩,⟨16,92,1⟩,
  ⟨16,95,9⟩,⟨17,93,11⟩,⟨18,94,11⟩,⟨19,95,7⟩,
  ⟨20,87,11⟩,⟨21,87,2⟩,⟨21,93,2⟩,⟨21,95,3⟩,
  ⟨22,94,2⟩,⟨22,95,5⟩,⟨24,91,11⟩,⟨25,91,2⟩,
  ⟨25,95,5⟩,⟨26,122,2⟩,⟨26,123,5⟩,⟨28,124,2⟩,
  ⟨28,127,5⟩,⟨32,99,1⟩,⟨32,108,1⟩,⟨32,111,9⟩,
  ⟨33,109,11⟩,⟨34,110,11⟩,⟨35,111,7⟩,⟨36,103,11⟩,
  ⟨37,103,2⟩,⟨37,109,2⟩,⟨37,111,3⟩,⟨38,110,2⟩,
  ⟨38,111,5⟩,⟨40,107,11⟩,⟨41,107,2⟩,⟨41,111,5⟩,
  ⟨42,123,7⟩,⟨44,127,7⟩,⟨48,127,11⟩,⟨49,125,7⟩,
  ⟨50,126,7⟩,⟨52,119,7⟩,⟨56,123,1⟩,⟨56,127,6⟩,
  ⟨67,127,7⟩,⟨76,79,4⟩,⟨76,127,3⟩,⟨112,115,7⟩}
theorem commonSunflowerWeighted_row :
    ∀ a∈commonSunflowerBoard,signedImageDeficit (commonSunflowerWeightedScore a)≤outgoingCredit commonSunflowerWeightedEdges a := by decide
theorem commonSunflowerWeighted_col :
    ∀ a∈commonSunflowerBoard,incomingCredit commonSunflowerWeightedEdges a≤max 0 (commonSunflowerWeightedScore a) := by decide
theorem commonSunflowerWeighted_edge :
    ∀ e∈commonSunflowerWeightedEdges,∃ b∈commonSunflowerMasks,e.source|||b=e.target := by decide

end UnionClosedBoundary
