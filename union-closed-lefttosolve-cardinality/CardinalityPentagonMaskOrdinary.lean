import CardinalityPentagonMaskData

namespace UnionClosedBoundary
open Finset

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pentagonOrdinaryEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,490,2⟩,⟨0,494,4⟩,⟨0,741,2⟩,⟨0,743,2⟩,
  ⟨1,231,2⟩,⟨1,461,2⟩,⟨1,491,4⟩,⟨2,462,2⟩,
  ⟨2,743,2⟩,⟨2,819,2⟩,⟨2,882,2⟩,⟨3,463,4⟩,
  ⟨3,495,2⟩,⟨4,615,2⟩,⟨4,821,2⟩,⟨4,886,4⟩,
  ⟨5,495,4⟩,⟨5,887,2⟩,⟨6,823,4⟩,⟨6,887,2⟩,
  ⟨7,399,2⟩,⟨7,791,2⟩,⟨8,238,2⟩,⟨8,619,2⟩,
  ⟨8,749,4⟩,⟨9,239,4⟩,⟨9,751,2⟩,⟨10,751,4⟩,
  ⟨10,827,2⟩,⟨11,207,2⟩,⟨11,795,2⟩,⟨12,623,4⟩,
  ⟨12,829,2⟩,⟨13,111,2⟩,⟨13,797,2⟩,⟨14,559,2⟩,
  ⟨14,798,2⟩,⟨15,799,2⟩,⟨16,246,2⟩,⟨16,476,2⟩,
  ⟨16,506,4⟩,⟨17,247,4⟩,⟨17,477,2⟩,⟨18,478,4⟩,
  ⟨18,510,2⟩,⟨19,215,2⟩,⟨19,411,2⟩,⟨20,510,4⟩,
  ⟨20,631,2⟩,⟨21,119,2⟩,⟨21,413,2⟩,⟨22,414,2⟩,
  ⟨22,567,2⟩,⟨23,415,2⟩,⟨24,254,4⟩,⟨24,635,2⟩,
  ⟨25,123,2⟩,⟨25,221,2⟩,⟨26,222,2⟩,⟨26,571,2⟩,
  ⟨27,223,2⟩,⟨28,126,2⟩,⟨28,573,2⟩,⟨29,127,2⟩,
  ⟨30,575,2⟩,⟨98,883,4⟩,⟨99,1003,2⟩,⟨102,887,2⟩,
  ⟨106,890,2⟩,⟨114,627,2⟩,⟨196,980,2⟩,⟨196,988,2⟩,
  ⟨197,981,2⟩,⟨198,982,2⟩,⟨204,988,2⟩,⟨212,757,2⟩,
  ⟨392,937,2⟩,⟨392,953,2⟩,⟨393,921,2⟩,⟨394,922,2⟩,
  ⟨396,924,2⟩,⟨408,953,2⟩,⟨545,1003,4⟩,⟨547,939,2⟩,
  ⟨549,941,2⟩,⟨553,825,2⟩,⟨561,757,2⟩,⟨784,1013,4⟩,
  ⟨785,981,2⟩,⟨786,955,2⟩,⟨788,957,2⟩,⟨792,890,2⟩}

theorem pentagonOrdinary_promotes :
    ∀ e∈pentagonOrdinaryEdges,∃ b∈pentagonModuleMasks,e.source|||b=e.target := by
  decide

theorem pentagonOrdinary_row :
    ∀ a∈pentagonMaskBoard,signedImageDeficit (pentagonOrdinaryMaskScore a)≤outgoingCredit pentagonOrdinaryEdges a := by
  decide

theorem pentagonOrdinary_column :
    ∀ a∈pentagonMaskBoard,incomingCredit pentagonOrdinaryEdges a≤max 0 (pentagonOrdinaryMaskScore a) := by
  decide

#print axioms pentagonOrdinary_row
#print axioms pentagonOrdinary_column
#print axioms pentagonOrdinary_promotes
end UnionClosedBoundary
