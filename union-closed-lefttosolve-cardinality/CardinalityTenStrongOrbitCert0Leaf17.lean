import CardinalityTenStrongOrbitCert0Leaf17Inputs
import CardinalityTenStrongOrbitCert0Leaf17Part0
import CardinalityTenStrongOrbitCert0Leaf17Part1
import CardinalityTenStrongOrbitCert0Leaf17Part2
import CardinalityTenStrongOrbitCert0Leaf17Part3
import CardinalityTenStrongOrbitCert0Leaf17Part4
import CardinalityTenStrongOrbitCert0Leaf17Part5
import CardinalityTenStrongOrbitCert0Leaf17Part6
import CardinalityTenStrongOrbitCert0Leaf17Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_17 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_17 j.val = lpChunkClaims0_17[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_17_0
  · exact lpChunks0_17_1
  · exact lpChunks0_17_2
  · exact lpChunks0_17_3
  · exact lpChunks0_17_4
  · exact lpChunks0_17_5
  · exact lpChunks0_17_6
  · exact lpChunks0_17_7
  · exact lpChunks0_17_8
  · exact lpChunks0_17_9
  · exact lpChunks0_17_10
  · exact lpChunks0_17_11
  · exact lpChunks0_17_12
  · exact lpChunks0_17_13
  · exact lpChunks0_17_14
  · exact lpChunks0_17_15
  · exact lpChunks0_17_16
  · exact lpChunks0_17_17
  · exact lpChunks0_17_18
  · exact lpChunks0_17_19
  · exact lpChunks0_17_20
  · exact lpChunks0_17_21
  · exact lpChunks0_17_22
  · exact lpChunks0_17_23
  · exact lpChunks0_17_24
  · exact lpChunks0_17_25
  · exact lpChunks0_17_26
  · exact lpChunks0_17_27
  · exact lpChunks0_17_28
  · exact lpChunks0_17_29
  · exact lpChunks0_17_30
  · exact lpChunks0_17_31
  · exact lpChunks0_17_32
  · exact lpChunks0_17_33
  · exact lpChunks0_17_34
  · exact lpChunks0_17_35
  · exact lpChunks0_17_36
  · exact lpChunks0_17_37
  · exact lpChunks0_17_38
  · exact lpChunks0_17_39
  · exact lpChunks0_17_40
  · exact lpChunks0_17_41
  · exact lpChunks0_17_42
  · exact lpChunks0_17_43
  · exact lpChunks0_17_44
  · exact lpChunks0_17_45
  · exact lpChunks0_17_46
  · exact lpChunks0_17_47
  · exact lpChunks0_17_48
  · exact lpChunks0_17_49
  · exact lpChunks0_17_50
  · exact lpChunks0_17_51
  · exact lpChunks0_17_52
  · exact lpChunks0_17_53
  · exact lpChunks0_17_54
  · exact lpChunks0_17_55
  · exact lpChunks0_17_56
  · exact lpChunks0_17_57
  · exact lpChunks0_17_58
  · exact lpChunks0_17_59
  · exact lpChunks0_17_60
  · exact lpChunks0_17_61
  · exact lpChunks0_17_62
  · exact lpChunks0_17_63
def lpNodes0_17 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_17 := .leaf lpCombos0_17
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_17 lpCombos0_17 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_17[j]!)
    (by decide +kernel) lpAlls0_17 (by decide +kernel))

#print axioms lpNodes0_17

end UnionClosedBoundary.FiniteMask
