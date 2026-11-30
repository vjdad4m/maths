import CardinalityTenStrongOrbitCert0Leaf18Inputs
import CardinalityTenStrongOrbitCert0Leaf18Part0
import CardinalityTenStrongOrbitCert0Leaf18Part1
import CardinalityTenStrongOrbitCert0Leaf18Part2
import CardinalityTenStrongOrbitCert0Leaf18Part3
import CardinalityTenStrongOrbitCert0Leaf18Part4
import CardinalityTenStrongOrbitCert0Leaf18Part5
import CardinalityTenStrongOrbitCert0Leaf18Part6
import CardinalityTenStrongOrbitCert0Leaf18Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_18 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_18 j.val = lpChunkClaims0_18[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_18_0
  · exact lpChunks0_18_1
  · exact lpChunks0_18_2
  · exact lpChunks0_18_3
  · exact lpChunks0_18_4
  · exact lpChunks0_18_5
  · exact lpChunks0_18_6
  · exact lpChunks0_18_7
  · exact lpChunks0_18_8
  · exact lpChunks0_18_9
  · exact lpChunks0_18_10
  · exact lpChunks0_18_11
  · exact lpChunks0_18_12
  · exact lpChunks0_18_13
  · exact lpChunks0_18_14
  · exact lpChunks0_18_15
  · exact lpChunks0_18_16
  · exact lpChunks0_18_17
  · exact lpChunks0_18_18
  · exact lpChunks0_18_19
  · exact lpChunks0_18_20
  · exact lpChunks0_18_21
  · exact lpChunks0_18_22
  · exact lpChunks0_18_23
  · exact lpChunks0_18_24
  · exact lpChunks0_18_25
  · exact lpChunks0_18_26
  · exact lpChunks0_18_27
  · exact lpChunks0_18_28
  · exact lpChunks0_18_29
  · exact lpChunks0_18_30
  · exact lpChunks0_18_31
  · exact lpChunks0_18_32
  · exact lpChunks0_18_33
  · exact lpChunks0_18_34
  · exact lpChunks0_18_35
  · exact lpChunks0_18_36
  · exact lpChunks0_18_37
  · exact lpChunks0_18_38
  · exact lpChunks0_18_39
  · exact lpChunks0_18_40
  · exact lpChunks0_18_41
  · exact lpChunks0_18_42
  · exact lpChunks0_18_43
  · exact lpChunks0_18_44
  · exact lpChunks0_18_45
  · exact lpChunks0_18_46
  · exact lpChunks0_18_47
  · exact lpChunks0_18_48
  · exact lpChunks0_18_49
  · exact lpChunks0_18_50
  · exact lpChunks0_18_51
  · exact lpChunks0_18_52
  · exact lpChunks0_18_53
  · exact lpChunks0_18_54
  · exact lpChunks0_18_55
  · exact lpChunks0_18_56
  · exact lpChunks0_18_57
  · exact lpChunks0_18_58
  · exact lpChunks0_18_59
  · exact lpChunks0_18_60
  · exact lpChunks0_18_61
  · exact lpChunks0_18_62
  · exact lpChunks0_18_63
def lpNodes0_18 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_18 := .leaf lpCombos0_18
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_18 lpCombos0_18 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_18[j]!)
    (by decide +kernel) lpAlls0_18 (by decide +kernel))

#print axioms lpNodes0_18

end UnionClosedBoundary.FiniteMask
