import CardinalityTenStrongOrbitCert0Leaf16Inputs
import CardinalityTenStrongOrbitCert0Leaf16Part0
import CardinalityTenStrongOrbitCert0Leaf16Part1
import CardinalityTenStrongOrbitCert0Leaf16Part2
import CardinalityTenStrongOrbitCert0Leaf16Part3
import CardinalityTenStrongOrbitCert0Leaf16Part4
import CardinalityTenStrongOrbitCert0Leaf16Part5
import CardinalityTenStrongOrbitCert0Leaf16Part6
import CardinalityTenStrongOrbitCert0Leaf16Part7

namespace UnionClosedBoundary.FiniteMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpAlls0_16 : ∀ j : Fin 64, strongFastCachedChunk lpStrongMask0 lpCombos0_16 j.val = lpChunkClaims0_16[j.val]! := by
  intro j
  fin_cases j
  · exact lpChunks0_16_0
  · exact lpChunks0_16_1
  · exact lpChunks0_16_2
  · exact lpChunks0_16_3
  · exact lpChunks0_16_4
  · exact lpChunks0_16_5
  · exact lpChunks0_16_6
  · exact lpChunks0_16_7
  · exact lpChunks0_16_8
  · exact lpChunks0_16_9
  · exact lpChunks0_16_10
  · exact lpChunks0_16_11
  · exact lpChunks0_16_12
  · exact lpChunks0_16_13
  · exact lpChunks0_16_14
  · exact lpChunks0_16_15
  · exact lpChunks0_16_16
  · exact lpChunks0_16_17
  · exact lpChunks0_16_18
  · exact lpChunks0_16_19
  · exact lpChunks0_16_20
  · exact lpChunks0_16_21
  · exact lpChunks0_16_22
  · exact lpChunks0_16_23
  · exact lpChunks0_16_24
  · exact lpChunks0_16_25
  · exact lpChunks0_16_26
  · exact lpChunks0_16_27
  · exact lpChunks0_16_28
  · exact lpChunks0_16_29
  · exact lpChunks0_16_30
  · exact lpChunks0_16_31
  · exact lpChunks0_16_32
  · exact lpChunks0_16_33
  · exact lpChunks0_16_34
  · exact lpChunks0_16_35
  · exact lpChunks0_16_36
  · exact lpChunks0_16_37
  · exact lpChunks0_16_38
  · exact lpChunks0_16_39
  · exact lpChunks0_16_40
  · exact lpChunks0_16_41
  · exact lpChunks0_16_42
  · exact lpChunks0_16_43
  · exact lpChunks0_16_44
  · exact lpChunks0_16_45
  · exact lpChunks0_16_46
  · exact lpChunks0_16_47
  · exact lpChunks0_16_48
  · exact lpChunks0_16_49
  · exact lpChunks0_16_50
  · exact lpChunks0_16_51
  · exact lpChunks0_16_52
  · exact lpChunks0_16_53
  · exact lpChunks0_16_54
  · exact lpChunks0_16_55
  · exact lpChunks0_16_56
  · exact lpChunks0_16_57
  · exact lpChunks0_16_58
  · exact lpChunks0_16_59
  · exact lpChunks0_16_60
  · exact lpChunks0_16_61
  · exact lpChunks0_16_62
  · exact lpChunks0_16_63
def lpNodes0_16 : StrongShapeUnsat 10 tenStrongOrbitShape0 lpAssumes0_16 := .leaf lpCombos0_16
  (strongPass_from_fast_cached_chunks tenStrongOrbitShape0 (shapeKnown 10 tenStrongOrbitShape0) lpAssumes0_16 lpCombos0_16 lpStrongMask0 lpStrongMask0_checked (fun j => lpChunkClaims0_16[j]!)
    (by decide +kernel) lpAlls0_16 (by decide +kernel))

#print axioms lpNodes0_16

end UnionClosedBoundary.FiniteMask
